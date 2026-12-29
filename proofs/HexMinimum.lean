import HexUnit
/-! Exact factorial gap, attained by combining two distinct isolated changes.
All cancellations are intrinsic graph statements, including the ones beyond
the moment range at every other distance. -/
namespace Geodesics.Hex
open FiniteDiff
set_option autoImplicit false
noncomputable section

theorem Possible.plus {g h : Test → Int} (u : Possible g) (v : Possible h) :
    Possible (fun f => g f+h f) := by
  obtain ⟨_,u⟩:=u
  obtain ⟨_,v⟩:=v
  exact ⟨_,u.add v⟩

theorem Possible.none : Possible (fun _ => 0) :=
  ⟨2,hexagon,hexagon,rfl,List.Perm.refl _,fun _ => Int.sub_self _⟩

theorem Possible.copies {g : Test → Int} (u : Possible g) (n : Nat) :
    Possible (fun f => (n:Int)*g f) := by
  induction n with
  | zero => simpa using Possible.none
  | succ n ih =>
    apply (ih.plus u).eq
    intro f
    simp [Int.add_mul]

theorem Possible.times {g : Test → Int} (u : Possible g) (z : Int) :
    Possible (fun f => z*g f) := by
  cases z with
  | ofNat n => exact u.copies n
  | negSucc n =>
    apply (Possible.none.sub (u.copies (n+1))).eq
    intro f
    rw [show Int.negSucc n= -((n+1:Nat):Int) by omega,Int.neg_mul,Int.zero_sub]

theorem variableSequence (t k m : Nat) (p : 2≤t) (u : 0<m) :
    Late (fun d f => test (fun q => residueFilter t q d f) k m) := by
  induction k generalizing m with
  | zero =>
    simpa only [test,stencil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.add_zero,Int.sub_zero] using residueFlexible t p m u
  | succ k ih =>
    simpa only [test_step] using (ih (m+1) (by omega)).sub (ih m u)

structure Single (d : Nat) (g : Test → Int) : Prop where
  possible : Possible g
  cells : ∀ i q, i≠d → g (dot i q)=0
  moments : ∀ i e, i≠d → g (shell i e)=0

def Basis (d k : Nat) :=
  ∃ g : Test → Int, Single d g ∧ ∀ e, e≤k → g (shell d e)=if e=k then fac k else 0

theorem arithmeticBasis (k : Nat) (hk : 0<k) :
    ∃ cutoff, ∀ d : Nat, cutoff≤d → Basis d k := by
  obtain ⟨t,h,z,v⟩:=remedy k hk
  obtain ⟨a,u⟩:=sequence k 1 (by decide)
  obtain ⟨b,p⟩:=variableSequence t k 1 h (by decide)
  refine ⟨a+b,?_⟩
  intro d hd
  let g := fun f => test (fun q => isolated q d f) k 1
  let r := fun f => test (fun q => residueFilter t q d f) k 1
  have x : Possible g := u d (by omega)
  have y : Possible r := p d (by omega)
  refine ⟨_,⟨y.sub (x.times z),?_,?_⟩,?_⟩
  · intro i m ne
    simp only [r,g,residue_dot t d i _ m (Ne.symm ne),isolated_dot d i _ m (Ne.symm ne)]
    cases k with
    | zero => omega
    | succ k => rw [constant];simp
  · intro i e ne
    simp only [r,g,residue_eval,isolated_eval,if_neg (Ne.symm ne),Int.zero_mul]
    cases k with
    | zero => omega
    | succ k => rw [constant];simp
  · intro e he
    simp only [r,g,residue_eval,isolated_eval]
    rw [multiply (fun q => (q:Int)^e),multiply (fun q => (q:Int)^e),powerTest e k 1 he]
    by_cases last : e=k
    · subst e
      rw [if_pos rfl,v]
      grind
    · simp [last]

theorem Single.witness {g : Test → Int} {d : Nat} (p : Single d g) :
    ∃ G H : Net, RegularPatch G ∧ RegularPatch H ∧ G.vertices.length=H.vertices.length ∧
      (∀ i e, G.atDistance i e-H.atDistance i e=g (shell i e)) ∧
      (∀ i q, i≠d → G.cell i q=H.cell i q) := by
  obtain ⟨_,S,T,_,w,z⟩:=p.possible
  refine ⟨S.e.g,T.e.g,S.regular,T.regular,w.sameSize,?_,?_⟩
  · intro i e
    simpa only [score_shell] using z (shell i e)
  · intro i q ne
    have a:=z (dot i q)
    rw [p.cells i q ne,score_dot,score_dot] at a
    omega

theorem minimumGap (k : Nat) (hk : 0<k) :
    ∃ cutoff, ∀ d : Nat, cutoff≤d →
      ∃ G H : Net, RegularPatch G ∧ RegularPatch H ∧
        G.vertices.length=H.vertices.length ∧ ¬G.Iso H ∧
        (∀ i e, e<k → G.atDistance i e=H.atDistance i e) ∧
        G.atDistance d k-H.atDistance d k=fac k ∧
        (∀ i q, i≠d → G.cell i q=H.cell i q) := by
  obtain ⟨c,f⟩:=arithmeticBasis k hk
  refine ⟨c,?_⟩
  intro d hd
  obtain ⟨g,r,a⟩:=f d hd
  obtain ⟨G,H,p,q,t,m,l⟩:=r.witness
  have v : G.atDistance d k-H.atDistance d k=fac k := by
    rw [m,a _ (Nat.le_refl _),if_pos rfl]
  refine ⟨G,H,p,q,t,?_,?_,v,l⟩
  · intro iso
    have := invariant_at_distance iso t k d
    have :=fac_pos k
    omega
  · intro i e le
    have y:=m i e
    by_cases b : i=d
    · subst i;rw [a e (by omega),if_neg (show e≠k by omega)] at y;omega
    · rw [r.moments i e b] at y;omega

#print axioms arithmeticBasis
#print axioms minimumGap
end
end Geodesics.Hex
