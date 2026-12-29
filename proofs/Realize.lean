import Transfer

namespace Geodesics
open Net Sum Pyrene
set_option autoImplicit false

theorem Twig.fork_sum (U V : Twig) (e : Nat) (x : Int) :
    (Twig.fork U V).g.total e x =
      dot.total e x + U.g.total e x + 2*x*1*U.row e x +
      V.g.total e x + 2*x*(1+x*U.row e x)*V.row e x := by
  have pre : U.stem.g.total e x =
      dot.total e x + U.g.total e x + 2*x*1*U.row e x := by
    change (bridge dot U.g 0 U.v).total e x = _
    rw [total_bridge,dot_row]
    rfl
  change (bridge U.stem.g V.g U.stem.v V.v).total e x = _
  rw [total_bridge,pre]
  have ht : U.stem.g.row U.stem.v e x = 1+x*U.row e x := U.stem_row e x
  rw [ht]
  rfl

namespace Synthesis

/-- A pair with identical outward response and controlled interior. -/
def Real (M n : Nat) (f : Nat → Int) : Prop :=
  ∃ A B : Twig,
    A.g.Alternating ∧ B.g.Alternating ∧
    A.g.vertices.length = B.g.vertices.length ∧ A.g.vertices.length ≤ 1+n*(6*M+12) ∧
    (∀ e x, A.row e x = B.row e x) ∧
    (∀ e x, A.g.total e x - B.g.total e x = 2*x^(M+5)*f e)

theorem empty (M : Nat) : Real M 0 (fun _ => 0) := by
  refine ⟨Twig.bud,Twig.bud,dot_alt,dot_alt,rfl,?_,fun _ _ => rfl,?_⟩
  · simp [Twig.bud_size]
  · intro e x; simp

theorem negative {M n : Nat} {f : Nat → Int} (h : Real M n f) :
    Real M n (fun e => -f e) := by
  obtain ⟨A,B,a,b,c,d,r,t⟩ := h
  refine ⟨B,A,b,a,c.symm,by omega,fun e x => (r e x).symm,?_⟩
  intro e x
  rw [Int.mul_neg,← t]
  omega

theorem extend_one {M n q : Nat} {f : Nat → Int} (r : Real M n f)
    (h : 0 < q) (bound : q ≤ M) :
    Real M (n+1) (fun e => ((q:Int)^e-1) + f e) := by
  obtain ⟨A,B,a,b,c,d,roweq,t⟩ := r
  by_cases trivial : q=1
  · subst q
    refine ⟨A,B,a,b,c,?_,roweq,?_⟩
    · rw [Nat.succ_mul n]; omega
    · intro e x
      simpa [Int.one_pow] using t e x
  obtain ⟨p,u⟩ := Ladder.unit_alt h M
  obtain ⟨s,v⟩ := Ladder.unit_size h M bound
  refine ⟨Twig.fork (Ladder.plus M h) A,Twig.fork (Ladder.minus M h) B,
    Twig.alt_fork p a,Twig.alt_fork u b,?_,?_,?_,?_⟩
  · rw [Twig.size_fork,Twig.size_fork,c,s,v]
  · rw [Twig.size_fork,s,Nat.succ_mul n]; omega
  · intro e x
    rw [Twig.fork_row,Twig.fork_row,roweq,Ladder.unit_rows]
  · intro e x
    rw [Twig.fork_sum,Twig.fork_sum,roweq,Ladder.unit_rows,Int.mul_add (2*x^(M+5)),
      ← Ladder.unit h M bound e x,← t e x]
    omega

def allowed (M : Nat) (ls : List Nat) := ∀ q ∈ ls, 0 < q ∧ q ≤ M

def points (ls : List Nat) : Bins := ls.map (fun q : Nat => ((q:Int),1))

def normalized (ls : List Nat) (e : Nat) := moment (points ls) e - (ls.length:Int)

theorem prepend {M n : Nat} {f : Nat → Int} (r : Real M n f)
    (l : List Nat) (h : allowed M l) :
    Real M (l.length+n) (fun e => normalized l e + f e) := by
  induction l with
  | nil =>
    simpa [normalized,points,moment] using r
  | cons q l ih =>
    obtain ⟨pos,le⟩ := h q (by simp)
    have add := extend_one (ih fun p hp => h p (by simp [hp])) pos le
    have ident : (fun e => normalized (q::l) e + f e) =
        (fun e => ((q:Int)^e-1)+(normalized l e + f e)) := by
      funext e
      simp only [normalized,points,List.map_cons,moment_cons,List.length_cons,Int.natCast_succ,
        Int.one_mul]
      omega
    rw [ident,List.length_cons,Nat.succ_add]
    exact add

def transfer (l r : List Nat) (e : Nat) := moment (points l) e - moment (points r) e

theorem signed {M : Nat} (l r : List Nat) (hl : allowed M l) (hr : allowed M r)
    (equ : l.length = r.length) : Real M (l.length+r.length) (transfer l r) := by
  have red := prepend (negative (prepend (empty M) r hr)) l hl
  have ident : transfer l r =
      (fun e => normalized l e + -(normalized r e + 0)) := by
    funext e; unfold transfer normalized; rw [equ]; omega
  rw [ident]
  exact red

/-- The resulting graphs obey the same maximum-degree, two-coloring and
    order constraints. The multiplicity histogram has arbitrary signed
    difference supported at one chosen distance. -/
def Admissible (m : Nat) (G H : Net) :=
  G.Subcubic ∧ H.Subcubic ∧ G.Bipartite ∧ H.Bipartite ∧
  G.vertices.length = H.vertices.length ∧ G.vertices.length ≤ m ∧
  0 < G.vertices.length ∧ 0 < H.vertices.length

theorem extract {M n : Nat} {f : Nat → Int} (r : Real M n f) :
    ∃ G H : Net, Admissible (1+n*(6*M+12)) G H ∧
      (∀ e x, G.index e x - H.index e x = x^(M+5)*f e) ∧
      (∀ d e, G.atDistance d e - H.atDistance d e = if d=M+5 then f e else 0) := by
  obtain ⟨A,B,a,b,c,size,_,ht⟩ := r
  have h (e : Nat) (x : Int) : A.g.index e x - B.g.index e x = x^(M+5)*f e := by
    have t := ht e x
    rw [ordered_unordered,ordered_unordered,c,Int.mul_assoc] at t
    omega
  refine ⟨A.g,B.g,?_,h,fun d e => coefficient _ _ _ _ _ _ (h e)⟩
  exact ⟨A.ok,B.ok,Net.bipartite _ a A.v,Net.bipartite _ b B.v,c,size,
    List.length_pos_of_mem (A.g.ok.all A.v),List.length_pos_of_mem (B.g.ok.all B.v)⟩

def difference (l r : List Nat) : Bins := points l ++ opposite (points r)
theorem difference_moment (l r : List Nat) (e : Nat) :
    moment (difference l r) e = transfer l r e := by
  rw [difference,mom_add,minus_moment]; rfl

theorem difference_coeff (l r : List Nat) (z : Int) :
    coeff (difference l r) z = coeff (points l) z - coeff (points r) z := by
  rw [difference,coeff_add,minus_coeff]; rfl

theorem count_points (l : List Nat) (z : Nat) :
    coeff (points l) z = (l.count z:Int) := by
  induction l with
  | nil => rfl
  | cons q t ih =>
    change coeff (((q:Int),1)::points t) z = _
    rw [coeff_cons,ih]
    by_cases h : q=z <;> simp [h] <;> omega

theorem recover_cells {G H : Net} {D : Nat} {b : Bins}
    (h : ∀ d e, G.atDistance d e - H.atDistance d e = if d=D then moment b e else 0)
    (d : Nat) (z : Int) :
    G.cell d z - H.cell d z = if d=D then coeff b z else 0 := by
  by_cases he : d=D
  · rw [if_pos he]
    exact invert _ _ _ (fun e => (h d e).trans (if_pos he)) z
  · rw [if_neg he]
    exact invert _ _ [] (fun e => (h d e).trans (if_neg he)) z

/-- Universal zero-mass transfer: two equally long lists prescribe exactly
    the differences in cell counts. All unmentioned cells are unchanged. -/
theorem realization {M : Nat} (l r : List Nat) (hl : allowed M l) (hr : allowed M r)
    (equ : l.length = r.length) :
    ∃ G H : Net, Admissible (1+(l.length+r.length)*(6*M+12)) G H ∧
      (∀ d e, G.atDistance d e - H.atDistance d e = if d=M+5 then transfer l r e else 0) ∧
      (∀ d z : Nat, G.cell d z - H.cell d z =
        if d=M+5 then (l.count z : Int) - (r.count z : Int) else 0) := by
  obtain ⟨G,H,a,_,h⟩ := extract (signed l r hl hr equ)
  refine ⟨G,H,a,h,?_⟩
  intro d z
  have hh := recover_cells (G:=G) (H:=H) (D:=M+5) (b:=difference l r)
    (fun d e => by rw [difference_moment]; exact h d e) d z
  rw [difference_coeff,count_points,count_points] at hh
  exact hh

end Synthesis
end Geodesics
