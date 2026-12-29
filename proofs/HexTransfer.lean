import HexExact
import Mass

/-! A consumer of the isolated separation result. Any two finite lists
of positive multiplicities feed the same fixed filter. -/
namespace Geodesics.Hex
set_option autoImplicit false
open FiniteDiff Synthesis
noncomputable section

theorem flat : Late (fun _ _ => 0) := by
  refine ⟨0,fun _ _ => ⟨2,hexagon,hexagon,rfl,List.Perm.refl _,fun f => ?_⟩⟩
  exact Int.sub_self _

theorem combine (l : List Nat) (p : ∀ q∈l, 0<q) :
    Late (fun d f => sum l (fun q => isolated q d f)) := by
  induction l with
  | nil => simpa only [sum_nil] using flat
  | cons q l ih =>
    have a:=isolation q (p q (by simp))
    have b:=ih (fun u h => p u (List.mem_cons_of_mem q h))
    simpa only [sum_cons] using a.add b

theorem filter_moment (l : List Nat) (i d e : Nat) :
    sum l (fun q => isolated q d (shell i e)) =
      (if d=i then factor e else 0)*Pyrene.moment (points l) e := by
  simp only [sum,isolated_eval,points,Pyrene.moment,List.map_map,Function.comp_def,Int.one_mul]
  exact scale _ _ _

theorem filter_dot (l : List Nat) (d i : Nat) (q : Int) (p : i≠d) :
    sum l (fun t => isolated t d (dot i q))=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum_cons,isolated_dot _ _ _ _ (Ne.symm p),ih,Int.zero_add]

theorem transmit (l r : List Nat) (p : ∀ q∈l, 0<q) (s : ∀ q∈r, 0<q) :
    ∃ cutoff, ∀ d : Nat, cutoff≤d →
      ∃ G H : Net, RegularPatch G ∧ RegularPatch H ∧ G.vertices.length=H.vertices.length ∧
        (∀ e, G.atDistance d e-H.atDistance d e=factor e*transfer l r e) ∧
        (∀ i q, i≠d → G.cell i q=H.cell i q) := by
  obtain ⟨c,h⟩:=(combine l p).sub (combine r s)
  refine ⟨c,fun d ld => ?_⟩
  obtain ⟨_,S,T,_,w,g⟩:=h d ld
  refine ⟨_,_,S.regular,T.regular,w.sameSize,?_,?_⟩
  · intro e
    have a:=g (shell d e)
    simp only [score_shell,filter_moment,if_true] at a
    rw [transfer,Int.mul_sub]
    exact a
  · intro i q e
    have a:=g (dot i q)
    simp only [score_dot,filter_dot _ _ _ _ e] at a
    omega

theorem required_size (G H : Net) (k d : Nat) (p : 0<k)
    (same : G.vertices.length=H.vertices.length)
    (low : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (gap : G.atDistance d k-H.atDistance d k=factor k*fac k) :
    2^k+G.vertices.length ≤ G.vertices.length*G.vertices.length := by
  have h:=factor_odd k p
  have x : factor k=1+2*(factor k/2) := by omega
  apply Parity.necessary G H k d (factor k/2) same low
  rw [gap,Int.mul_comm (factor k),←x]

#check exact_hierarchy
#print axioms exact_hierarchy
#print axioms transmit
#print axioms required_size
example : 0<factor 50 ∧ factor 50%2=1 := ⟨factor_pos 50 (by decide),factor_odd 50 (by decide)⟩
example : factor 1=1 ∧ factor 2=4995 ∧ factor 3=6740155 := by decide +kernel
end
end Geodesics.Hex
