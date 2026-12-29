import HexBand
import Sharp

/-! Exact shell formula and unconditional separation at every positive order. -/
namespace Geodesics.Hex
set_option autoImplicit false
open FiniteDiff
noncomputable section

theorem four (k e : Nat) :
    let x : Int := 2^e-1
    let y : Int := 5^e-4^e
    kernel k (2*k+9) e = x ∧ kernel k (2*k+10) e = 2*x ∧
    kernel k (2*k+11) e = x+y ∧ kernel k (2*k+12) e = y := by
  simp [kernel,mask]
  omega

theorem rise (k : Nat) (hk : 0<k) : 0<(2:Int)^k-1 := by
  have a (m : Nat) : 1≤(2:Int)^m := by
    induction m with
    | zero => decide
    | succ m ih => rw [Int.pow_succ];omega
  cases k with
  | zero => omega
  | succ t => rw [Int.pow_succ];have := a t;omega

def order (k : Nat) := 4*(2^k*(2*k+13))-2

theorem hierarchy (k : Nat) (hk : 0<k) :
    ∃ G H : Net, Mosaic G ∧ Mosaic H ∧ Synthesis.Admissible (order k) G H ∧
      G.vertices.length=order k ∧ ¬G.Iso H ∧
      (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
      (∀ d, G.atDistance d k-H.atDistance d k=kernel k d k * fac k) ∧
      G.atDistance (2*k+9) k-H.atDistance (2*k+9) k=(2^k-1)*fac k ∧
      (∀ d q, d<2*k+9 ∨ 2*k+12<d → G.cell d q=H.cell d q) := by
  obtain ⟨S,T,u,w,z⟩ := synth k hk
  have len:=w.sameSize
  have lst:=S.e.size
  have o : S.e.g.vertices.length=order k := by unfold Cost at u;unfold order;omega
  have data (d e : Nat) (le : e≤k) :
      S.e.g.atDistance d e-T.e.g.atDistance d e=
        kernel k d e * (if e=k then fac k else 0) := by
    rw [← score_shell,← score_shell,z,diagonalResponse k d e le]
  have top (d : Nat) : S.e.g.atDistance d k-T.e.g.atDistance d k=kernel k d k * fac k := by
    simpa using data d k (Nat.le_refl _)
  have first := top (2*k+9)
  rw [(four k k).1] at first
  refine ⟨S.e.g,T.e.g,S.form,T.form,⟨S.form.subcubic,T.form.subcubic,
    S.e.g.bipartite S.e.alt S.e.u,T.e.g.bipartite T.e.alt T.e.u,len,
    Nat.le_of_eq o,by omega,by omega⟩,o,?_,?_,top,first,?_⟩
  · intro iso
    have := invariant_at_distance iso len k (2*k+9)
    have pos := Int.mul_pos (rise k hk) (fac_pos k)
    omega
  · intro d e he
    have := data d e (by omega)
    rw [if_neg (by omega),Int.mul_zero] at this
    omega
  · intro d q h
    have := z (dot d q)
    rw [score_dot,score_dot,offBand k d q h] at this
    omega

#print axioms hierarchy
end
end Geodesics.Hex
