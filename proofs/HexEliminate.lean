import HexBumps
/-! Eliminate the two delayed coefficients over integer linear combinations
of formal multiplicities. The shift at each stage is a true graph shift. -/
namespace Geodesics.Hex
open Frame
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

def binomialFilter (i j r : Nat) : Filter := fun q d f =>
  bump i (stepAt r) q d f + bump j (stepAt r) q (d+1) f

def quadratic (x y b c r : Nat) : Filter := fun q d f =>
  bump x (stepAt r) q d f + bump x (stepAt r) q (d+1) f +
  bump y (stepAt r) q (d+2) f - binomialFilter b c r q (d+1) f

def eliminant (x y a b c r : Nat) : Filter := fun q d f =>
  bump b (bump b (bump x (stepAt r))) q d f -
  bump a (bump b (bump x (stepAt r))) q d f +
  bump a (bump b (bump b (stepAt r))) q d f +
  bump a (bump a (bump y (stepAt r))) q d f -
  bump a (bump a (bump c (stepAt r))) q d f

theorem reduceQuadratic (x y a b c r : Nat)
    (hx : 0<x) (hy : 0<y) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (P : Flexible (quadratic x y b c r))
    (L : Flexible (binomialFilter a b r)) : Flexible (eliminant x y a b c r) := by
  intro q l
  have u:=((P.step b hb).step b hb) q l
  have v:=((L.step b hb).step x hx) q l
  have w:=((L.step b hb).step b hb) q l
  have g:=(((L.step b hb).step y hy) q l).shift 1
  have j:=(((L.step b hb).step c hc) q l).shift 1
  have k:=((L.step a ha).step y hy) q l
  have m:=((L.step a ha).step c hc) q l
  apply ((((((u.sub v).add w).sub g).add j).add k).sub m).congr
  intro d f
  simp only [eliminant,bump,quadratic,binomialFilter,Nat.mul_assoc,Nat.mul_left_comm,
    Nat.mul_comm,show d+1+1=d+2 by rfl]
  omega

def residueFilter (t : Nat) := eliminant t (3*t+1) (idx t (t-1)) (idx t t) (idx t (t+1)) t

theorem residueFlexible (t : Nat) (ht : 2≤t) : Flexible (residueFilter t) := by
  have h : 0<t := by omega
  have pos (j : Nat) : 0<idx t j := Nat.add_pos_left h _
  have p : Flexible (quadratic t (3*t+1) (idx t t) (idx t (t+1)) t) := by
    intro q l
    exact (forkShort_ok t t h ht q l).sub ((forkLong_ok t t t h h ht q l).shift 1)
  have k:=forkLong_ok t (t-1) t h (by omega) ht
  unfold forkLong at k
  rw [Nat.sub_add_cancel (show 1≤t by omega)] at k
  exact reduceQuadratic _ _ _ _ _ _ h (by omega) (pos _) (pos _) (pos _) p k

#print axioms residueFlexible
end
end Geodesics.Hex
