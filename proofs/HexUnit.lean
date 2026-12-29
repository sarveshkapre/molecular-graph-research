import HexResidue

/-! For t divisible by m, the second isolating operator has response 1
modulo m at EVERY positive power, without a prime or field assumption. -/
namespace Geodesics.Hex
open Frame
set_option autoImplicit false

def Same (m a b : Int) : Prop := ∃ z : Int, a=b+m*z

namespace Same
variable {m a b c d : Int}
theorem refl (m x : Int) : Same m x x := ⟨0,by simp⟩
theorem add (s : Same m a b) (t : Same m c d) : Same m (a+c) (b+d) := by
  obtain ⟨x,h⟩:=s
  obtain ⟨y,l⟩:=t
  exact ⟨x+y,by grind⟩
theorem sub (s : Same m a b) (t : Same m c d) : Same m (a-c) (b-d) := by
  obtain ⟨x,h⟩:=s
  obtain ⟨y,l⟩:=t
  exact ⟨x-y,by grind⟩
theorem mul (s : Same m a b) (t : Same m c d) : Same m (a*c) (b*d) := by
  obtain ⟨x,h⟩:=s
  obtain ⟨y,l⟩:=t
  exact ⟨x*c+b*y,by grind⟩
theorem pow (s : Same m a b) (k : Nat) : Same m (a^k) (b^k) := by
  induction k with
  | zero => simp only [Int.pow_zero];exact refl _ _
  | succ k ih => rw [Int.pow_succ,Int.pow_succ];exact ih.mul s

theorem gain_eq {i j : Nat} (s : Same m (i:Int) (j:Int)) (k : Nat) :
    Same m (gain i k) (gain j k) := by
  simp only [gain,Int.natCast_succ]
  exact ((s.add (refl m 1)).pow k).sub (s.pow k)

theorem polynomial {x y u v b c e g : Int} (a : Int)
    (h : Same m x u) (j : Same m y v) (k : Same m b e) (l : Same m c g) :
    Same m (form x y a b c) (form u v a e g) := by
  have p:=refl m a
  exact (((((k.mul k).mul h).sub ((p.mul k).mul h)).add ((p.mul k).mul k)).add
    ((p.mul p).mul j)).sub ((p.mul p).mul l)
end Same

theorem residue_one (m : Int) (t k : Nat) (h : Same m (t:Int) 0) (p : 0<k) :
    Same m (residue t k) 1 := by
  have z : Same m (gain t k) 1 := by
    have r := Same.gain_eq (j:=0) h k
    simpa only [gain,Int.natCast_zero,Int.natCast_succ,Int.zero_add,Int.one_pow,
      Int.zero_pow (Nat.ne_of_gt p),Int.sub_zero] using r
  have u : Same m ((3*t+1:Nat):Int) (1:Int) := by
    simpa using
      (((Same.refl m (3:Int)).mul h).add (Same.refl m 1))
  have v : Same m ((2*t+1:Nat):Int) 1 := by
    simpa using
      (((Same.refl m (2:Int)).mul h).add (Same.refl m 1))
  have w : Same m ((idx t t):Int) 0 := by
    rw [idx,Int.natCast_add,Int.natCast_mul]
    simpa only [Int.zero_mul,Int.zero_add] using h.add (h.mul v)
  have d : Same m ((idx t (t+1)):Int) (1:Int) := by
    rw [idx,Int.natCast_add,Int.natCast_mul,Int.natCast_succ]
    simpa only [Int.zero_add,Int.one_mul] using h.add ((h.add (Same.refl m 1)).mul v)
  have e : Same m (gain (idx t t) k) 1 := by
    have r := Same.gain_eq (j:=0) w k
    simpa only [gain,Int.natCast_zero,Int.natCast_succ,Int.zero_add,Int.one_pow,
      Int.zero_pow (Nat.ne_of_gt p),Int.sub_zero] using r
  have q := (Same.polynomial (gain (idx t (t-1)) k) z (Same.gain_eq (j:=1) u k)
    e (Same.gain_eq (j:=1) d k)).mul z
  have a (r b : Int) : form 1 b r 1 b*1=1 := by unfold form;grind
  rw [a] at q
  exact q

theorem remedy (k : Nat) (p : 0<k) :
    ∃ t : Nat, 2≤t ∧ ∃ z : Int, residue t k=1+factor k*z := by
  have h:=factor_pos k p
  refine ⟨2*(factor k).toNat,by omega,?_⟩
  exact residue_one _ _ _ ⟨2,by omega⟩ p

#print axioms remedy
end Geodesics.Hex
