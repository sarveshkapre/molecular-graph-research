import HexEliminate
/-! Evaluate the new isolating operator on monomials and cells. -/
namespace Geodesics.Hex
open Frame
set_option autoImplicit false
noncomputable section

def form (x y a b c : Int) : Int := b*b*x-a*b*x+a*b*b+a*a*y-a*a*c

def residue (t k : Nat) : Int :=
  form (gain t k) (gain (3*t+1) k) (gain (idx t (t-1)) k)
    (gain (idx t t) k) (gain (idx t (t+1)) k) * gain t k

theorem step_eval (r d i e q : Nat) : stepAt r q d (shell i e) =
    (if d=i then gain r e else 0)*(q:Int)^e := by
  simp only [stepAt,shell,Int.natCast_mul,Int.mul_pow]
  by_cases h : d=i
  · simp only [if_pos h,gain,Int.sub_mul]
  · simp [h]

theorem elim_eval (x y a b c r d i e q : Nat) :
    eliminant x y a b c r q d (shell i e) =
      (if d=i then form (gain x e) (gain y e) (gain a e) (gain b e) (gain c e)*gain r e
        else 0)*(q:Int)^e := by
  have s := step_eval r d i e
  rw [eliminant, preserve (preserve (preserve s x) b) b,
    preserve (preserve (preserve s x) b) a,preserve (preserve (preserve s b) b) a,
    preserve (preserve (preserve s y) a) a,preserve (preserve (preserve s c) a) a]
  by_cases h : d=i
  · simp only [if_pos h,form]
    grind
  · simp [h]

theorem residue_eval (t d i e q : Nat) : residueFilter t q d (shell i e) =
    (if d=i then residue t e else 0)*(q:Int)^e := elim_eval _ _ _ _ _ _ _ _ _ _

theorem residue_dot (t d i q : Nat) (m : Int) (h : d≠i) : residueFilter t q d (dot i m)=0 := by
  simp [residueFilter,eliminant,bump,stepAt,dot,h]

#print axioms residue_eval
end
end Geodesics.Hex
