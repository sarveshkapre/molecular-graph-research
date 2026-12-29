import ChRotate
namespace Geodesics.Peak
open Pyrene Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem sq (v : Int) : 0≤v^2 := by
  by_cases g : 0≤v
  · exact Int.pow_nonneg g
  · have t : v^2=(-v)^2 := by grind
    rw [t];exact Int.pow_nonneg (by omega)

theorem pos (C a : Int) (n x : Nat) : 0≤probe C a n x := by
  have u (v : Int) : 0≤v^4 := by
    rw [show v^4=(v^2)^2 by grind];exact sq _
  exact u _

def cap (C : Int) (n : Nat) := C^2*(C^n)^4

/-- Off the peak we gain the inverse square of the separation. -/
theorem decay (C a : Int) (n x : Nat) (p : 0<C) (b : a≤C) (le : (x:Int)<a) :
    (a-x)^2*probe C a n x ≤ cap C n := by
  let y:=C-a+(x:Int)
  let v:=(osc C y n).2
  have h : 0≤y := by dsimp [y];omega
  have d : 0≤a-(x:Int):=by omega
  have inc : C*(a-x)≤C*C-y*y := by
    have e : C*C-y*y=C*(a-x)+y*(a-x) := by dsimp [y];grind
    rw [e];have :=Int.mul_nonneg h d;omega
  have t:=Int.mul_le_mul_of_nonneg_right inc (sq v)
  have r : (C*C-y*y)*v^2≤(C^n)^2*(C*C) := by
    rw [←norm C y n]
    have :=sq (osc C y n).1
    dsimp [v];omega
  have m : (a-x)*v^2 ≤ C*(C^n)^2 := by
    apply Int.le_of_mul_le_mul_left _ p
    rw [←Int.mul_assoc,show C*(C*(C^n)^2)=(C^n)^2*(C*C) by ac_rfl]
    exact Int.le_trans t r
  have l:=Int.mul_le_mul m m (Int.mul_nonneg d (sq _))
    (Int.mul_nonneg (by omega) (sq _))
  change (a-x)^2*v^4≤C^2*(C^n)^4
  rw [show (a-x)^2*v^4=((a-x)*v^2)*((a-x)*v^2) by grind,
      show C^2*(C^n)^4=C*(C^n)^2*(C*(C^n)^2) by grind]
  exact l

theorem high (C : Int) (a n : Nat) (p : 0<C) (z : 2*C≤(n:Int)^2) :
    2*cap C n < probe C a n a := by
  have low : 2*C^2<(n+1:Int)^4 := by
    have j : 0≤(n:Int) := Int.natCast_nonneg _
    have u : 2*C≤(n+1:Int)^2 := by
      rw [show ((n:Int)+1)^2=(n:Int)^2+2*n+1 by grind];omega
    have v:=Int.mul_le_mul u u (by omega) (sq _)
    rw [show 2*C*(2*C)=4*C^2 by grind,
        show (n+1:Int)^2*(n+1:Int)^2=(n+1:Int)^4 by grind] at v
    have w : 0<C^2:=Int.pow_pos p
    omega
  have pp : 0<(C^n)^4:=Int.pow_pos (Int.pow_pos p)
  have t:=Int.mul_lt_mul_of_pos_right low pp
  unfold probe signal cap
  rw [show C-(a:Int)+a=C by omega,top];dsimp only
  rw [←Int.mul_assoc,show ((n+1:Int)*C^n)^4=(n+1:Int)^4*(C^n)^4 by grind]
  exact t
end Geodesics.Peak
