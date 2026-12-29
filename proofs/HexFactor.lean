import HexOperator
import HexHierarchy

/-! Evaluate the isolated filter on powers and on individual cells.
The multiplier is odd, including at the first nonzero moment. -/
namespace Geodesics.Hex
set_option autoImplicit false
noncomputable section

def gain (b k : Nat) : Int := ((b+1:Nat):Int)^k-(b:Int)^k

theorem gain_succ (b k : Nat) :
    gain b (k+1) = (b:Int)*gain b k + ((b+1:Nat):Int)^k := by
  simp only [gain,Int.natCast_succ,Int.pow_succ]
  grind

theorem gain_pos (b k : Nat) (h : 0<k) : 0<gain b k := by
  have p : b^k<(b+1)^k := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.ne_of_gt h)
  unfold gain
  rw [←Int.natCast_pow,←Int.natCast_pow]
  omega

theorem growth (k : Nat) : gain 4 k ≤ gain 7 k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have a : 0≤gain 4 k := by
      by_cases e : k=0
      · subst k;decide +kernel
      exact Int.le_of_lt (gain_pos _ _ (by omega))
    have b := Nat.pow_le_pow_left (show 4+1≤7+1 by decide) k
    rw [gain_succ,gain_succ 7,←Int.natCast_pow,←Int.natCast_pow]
    omega

theorem parPow (b k : Nat) (h : 0<k) : ((b:Int)^k)%2=(b:Int)%2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases a : k=0
    · subst k;rw [Int.pow_one]
    rw [Int.pow_succ,Int.mul_emod,ih (by omega)]
    have x : (b:Int)%2=0 ∨ (b:Int)%2=1 := by omega
    rcases x with e|e <;> rw [e] <;> decide

theorem oddGain (b k : Nat) (h : 0<k) : gain b k%2=1 := by
  rw [gain,Int.sub_emod,parPow _ _ h,parPow _ _ h]
  omega

def factor (k : Nat) : Int :=
  (gain 1 k*gain 7 k*(gain 7 k-gain 4 k)+gain 4 k^3)*gain 2 k

theorem factor_pos (k : Nat) (h : 0<k) : 0<factor k := by
  apply Int.mul_pos _ (gain_pos _ _ h)
  apply Int.add_pos_of_nonneg_of_pos
  · exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (gain_pos _ _ h) (gain_pos _ _ h)))
      (Int.sub_nonneg_of_le (growth k))
  · have p:=gain_pos 4 k h
    rw [show gain 4 k^3=gain 4 k*gain 4 k*gain 4 k by rw [Int.pow_succ,Int.pow_succ,Int.pow_one]]
    exact Int.mul_pos (Int.mul_pos p p) p

theorem factor_odd (k : Nat) (h : 0<k) : factor k%2=1 := by
  have w (b : Nat) : gain b k%2=1 := oddGain b k h
  have oddmul (x y : Int) (u : x%2=1) (v : y%2=1) : (x*y)%2=1 := by
    rw [Int.mul_emod,u,v];decide
  have q : gain 4 k^3%2=1 := by
    rw [Int.pow_succ,Int.pow_succ,Int.pow_one]
    exact oddmul _ _ (oddmul _ _ (w 4) (w 4)) (w 4)
  have r : (gain 7 k-gain 4 k)%2=0 := by have := w 7;have := w 4;omega
  have z : (gain 1 k*gain 7 k*(gain 7 k-gain 4 k))%2=0 := by
    rw [Int.mul_emod,r,Int.mul_zero];decide
  exact oddmul _ _ (by rw [Int.add_emod,z,q];decide) (w 2)

theorem preserve {a : Filter} {d i e : Nat} {v : Int}
    (w : ∀ q, a q d (shell i e) = v*(q:Int)^e) (b q : Nat) :
    bump b a q d (shell i e) = (gain b e*v)*(q:Int)^e := by
  simp only [bump,w,Int.natCast_mul,Int.mul_pow,gain]
  grind

theorem start_eval (d i e q : Nat) : start q d (shell i e) =
    (if d=i then gain 2 e else 0)*(q:Int)^e := by
  simp only [start,shell,Int.natCast_mul,Int.mul_pow]
  by_cases h : d=i
  · simp only [if_pos h,gain,Int.sub_mul]
  · simp [h]

theorem isolated_eval (d i e q : Nat) : isolated q d (shell i e) =
    (if d=i then factor e else 0)*(q:Int)^e := by
  have a:=start_eval d i e
  rw [isolated, preserve (preserve (preserve a 7) 7) 1,
    preserve (preserve (preserve a 7) 4) 1,preserve (preserve (preserve a 4) 4) 4]
  by_cases h : d=i
  · simp only [if_pos h,factor,Int.pow_succ]
    grind
  · simp [h]

theorem isolated_dot (d i q : Nat) (m : Int) (h : d≠i) : isolated q d (dot i m)=0 := by
  simp [isolated,bump,start,dot,h]

#print axioms isolated_eval
#print axioms factor_odd
end
end Geodesics.Hex
