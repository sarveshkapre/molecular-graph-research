import Factorial

/-!
Evaluate the signed histogram polynomial at minus one. Repeated division by
X-1 has a short list description, and its first nonzero Taylor coefficient
controls parity. This argument uses no restriction on support locations.
-/
namespace Geodesics.Parity
open Pyrene FiniteDiff
set_option autoImplicit false

abbrev Series := List (Nat × Int)
def eval (s : Series) := (s.map fun p => p.2*(-1:Int)^p.1).sum
def ff (s : Series) (k : Nat) := (s.map fun p => p.2 * fall p.1 k).sum
def prefixSum (w : Int) : Nat → Series
 | 0 => []
 | i+1 => (i,w)::prefixSum w i
def reduce : Series → Series
 | [] => []
 | (x,w)::s => prefixSum w x ++ reduce s

theorem eval_sum (l r : Series) : eval (l++r)=eval l+eval r := by simp [eval]
theorem ff_sum (l r : Series) (k : Nat) : ff (l++r) k=ff l k+ff r k := by simp [ff]
theorem prefix_eval (w : Int) (n : Nat) :
    w*(-1:Int)^n=w-2*eval (prefixSum w n) := by
  induction n with
  | zero => simp [prefixSum,eval]
  | succ n ih =>
    change w*(-1:Int)^(n+1)=w-2*(w*(-1:Int)^n+eval (prefixSum w n))
    rw [Int.pow_succ,← Int.mul_assoc,ih];grind

theorem prefix_ff (w : Int) (n k : Nat) :
    w * fall n (k+1) = ((k:Int)+1)*ff (prefixSum w n) k := by
  induction n with
  | zero => simp [prefixSum,ff,fall_zero]
  | succ n ih =>
    change w * fall ((n+1:Nat):Int) (k+1) =
      ((k:Int)+1)*(w*fall n k+ff (prefixSum w n) k)
    have h:=FiniteDiff.delta n k
    rw [Int.natCast_succ]
    rw [Int.mul_add,←ih]
    rw [show fall ((n:Int)+1) (k+1)=((k:Int)+1)*fall n k+fall n (k+1) by omega]
    grind

theorem divided (s : Series) : eval s = ff s 0 - 2*eval (reduce s) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,w⟩
    change w*(-1:Int)^x+eval s=w*1+ff s 0-2*eval (prefixSum w x++reduce s)
    rw [eval_sum,prefix_eval];omega

theorem lower (s : Series) (i : Nat) :
    ff s (i+1) = ((i:Int)+1)*ff (reduce s) i := by
  induction s with
  | nil => simp [ff,reduce]
  | cons p s ih =>
    rcases p with ⟨x,w⟩
    change w*fall x (i+1)+ff s (i+1)=((i:Int)+1)*ff (prefixSum w x++reduce s) i
    rw [prefix_ff,ih,ff_sum,Int.mul_add]

theorem parity (s : Series) (k : Nat) (a : Int)
    (lo : ∀ i, i<k → ff s i=0) (hi : ff s k=fac k*a) :
    ∃ u : Int, eval s = (-2:Int)^k * (a+2*u) := by
  induction k generalizing s with
  | zero =>
    refine ⟨-eval (reduce s),?_⟩
    rw [divided,hi,fac];grind
  | succ k ih =>
    have old (i : Nat) (h : i<k) : ff (reduce s) i=0 := by
      have e:=lo (i+1) (by omega)
      rw [lower] at e
      exact Int.eq_of_mul_eq_mul_left (a:=(i:Int)+1) (by omega) (by rw [Int.mul_zero,e])
    rw [lower,fac,Int.mul_assoc] at hi
    obtain ⟨u,h⟩:=ih (reduce s) old (Int.eq_of_mul_eq_mul_left (by omega) hi)
    refine ⟨u,?_⟩
    rw [divided,lo 0 (by omega),h,Int.pow_succ,Int.mul_comm ((-2:Int)^k) (-2),Int.mul_assoc]
    omega

theorem size (s : Series) (k : Nat) (a : Int)
    (lo : ∀ i, i<k → ff s i=0) (hi : ff s k=fac k*(1+2*a)) :
    (2:Int)^k ≤ eval s ∨ (2:Int)^k ≤ -eval s := by
  obtain ⟨u,h⟩:=parity s k _ lo hi
  have ne : eval s≠0 := by
    rw [h];exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)
  have p (i : Nat) : (2:Int)^i ∣ (-2:Int)^i := by
    induction i with
    | zero => exact Int.dvd_refl _
    | succ i ih =>
      rw [Int.pow_succ,Int.pow_succ]
      exact Int.mul_dvd_mul ih (by decide)
  have d : (2:Int)^k ∣ eval s := by
    rw [h];exact Int.dvd_mul_of_dvd_left (p _)
  by_cases t : 0<eval s
  · exact .inl (Int.le_of_dvd t d)
  · exact .inr (Int.le_of_dvd (by omega) (Int.dvd_neg.mpr d))

end Geodesics.Parity
