import Realize

namespace Geodesics.FiniteDiff
open Pyrene
set_option autoImplicit false

def fac : Nat → Int
  | 0 => 1
  | k+1 => ((k:Int)+1)*fac k

def fall (x : Int) : Nat → Int
  | 0 => 1
  | k+1 => (x-k)*fall x k

theorem fac_pos (k : Nat) : 0 < fac k := by
  induction k with
  | zero => decide
  | succ k ih => rw [fac]; exact Int.mul_pos (by omega) ih

theorem advance (x : Int) (k : Nat) : fall (x+1) (k+1) = (x+1)*fall x k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,ih,fall,Int.natCast_succ]
    grind

theorem delta (x : Int) (k : Nat) :
    fall (x+1) (k+1) - fall x (k+1) = ((k:Int)+1)*fall x k := by
  rw [advance,fall]; grind

theorem fall_zero (k : Nat) : fall 0 (k+1) = 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [fall,ih,Int.mul_zero]

theorem fact_dvd (k : Nat) (x : Int) : fac k ∣ fall x k := by
  induction k generalizing x with
  | zero => exact Int.dvd_refl _
  | succ k ih =>
    have incr (z : Int) : fac (k+1) ∣ fall (z+1) (k+1) - fall z (k+1) := by
      rw [delta,fac]
      exact Int.mul_dvd_mul_left _ (ih _)
    have forward (n : Nat) : fac (k+1) ∣ fall n (k+1) := by
      induction n with
      | zero => simp [fall_zero]
      | succ n h =>
        rw [Int.natCast_succ]
        have hd := Int.dvd_add (incr n) h
        simpa using hd
    have backward (n : Nat) : fac (k+1) ∣ fall (-(n:Int)) (k+1) := by
      induction n with
      | zero => simp [fall_zero]
      | succ n h =>
        have u := incr (-((n+1:Nat):Int))
        rw [show -((n+1:Nat):Int) + 1 = -(n:Int) by omega] at u
        have hd := Int.dvd_sub h u
        rw [show ∀ a b : Int, a - (a - b) = b from fun _ _ => by omega] at hd
        exact hd
    cases x with
    | ofNat n => exact forward n
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1:Nat):Int) by omega]
      exact backward (n+1)

def falling (s : Bins) (k : Nat) := (s.map (fun p => p.2*fall p.1 k)).sum

theorem falling_dvd (s : Bins) (k : Nat) : fac k ∣ falling s k := by
  induction s with
  | nil => simp [falling]
  | cons p t ih =>
    change fac k ∣ p.2 * fall p.1 k + falling t k
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (fact_dvd ..)) ih

theorem transform (s : Bins) (k : Nat) :
    falling s (k+1) = falling (removeAt k s) k := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    change p.2 * fall p.1 (k+1) + falling t (k+1) =
      p.2 * (p.1-k) * fall p.1 k + falling (removeAt k t) k
    rw [ih,fall,Int.mul_assoc]

theorem triangular (s : Bins) (k : Nat) (h : ∀ e, e < k → moment s e = 0) :
    falling s k = moment s k := by
  induction k generalizing s with
  | zero => simp [falling,fall,moment]
  | succ k ih =>
    rw [transform,ih (removeAt k s) (by
       intro e he
       rw [shift,h _ (by omega),h _ (by omega)]
       simp),shift,h k (by omega)]
    simp

/-- A universal integrality obstruction at the first nonvanishing power.
    No graph or distinctness assumptions on the bins are necessary. -/
theorem divisibility (s : Bins) (k : Nat) (h : ∀ e, e < k → moment s e = 0) :
    fac k ∣ moment s k := by
  rw [← triangular s k h]; exact falling_dvd _ _

theorem divisor (G H : Net) (d k : Nat)
    (h : ∀ e, e < k → G.atDistance d e = H.atDistance d e) :
    fac k ∣ G.atDistance d k - H.atDistance d k := by
  let s := atLength G.histogram d ++ opposite (atLength H.histogram d)
  have e (i : Nat) : moment s i = G.atDistance d i - H.atDistance d i := by
    rw [show s = _ ++ _ from rfl,mom_add,minus_moment]
    rfl
  rw [← e]
  apply divisibility
  intro i hi
  rw [e,h _ hi]; simp

theorem minimum (G H : Net) (d k : Nat)
    (h : ∀ e, e < k → G.atDistance d e = H.atDistance d e)
    (ne : G.atDistance d k ≠ H.atDistance d k) :
    fac k ≤ G.atDistance d k - H.atDistance d k ∨
    fac k ≤ H.atDistance d k - G.atDistance d k := by
  have v := divisor G H d k h
  by_cases a : H.atDistance d k < G.atDistance d k
  · exact .inl (Int.le_of_dvd (by omega) v)
  · have u := Int.dvd_neg.mpr v
    rw [Int.neg_sub] at u
    exact .inr (Int.le_of_dvd (by omega) u)
end Geodesics.FiniteDiff
