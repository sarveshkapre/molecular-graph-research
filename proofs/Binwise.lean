import Invert

namespace Geodesics
open Pyrene
set_option autoImplicit false

def lengths (s : Arm) (e : Nat) : Bins :=
  s.map fun p => ((2:Int)^p.1,(p.2:Int)^e)

/-- The exact, uncompressed collection of multiplicities at distance d.
    Zero weights allow avoiding any assumption on the number of bins. -/
def atLength (s : Arm) (d : Nat) : Bins :=
  s.map fun p => ((p.2:Int), if p.1 = d then 1 else 0)

theorem lengths_spec (s : Arm) (e i : Nat) :
    moment (lengths s e) i = score e (2^i) s := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    change moment (((2:Int)^p.1,(p.2:Int)^e)::lengths t e) i =
      term e (2^i) p + score e (2^i) t
    rw [moment_cons,ih,term]
    simp only
    rw [← Int.pow_mul,← Int.pow_mul,Nat.mul_comm p.1,Int.mul_comm]

theorem lengths_coeff (s : Arm) (e d : Nat) :
    coeff (lengths s e) (2^d) = moment (atLength s d) e := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    change coeff (((2:Int)^p.1,(p.2:Int)^e)::lengths t e) (2^d) =
      moment (((p.2:Int),if p.1 = d then 1 else 0)::atLength t d) e
    rw [coeff_cons,moment_cons,ih]
    by_cases h : p.1 = d <;> simp [geom_inj,h]

/-- Evaluating x at powers of two suffices to extract each length.
    This uses no external polynomial identity oracle. -/
theorem coefficient (s t : Arm) (e D d : Nat) (c : Int)
    (h : ∀ x : Int, score e x s - score e x t = x^D * c) :
    moment (atLength s d) e - moment (atLength t d) e = if d = D then c else 0 := by
  have hc := invert (lengths s e) (lengths t e) [(2^D,c)] (by
    intro i
    rw [lengths_spec,lengths_spec,h]
    simp only [moment,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Int.add_zero]
    rw [← Int.pow_mul,← Int.pow_mul,Nat.mul_comm,Int.mul_comm]) (2^d)
  rw [lengths_coeff,lengths_coeff] at hc
  simpa [coeff,geom_inj,eq_comm] using hc

namespace Net
def atDistance (G : Net) (d e : Nat) := moment (atLength G.histogram d) e
def cell (G : Net) (d : Nat) (q : Int) := coeff (atLength G.histogram d) q

theorem cell_is_count (G : Net) (d : Nat) (q : Int) :
    G.cell d q =
      ((G.histogram.filter (fun t => t.1 == d && (t.2:Int) == q)).length : Int) := by
  unfold cell
  generalize G.histogram = s
  induction s with
  | nil => rfl
  | cons p t ih =>
    change coeff (((p.2:Int),if p.1 = d then 1 else 0)::atLength t d) q = _
    rw [coeff_cons,ih]
    by_cases hd : p.1=d <;> by_cases hq : (p.2:Int)=q <;> simp [hd,hq] <;> omega

end Net
namespace Device

theorem by_distance (n d e : Nat) :
    (high n).atDistance d e - (low n).atDistance d e =
    if d = length n then gap e (n+1) else 0 :=
  coefficient _ _ e (length n) d _ (index_formula n e)

theorem by_bin (n d : Nat) (q : Int) :
    (high n).cell d q - (low n).cell d q =
    if d = length n then coeff (witness (n+1)) q else 0 := by
  by_cases h : d = length n
  · rw [if_pos h]
    refine invert _ _ _ (fun e => ?_) q
    rw [witness_spec]
    exact (by_distance n d e).trans (if_pos h)
  · rw [if_neg h]
    have z : coeff [] q = 0 := rfl
    rw [← z]
    refine invert _ _ _ (fun e => ?_) q
    exact (by_distance n d e).trans (if_neg h)

theorem support (n d : Nat) (q : Int) :
    (high n).cell d q ≠ (low n).cell d q ↔
    d = length n ∧ ∃ j, j ≤ n+1 ∧ q = 2^j := by
  have h := by_bin n d q
  by_cases hd : d = length n
  · rw [if_pos hd] at h
    rw [← geometric]
    constructor
    · exact fun he => ⟨hd,by omega⟩
    · rintro ⟨_,h⟩; omega
  · rw [if_neg hd] at h
    simp [hd]; omega

theorem separates (n : Nat) :
    (∀ e, e < n+1 → ∀ d, (high n).atDistance d e = (low n).atDistance d e) ∧
    (∀ e, n+1 ≤ e → (low n).atDistance (length n) e < (high n).atDistance (length n) e) := by
  constructor
  · intro e he d
    have h := by_distance n d e
    rw [below _ _ he,ite_self] at h
    omega
  · intro e he
    have h := by_distance n (length n) e
    rw [if_pos rfl] at h
    have := positive_gap e (n+1) he
    omega

end Device
end Geodesics
