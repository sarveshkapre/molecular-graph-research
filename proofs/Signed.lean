import Recovery
/-! Positive leading term for an alternating finite difference on arbitrary nodes. -/
namespace Geodesics.Recovery
open Pyrene Synthesis
set_option autoImplicit false

theorem monic (xs : List Int) (b : Bins)
    (low : ∀ e, e < xs.length → moment b e = 0) :
    moment (applyRoots xs b) 0 = moment b xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have l : ∀ e, e < xs.length → moment (removeAt x b) e = 0 := by
      intro e he
      rw [shift,low _ (by simp;omega),low _ (by simp;omega)]
      simp
    rw [applyRoots,ih _ l,shift,low xs.length (by simp)]
    simp

theorem isolated (xs : List Int) (b : Bins) (p : Int)
    (cov : ∀ q, coeff b q ≠ 0 → q=p ∨ q ∈ xs)
    (lo : ∀ e, e < xs.length → moment b e = 0) :
    moment b xs.length = product xs p * coeff b p := by
  rw [← monic xs b lo,drop_spec _ p,Int.pow_zero,Int.mul_one,apply_cell]
  suffices h : ∀ q, coeff (drop p (applyRoots xs b)) q = 0 by
    rw [zero_if_empty _ h,Int.zero_add]
  intro q
  rw [drop_coeff,apply_cell]
  by_cases he : q=p
  · rw [if_pos he]
  rw [if_neg he]
  by_cases hn : coeff b q = 0
  · rw [hn,Int.mul_zero]
  rw [(root_iff xs q).mpr ((cov q hn).resolve_left he),Int.zero_mul]

theorem posprod (xs : List Nat) (n : Nat) (large : ∀ q ∈ xs, n > q) :
    0 < product (xs.map (fun n : Nat => (n:Int))) n := by
  induction xs with
  | nil => exact (by decide : 0 < (1:Int))
  | cons q xs ih =>
    rw [List.map_cons,product]
    exact Int.mul_pos (by have := large q (by simp); omega)
      (ih (fun p hp => large p (by simp [hp])))

theorem top_pos (x : Nat) (xs a b : List Nat)
    (large : ∀ q ∈ xs, x>q) (head : x ∈ a)
    (ca : ∀ q ∈ a, q ∈ x::xs) (cb : ∀ q ∈ b, q ∈ xs)
    (lo : ∀ e, e < xs.length → transfer a b e = 0) :
    0 < transfer a b xs.length := by
  let roots' := xs.map (fun n : Nat => (n:Int))
  have len : roots'.length=xs.length := List.length_map _
  have cov (q : Int) (hn : coeff (difference a b) q ≠ 0) : q = x ∨ q ∈ roots' := by
    rw [difference_coeff] at hn
    have aux (c : List Nat) (h : coeff (points c) q ≠ 0) : ∃ t ∈ c, (t:Int) = q := by
      have : q ∈ (points c).map Prod.fst := Classical.byContradiction (fun o => h (coeff_out _ _ o))
      simpa [points,Function.comp_def] using this
    by_cases h : coeff (points a) q=0
    · obtain ⟨t,ht,rfl⟩ := aux b (by omega)
      exact .inr (List.mem_map.mpr ⟨t,cb t ht,rfl⟩)
    obtain ⟨t,ht,rfl⟩ := aux a h
    rcases List.mem_cons.mp (ca t ht) with eq|mem
    · rw [eq]; exact .inl rfl
    · exact .inr (List.mem_map.mpr ⟨t,mem,rfl⟩)
  have main := isolated roots' (difference a b) x cov (fun e h =>
    by rw [difference_moment,lo e (by omega)])
  have no : x ∉ b := fun hn => Nat.lt_irrefl _ (large x (cb x hn))
  rw [len,difference_moment,difference_coeff,count_points,count_points,
    List.count_eq_zero.mpr no] at main
  rw [main]
  have := List.count_pos_iff.mpr head
  exact Int.mul_pos (posprod xs x large) (by omega)

def times (ls : List Nat) : Nat → List Nat
  | 0 => []
  | i+1 => ls ++ times ls i

theorem times_mem (q : Nat) (ls : List Nat) (n : Nat) : q ∈ times ls n ↔ q ∈ ls ∧ 0<n := by
  induction n with
  | zero => simp [times]
  | succ n ih => simp [times,ih];grind

theorem times_mul (a b : List Nat) (n e : Nat) :
    transfer (times a n) (times b n) e = (n:Int)*transfer a b e := by
  induction n with
  | zero => simp [times,transfer]
  | succ n ih =>
    rw [times,times,Lattice.join_transfer,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

def pattern : List Nat → (Nat → Prop) → (Nat → Prop) → Prop
  | [],_,_ => True
  | q::qs,P,N => P q ∧ pattern qs N P

theorem initial (l : List Nat) (P N : Nat → Prop) (h : pattern l P N) :
    pattern l.dropLast P N := by
  induction l generalizing P N with
  | nil => exact True.intro
  | cons q t ih =>
    by_cases ht : t=[]
    · subst t;exact True.intro
    rw [List.dropLast_cons_of_ne_nil ht]
    rw [pattern] at h
    exact ⟨h.1,ih N P h.2⟩
end Geodesics.Recovery
