import Lattice

/-!
One-sided support certificates for exact reconstruction of route cells.
Adjacent roots give non-negative factors on the integer lattice.
-/
namespace Geodesics.Recovery
open Pyrene Net
set_option autoImplicit false

def product : List Int → Int → Int
  | [],_ => 1
  | a::xs,q => (q-a)*product xs q

def applyRoots : List Int → Bins → Bins
  | [],s => s
  | a::xs,s => applyRoots xs (removeAt a s)

theorem root_iff (xs : List Int) (q : Int) : product xs q = 0 ↔ q ∈ xs := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih =>
    rw [product,Int.mul_eq_zero,ih,List.mem_cons]
    exact or_congr (by omega) Iff.rfl

theorem apply_cell (xs : List Int) (b : Bins) (q : Int) :
    coeff (applyRoots xs b) q = product xs q * coeff b q := by
  induction xs generalizing b with
  | nil => simp [product,applyRoots]
  | cons a xs ih => rw [applyRoots,ih,coeff_shift,product]; ac_rfl

theorem killed (xs : List Int) (b : Bins)
    (h : ∀ i, i ≤ xs.length → moment b i = 0) : moment (applyRoots xs b) 0 = 0 := by
  induction xs generalizing b with
  | nil => exact h 0 (by decide)
  | cons a xs ih =>
    apply ih
    intro i hi
    rw [shift,h _ (by simp; omega),h _ (by simp; omega)]
    simp

theorem lower (b : Bins) (h : ∀ q, 0 ≤ coeff b q) : 0 ≤ moment b 0 := by
  suffices aux : ∀ n : Nat, ∀ s : Bins, s.length ≤ n →
      (∀ q, 0 ≤ coeff s q) → 0 ≤ moment s 0 from aux b.length b (by omega) h
  intro n
  induction n with
  | zero =>
    intro s hs _
    have : s=[] := by simpa using hs
    subst s; decide
  | succ n ih =>
    rintro (_|⟨p,l⟩) hs hn
    · decide
    have hd := drop_short (p::l) p.1 (by simp)
    have small := ih (drop p.1 (p::l)) (by omega) (by
      intro q; rw [drop_coeff]; split; exact Int.le_refl _; apply hn)
    have := hn p.1
    rw [drop_spec _ p.1,Int.pow_zero,Int.mul_one]
    omega

theorem mass_zero (b : Bins) (h : ∀ q, 0 ≤ coeff b q)
    (z : moment b 0 = 0) (q : Int) : coeff b q = 0 := by
  have hd := lower (drop q b) (by
    intro p; rw [drop_coeff]; split; exact Int.le_refl _; apply h)
  rw [drop_spec _ q,Int.pow_zero,Int.mul_one] at z
  have := h q
  omega

theorem annihilate (b : Bins) (xs : List Int)
    (sign : ∀ q, 0 ≤ product xs q * coeff b q)
    (low : ∀ i, i ≤ xs.length → moment b i = 0) (q : Int) : coeff b q = 0 := by
  have h : ∀ u, coeff b u ≠ 0 → u ∈ xs := by
    intro u hu
    have h0 := mass_zero (applyRoots xs b)
      (fun p => by rw [apply_cell]; exact sign p) (killed xs b low) u
    rw [apply_cell] at h0
    exact (root_iff xs u).mp ((Int.mul_eq_zero.mp h0).resolve_right hu)
  apply recover
  intro i
  rw [← compress_exact b xs h]
  apply vanish
  intro j hj
  rw [compress_exact b xs h]
  rw [compress_len] at hj
  exact low j (by omega)

theorem histogram_pos (G : Net) (p : Pyrene.Term) (hp : p ∈ G.histogram) :
    0 < p.2 := by
  suffices aux : ∀ l, p ∈ G.pairs l → 0 < p.2 from aux _ hp
  intro l
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    rw [pairs,List.mem_append]
    rintro (h|h)
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      exact G.ok.pos _ _
    · exact ih h

theorem missing (G : Net) (d : Nat) (q : Int) (h : q < 1) : G.cell d q = 0 := by
  rw [cell_is_count]
  have hf : G.histogram.filter (fun t => t.1 == d && (t.2:Int) == q) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have := histogram_pos G p hp
    simp;omega
  rw [hf];rfl

/-- Agreement through the degree of a nonnegative polynomial implies full
    equality when all possible losses are among its roots. -/
theorem rigidity (G H : Net) (d : Nat) (xs : List Int)
    (nonneg : ∀ q : Int, 1 ≤ q → 0 ≤ product xs q)
    (oneSided : ∀ q, G.cell d q < H.cell d q → q ∈ xs)
    (h : ∀ i, i ≤ xs.length → G.atDistance d i = H.atDistance d i) (q : Int) :
    G.cell d q = H.cell d q := by
  let b := atLength G.histogram d ++ opposite (atLength H.histogram d)
  have eq (p : Int) : coeff b p = G.cell d p - H.cell d p := by
    unfold b; rw [coeff_add,minus_coeff,Int.sub_eq_add_neg];rfl
  have sign (p : Int) : 0 ≤ product xs p * coeff b p := by
    rw [eq]
    by_cases pos : 1 ≤ p
    · by_cases neg : G.cell d p < H.cell d p
      · rw [(root_iff xs p).mpr (oneSided p neg),Int.zero_mul]
        omega
      exact Int.mul_nonneg (nonneg p pos) (by omega)
    rw [missing G d p (by omega),missing H d p (by omega)]
    simp
  have low (i : Nat) (hi : i ≤ xs.length) : moment b i = 0 := by
    unfold b
    rw [mom_add,minus_moment]
    change G.atDistance d i + -H.atDistance d i = 0
    rw [h _ hi]; omega
  have := annihilate b xs sign low q
  rw [eq] at this;omega

/-- An optional boundary root at one, and adjacent pairs everywhere else. -/
def pairRoots : List Int → List Int
  | [] => []
  | a :: t => a :: (a+1) :: pairRoots t

def roots (boundary : Bool) (pairs : List Int) :=
  if boundary then 1 :: pairRoots pairs else pairRoots pairs

theorem safe (boundary : Bool) (pairs : List Int) (q : Int) (hq : 1 ≤ q) :
    0 ≤ product (roots boundary pairs) q := by
  have h : 0 ≤ product (pairRoots pairs) q := by
    induction pairs with
    | nil => exact (by decide : (0:Int) ≤ 1)
    | cons a xs ih =>
      rw [pairRoots,product,product,← Int.mul_assoc]
      apply Int.mul_nonneg _ ih
      by_cases t : q ≤ a
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
  cases boundary
  · exact h
  · exact Int.mul_nonneg (by omega : 0 ≤ q-1) h

theorem size (boundary : Bool) (pairs : List Int) :
    (roots boundary pairs).length = 2*pairs.length + boundary.toNat := by
  have h : (pairRoots pairs).length = 2*pairs.length := by
    induction pairs with
    | nil => rfl
    | cons a xs ih => simp only [pairRoots,List.length_cons];omega
  cases boundary <;> simp [roots,h]

/-- Reconstruction certificate for the distance shell of a reference graph H.
    Coverage only needs to be checked on H. G is completely unrestricted. -/
theorem reconstruct (G H : Net) (d : Nat) (boundary : Bool) (pairs : List Int)
    (cover : ∀ q, H.cell d q ≠ 0 → q ∈ roots boundary pairs)
    (h : ∀ i, i ≤ 2*pairs.length + boundary.toNat → G.atDistance d i = H.atDistance d i) :
    ∀ q, G.cell d q = H.cell d q := by
  refine rigidity G H d _ (safe boundary pairs) ?_ ?_
  · intro q hq
    have hz : 0 ≤ G.cell d q := by rw [cell_is_count]; omega
    exact cover q (by omega)
  · rw [size]; exact h
end Geodesics.Recovery
