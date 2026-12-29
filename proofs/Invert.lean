import Unordered
namespace Pyrene
set_option autoImplicit false

def coeff (s : Bins) (q : Int) :=
  (s.map fun p => if p.1 = q then p.2 else 0).sum

theorem coeff_cons (t : Bins) (p : Int × Int) (q : Int) :
    coeff (p::t) q = (if p.1 = q then p.2 else 0) + coeff t q := by
  simp only [coeff,List.map_cons,List.sum_cons]

theorem moment_cons (t : Bins) (p : Int × Int) (e : Nat) :
    moment (p::t) e = p.2*p.1^e + moment t e := by
  simp only [moment,List.map_cons,List.sum_cons]

theorem coeff_shift (s : Bins) (r q : Int) :
    coeff (removeAt r s) q = (q - r) * coeff s q := by
  induction s with
  | nil => simp [coeff,removeAt]
  | cons p t ih =>
    change coeff ((p.1,p.2*(p.1-r))::removeAt r t) q = _
    rw [coeff_cons,ih,coeff_cons]
    by_cases h : p.1 = q <;> simp [h] <;> grind

theorem only_term (s : Bins) (q : Int)
    (h : ∀ p ∈ s, p.1 = q ∨ p.2 = 0) :
    coeff s q = moment s 0 := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    rw [coeff_cons,moment_cons,ih (fun v hv => h v (by simp [hv]))]
    rcases h p (by simp) with e|e <;> simp [e]

/-- Uniqueness of a finite signed discrete measure from all its moments.
    Repeated keys, zero coefficients, and an empty list are allowed. -/
theorem recover (s : Bins) (q : Int) (h : ∀ i, moment s i = 0) :
    coeff s q = 0 := by
  suffices aux : ∀ (keys : List Int) (b : Bins), (∀ i, moment b i = 0) →
      (∀ p ∈ b, p.1 = q ∨ p.2 = 0 ∨ p.1 ∈ keys) → coeff b q = 0 by
    refine aux (s.map Prod.fst) s h ?_
    exact fun p hp => .inr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))
  intro keys
  induction keys with
  | nil =>
    intro b hb hk
    rw [only_term b q (by simpa using hk)]
    exact hb 0
  | cons v l ih =>
    intro b hb hk
    by_cases e : v = q
    · apply ih b hb
      intro p hp
      have hs := hk p hp
      simp only [List.mem_cons] at hs
      grind
    · have hs : ∀ i, moment (removeAt v b) i = 0 := by
        intro i
        rw [shift,hb,hb]
        simp
      have hit := ih (removeAt v b) hs (by
        intro p hp
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
        have hs := hk u hu
        simp only [List.mem_cons] at hs
        rcases hs with eq|eq|eq|hm
        · exact .inl eq
        · exact .inr (.inl (by simp [eq]))
        · exact .inr (.inl (by simp [eq]))
        · exact .inr (.inr hm))
      rw [coeff_shift] at hit
      rcases Int.mul_eq_zero.mp hit with hq|hq
      · omega
      · exact hq

def opposite (s : Bins) := s.map fun p => (p.1,-p.2)

theorem minus_moment (s : Bins) (e : Nat) : moment (opposite s) e = -moment s e := by
  induction s with
  | nil => simp [opposite,moment]
  | cons p t ih =>
    change moment ((p.1,-p.2)::opposite t) e = _
    rw [moment_cons,ih,moment_cons]
    simp only [Int.neg_mul]
    omega

theorem minus_coeff (s : Bins) (q : Int) : coeff (opposite s) q = -coeff s q := by
  induction s with
  | nil => simp [opposite,coeff]
  | cons p t ih =>
    change coeff ((p.1,-p.2)::opposite t) q = _
    rw [coeff_cons,ih,coeff_cons]
    by_cases h : p.1 = q <;> simp [h] <;> omega

theorem mom_add (s t : Bins) (i : Nat) : moment (s++t) i = moment s i+moment t i := by
  simp only [moment,List.map_append,List.sum_append]
theorem coeff_add (s t : Bins) (q : Int) : coeff (s++t) q = coeff s q+coeff t q := by
  simp only [coeff,List.map_append,List.sum_append]

theorem invert (a b c : Bins) (h : ∀ i, moment a i - moment b i = moment c i)
    (q : Int) : coeff a q - coeff b q = coeff c q := by
  have r := recover (a++opposite b++opposite c) q (by
    intro i
    rw [mom_add,mom_add,minus_moment,minus_moment]
    have := h i
    omega)
  rw [coeff_add,coeff_add,minus_coeff,minus_coeff] at r
  omega

/-- If a given coefficient is zero, its entire group of terms can be dropped. -/
def drop (q : Int) (s : Bins) := s.filter fun p => p.1 != q

theorem drop_spec (s : Bins) (q : Int) (e : Nat) :
    moment s e = moment (drop q s) e + coeff s q * q^e := by
  induction s with
  | nil => simp [moment,coeff,drop]
  | cons p t ih =>
    rw [moment_cons,coeff_cons,ih]
    by_cases h : p.1 = q
    · have hd : drop q (p::t) = drop q t := by simp [drop,h]
      rw [hd,if_pos h,h,Int.add_mul]; omega
    · have hd : drop q (p::t) = p :: drop q t := by simp [drop,h]
      rw [hd,if_neg h,moment_cons]; simp only [Int.zero_add]; omega

theorem drop_short (s : Bins) (q : Int) (h : q ∈ s.map Prod.fst) :
    (drop q s).length < s.length := by
  induction s with
  | nil => simp at h
  | cons p t ih =>
    by_cases hq : p.1 = q
    · have hd : drop q (p::t) = drop q t := by simp [drop,hq]
      have hle : (drop q t).length ≤ t.length := List.length_filter_le _ _
      rw [hd,List.length_cons]; omega
    · have hn : q ≠ p.1 := Ne.symm hq
      have hd : drop q (p::t) = p::drop q t := by simp [drop,hq]
      rw [hd,List.length_cons,List.length_cons]
      apply Nat.succ_lt_succ
      exact ih (by simpa [hn] using h)

theorem coeff_out (s : Bins) (q : Int) (h : q ∉ s.map Prod.fst) : coeff s q = 0 := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [coeff_cons,if_neg (Ne.symm h.1),ih h.2,Int.zero_add]

theorem minimal (k : Nat) (s : Bins) (h : ∀ i, moment s i = gap i k) :
    k+1 ≤ s.length := by
  apply bins_needed _ k
  · intro i hi
    rw [h,below _ k hi]
  · rw [h]
    have := positive_gap k k (by omega)
    omega

theorem witness_nonzero (k : Nat) (q : Int) :
    coeff (witness k) q ≠ 0 ↔ q ∈ (witness k).map Prod.fst := by
  constructor
  · exact fun h => Classical.byContradiction fun no => h (coeff_out _ _ no)
  · intro hq z
    have hl := minimal k (drop q (witness k)) (by
      intro i
      have := drop_spec (witness k) q i
      rw [z,Int.zero_mul,Int.add_zero,witness_spec] at this
      exact this.symm)
    have hs := drop_short _ _ hq
    have hw : (witness k).length = k+1 := by rw [witness,bins_len,coeff_len]
    omega

theorem keys_geom (xs : List Int) (r q : Int) :
    q ∈ (bins r xs).map Prod.fst ↔ ∃ j, j < xs.length ∧ q = r*2^j := by
  induction xs generalizing r with
  | nil => simp [bins]
  | cons v t ih =>
    simp only [bins,List.map_cons,List.mem_cons,ih,List.length_cons]
    constructor
    · rintro (h|⟨j,hj,h⟩)
      · exact ⟨0,by omega,by simpa using h⟩
      · refine ⟨j+1,by omega,?_⟩
        rw [h,Int.pow_succ]; ac_rfl
    · rintro ⟨_|j,hj,h⟩
      · left; simpa using h
      · right
        refine ⟨j,by omega,?_⟩
        rw [h,Int.pow_succ]; ac_rfl

theorem geometric (k : Nat) (q : Int) :
    coeff (witness k) q ≠ 0 ↔ ∃ j, j ≤ k ∧ q = 2^j := by
  rw [witness_nonzero,witness,keys_geom,coeff_len]
  simp [Nat.lt_succ_iff]

theorem geom_inj (a b : Nat) : (2:Int)^a = 2^b ↔ a = b := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with l|eq|g
    · have := Int.pow_lt_pow_of_lt (a := 2) (by decide) l; omega
    · exact eq
    · have := Int.pow_lt_pow_of_lt (a := 2) (by decide) g; omega
  · exact fun h => by rw [h]

end Pyrene
