import Binwise

namespace Pyrene
set_option autoImplicit false

theorem drop_coeff (s : Bins) (r q : Int) :
    coeff (drop r s) q = if q = r then 0 else coeff s q := by
  induction s with
  | nil => simp [coeff,drop]
  | cons p t ih =>
    by_cases h : p.1=r
    · have hd : drop r (p::t) = drop r t := by simp [drop,h]
      rw [hd,ih,coeff_cons]
      by_cases hn : q=r <;> simp [h,hn,Ne.symm]
    · have hd : drop r (p::t) = p::drop r t := by simp [drop,h]
      rw [hd,coeff_cons,coeff_cons,ih]
      by_cases hn : q=r <;> simp [hn,h]

theorem zero_if_empty (s : Bins) (z : ∀ q, coeff s q = 0) (e : Nat) :
    moment s e = 0 := by
  suffices aux : ∀ (n : Nat) (b : Bins), b.length ≤ n → (∀ q, coeff b q = 0) → moment b e = 0 from
    aux s.length s (by omega) z
  intro n
  induction n with
  | zero =>
    intro b h _
    have hb : b = [] := by simpa using h
    subst b; rfl
  | succ n ih =>
    intro s h z
    cases s with
    | nil => rfl
    | cons p l =>
      have short := drop_short (p::l) p.1 (by simp)
      rw [drop_spec _ p.1 e,z,Int.zero_mul,Int.add_zero]
      exact ih _ (by omega) (fun q => by rw [drop_coeff,z,ite_self])

def compress (s : Bins) : List Int → Bins
  | [] => []
  | r::l => (r,coeff s r)::compress (drop r s) l

theorem compress_len (s : Bins) (ls : List Int) :
    (compress s ls).length = ls.length := by
  induction ls generalizing s with
  | nil => rfl
  | cons r l ih => rw [compress,List.length_cons,ih,List.length_cons]

theorem compress_exact (s : Bins) (ls : List Int)
    (h : ∀ q, coeff s q ≠ 0 → q ∈ ls) (e : Nat) :
    moment (compress s ls) e = moment s e := by
  induction ls generalizing s with
  | nil =>
    exact (zero_if_empty s (fun q => Classical.byContradiction
      fun hn => List.not_mem_nil (h q hn)) e).symm
  | cons r l ih =>
    have new : ∀ q, coeff (drop r s) q ≠ 0 → q ∈ l := by
      intro q hn
      rw [drop_coeff] at hn
      by_cases a : q = r
      · simp [a] at hn
      · rw [if_neg a] at hn
        simpa [a] using h q hn
    rw [compress,moment_cons,ih _ new,drop_spec s r e]
    exact Int.add_comm ..

end Pyrene

namespace Geodesics
open Pyrene

/-- A lower bound on *actual changed multiplicities* at any distance, for any
    graph pair. Even repeated keys in a purported cover cannot evade it. -/
theorem optimal (G H : Net) (k d : Nat)
    (lo : ∀ e, e < k → G.atDistance d e = H.atDistance d e)
    (hi : G.atDistance d k ≠ H.atDistance d k)
    (ls : List Int) (cover : ∀ q, G.cell d q ≠ H.cell d q → q ∈ ls) :
    k+1 ≤ ls.length := by
  let a := atLength G.histogram d
  let b := atLength H.histogram d
  let s := a ++ opposite b
  have hs : ∀ q, coeff s q ≠ 0 → q ∈ ls := by
    intro q h
    rw [show s = a ++ opposite b from rfl,coeff_add,minus_coeff] at h
    apply cover
    change coeff a q ≠ coeff b q
    omega
  have h (e : Nat) : moment (compress s ls) e = G.atDistance d e - H.atDistance d e := by
    rw [compress_exact s ls hs]
    unfold s
    rw [mom_add,minus_moment]
    rfl
  rw [← compress_len s ls]
  apply bins_needed
  · intro i he
    rw [h,lo _ he]
    omega
  · rw [h]
    omega

end Geodesics
