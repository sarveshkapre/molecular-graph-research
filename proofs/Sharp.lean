import Stencil

namespace Geodesics
open Net Synthesis FiniteDiff
set_option autoImplicit false

theorem nonneg_keys (G : Net) (d : Nat) (q : Int) (hn : q < 0) : G.cell d q = 0 := by
  rw [cell_is_count]
  have h : (G.histogram.filter (fun t => t.1 == d && (t.2:Int) == q)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _
    simp; omega
  rw [h]; rfl

theorem support_minimum (G H : Net) (k d : Nat)
    (lo : ∀ e, e < k → G.atDistance d e = H.atDistance d e)
    (hi : G.atDistance d k ≠ H.atDistance d k)
    (ls : List Nat) (covers : ∀ q : Nat, G.cell d q ≠ H.cell d q → q ∈ ls) :
    k+1 ≤ ls.length := by
  have h := optimal G H k d lo hi (ls.map (fun n : Nat => (n:Int))) (by
    intro q he
    by_cases v : 0 ≤ q
    · exact List.mem_map.mpr ⟨q.toNat,covers _ (by rw [Int.toNat_of_nonneg v]; exact he),
                             Int.toNat_of_nonneg v⟩
    · have hneg : q < 0 := by omega
      rw [nonneg_keys G d q hneg,nonneg_keys H d q hneg] at he
      contradiction)
  simpa using h

theorem invariant_at_distance {G H : Net} (h : G.Iso H)
    (order : G.vertices.length = H.vertices.length) (e d : Nat) :
    G.atDistance d e = H.atDistance d e := by
  have hx (x : Int) : G.index e x - H.index e x = x^d * 0 := by
    have := Net.invariant h e x
    rw [ordered_unordered,ordered_unordered,order] at this
    rw [Int.mul_zero]; omega
  have h0 : G.atDistance d e - H.atDistance d e = 0 := by
    exact (coefficient G.histogram H.histogram e d d 0 hx).trans (ite_self ..)
  omega

/-- Simultaneous sharpness. For every positive order k and every starting
    multiplicity t, one pair of subcubic bipartite graphs attains both the
    k+1-bin minimum and the k! arithmetic minimum, at one bond distance. -/
theorem sharp_hierarchy (k t : Nat) (hk : 0 < k) (ht : 0 < t) :
    ∃ G H : Net, Admissible (1+2^k*(6*(t+k)+12)) G H ∧
      ¬G.Iso H ∧
      (∀ d e, e < k → G.atDistance d e = H.atDistance d e) ∧
      (G.atDistance (t+k+5) k - H.atDistance (t+k+5) k = fac k) ∧
      (∀ d z : Nat, G.cell d z ≠ H.cell d z ↔ d=t+k+5 ∧ t≤z ∧ z≤t+k) := by
  obtain ⟨G,H,ad,vals,cells⟩ := raw_sharp k t hk ht
  let D := t+k+5
  have lo (d e : Nat) (he : e < k) : G.atDistance d e = H.atDistance d e := by
    have h := vals d e (by omega)
    rw [if_neg (by omega)] at h
    omega
  have htop : G.atDistance D k - H.atDistance D k = fac k :=
    (vals D k (by omega)).trans (if_pos ⟨rfl,rfl⟩)
  have pos := fac_pos k
  have hi : G.atDistance D k ≠ H.atDistance D k := by omega
  refine ⟨G,H,ad,fun iso => hi (invariant_at_distance iso ad.2.2.2.2.1 k D),lo,htop,?_⟩
  intro d z
  refine ⟨cells d z, ?_⟩
  rintro ⟨rfl,hz,hz'⟩ he
  let interval := List.range' t (k+1)
  have belongs (v : Nat) (a : t ≤ v) (b : v ≤ t+k) : v ∈ interval := by
    rw [show interval = _ from rfl,List.mem_range']
    exact ⟨v-t,by omega,by omega⟩
  have shorter := List.length_erase_of_mem (belongs z hz hz')
  have le := support_minimum G H k D (lo D) hi (interval.erase z) (by
    intro v hv
    have ne : v ≠ z := fun eq => by subst v; exact hv he
    rw [List.mem_erase_of_ne ne]
    obtain ⟨_,a,b⟩ := cells D v hv
    exact belongs _ a b)
  have hl : interval.length = k+1 := List.length_range'
  omega

end Geodesics
