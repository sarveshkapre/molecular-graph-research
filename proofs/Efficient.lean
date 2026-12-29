import Aggregate
import Mass

namespace Geodesics.Packed
open Net Pyrene Synthesis FiniteDiff
set_option autoImplicit false
noncomputable section

def level (k : Nat) := k.log2+1
def half (k : Nat) := (k+1)/2
def distance (k t : Nat) := shell (level (t+k)) (half k) (level k)
def order (k t : Nat) := bound (level (t+k)) (half k) (level k)

theorem cylinder (k t : Nat) (hk : 0<k) (ht : 0<t) :
    Packet (distance k t) (order k t)
      (transfer (stencil k t).1 (stencil k t).2) := by
  have allowed (q : Nat) (p : q∈List.range' t (k+1)) :
      0<q ∧ q<2^(level (t+k)) := by
    obtain ⟨r,b,h⟩:=List.mem_range'.mp p
    have h1 : t+k<2^(level (t+k)):=Nat.lt_log2_self
    omega
  have eq : (stencil k t).1.length=(stencil k t).2.length := by
    cases k with
    | zero => omega
    | succ i => exact balanced i t
  have belongs (v : Nat) (g : v∈(stencil k t).1 ∨ v∈(stencil k t).2) :
      v∈List.range' t (k+1) := by
    obtain ⟨l,h⟩:=FiniteDiff.range k t v g
    exact List.mem_range'.mpr ⟨v-t,by omega,by omega⟩
  have a : k<2^(level k):=Nat.lt_log2_self
  have b : t+k<2^(level (t+k)):=Nat.lt_log2_self
  refine apply_compressed _ _ _ _ _ _ (by omega) (by unfold half;omega)
    (by rw [List.length_range'];omega) ?_ allowed (List.nodup_range') (fun v u => belongs v (.inl u))
    (fun v u => belongs v (.inr u)) eq
  rw [width,←Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold half;omega)

theorem compressed_sharp (k t : Nat) (hk : 0 < k) (ht : 0 < t) :
    ∃ G H : Net, Admissible (order k t) G H ∧
      ¬G.Iso H ∧
      (∀ d e, e < k → G.atDistance d e = H.atDistance d e) ∧
      (G.atDistance (distance k t) k - H.atDistance (distance k t) k = fac k) ∧
      (∀ d z : Nat, G.cell d z ≠ H.cell d z ↔ d=distance k t ∧ t≤z ∧ z≤t+k) := by
  obtain ⟨G,H,ad,_,hdr⟩:=(cylinder k t hk ht).extract
  let D := distance k t
  have vals (d e : Nat) (he : e≤k) :
      G.atDistance d e-H.atDistance d e=if d=D ∧ e=k then fac k else 0 := by
    rw [hdr,stencil_moment k t e he]
    unfold D
    (repeat' split) <;> omega
  have cells (d z : Nat) (h : G.cell d z ≠ H.cell d z) :
      d=D ∧ t≤z ∧ z≤t+k := by
    have a:=recover_cells (G:=G) (H:=H) (D:=D)
      (b:=difference (stencil k t).1 (stencil k t).2)
      (fun j e => by rw [difference_moment];exact hdr j e) d z
    rw [difference_coeff,count_points,count_points] at a
    have v : d=D := by
      apply Classical.byContradiction
      intro hn;rw [if_neg hn] at a;omega
    refine ⟨v,FiniteDiff.range k t z ?_⟩
    by_cases p : z∈(stencil k t).1
    · exact .inl p
    by_cases q : z∈(stencil k t).2
    · exact .inr q
    rw [if_pos v,List.count_eq_zero.mpr p,List.count_eq_zero.mpr q] at a
    omega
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

end
end Geodesics.Packed
