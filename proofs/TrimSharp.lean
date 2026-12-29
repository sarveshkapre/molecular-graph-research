import TrimGraph
/-! Explicit cost and distance estimates. Large constants are chosen for
a transparent symbolic proof, not for building the smallest examples. -/
namespace Geodesics.Trim
open Packed (level)
open LinearPack
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem scale_bounds (k : Nat) (p : 0<k) :
    depth k≤39*level k ∧ 2^depth k≤2^35*((level k)^3*k^2) := by
  have ⟨u,v,r⟩:=dimensions k p
  have w : 0<level k:=Nat.succ_pos _
  have s : 0<span k := Nat.mul_pos (Nat.mul_pos (by decide) u) (Nat.succ_pos _)
  have t : span k≤2^30*pool k := by unfold span stretch;omega
  constructor
  · apply Tarry.log_le s
    have y:=Nat.lt_of_le_of_lt t (Nat.mul_lt_mul_of_pos_left r (by decide : 0<2^30))
    rw [←Nat.pow_add] at y
    exact Nat.lt_of_lt_of_le y (Nat.pow_le_pow_right (by decide) (by omega))
  have e:=Nat.log2_self_le (n:=span k) (by omega)
  rw [Nat.mul_assoc 16] at v
  rw [depth,level,Nat.pow_succ];omega

theorem estimates (k v : Nat) (p : 0<k) (q : level k≤v^2) :
    cost k v≤2^57*(level k)^6*v*k^2 ∧ shell k v≤2^13*(level k)^2*v := by
  let w:=level k
  let A:=w^3*k^2
  let B:=w^2*v
  have w0 : 0<w:=Nat.succ_pos _
  have v0 : 0<v := by
    change w≤v^2 at q
    cases v with
    | zero => simp at q;omega
    | succ => exact Nat.succ_pos _
  have a : 0<A:=Nat.mul_pos (Nat.pow_pos w0) (Nat.pow_pos p)
  have b : 0<B:=Nat.mul_pos (Nat.pow_pos w0) v0
  have wB : w≤B:=Nat.le_trans (show w≤w^2 by simpa using Nat.pow_le_pow_right w0 (by decide : 1≤2))
     (Nat.le_mul_of_pos_right _ v0)
  have ⟨d,e⟩:=scale_bounds k p
  change depth k≤39*w at d
  change 2^depth k≤2^35*A at e
  have bw : width k v≤936*B := by
    unfold width rate
    apply Nat.le_trans (Nat.mul_le_mul_right _ d)
    unfold B w
    rw [Nat.pow_two,show (936:Nat)=39*24 from rfl];exact Nat.le_of_eq (by ac_rfl)
  have small : Packed.radius (frame (width k v)) (depth k)≤5700*B := by
    unfold Packed.radius frame;omega
  have fee : per (width k v) (depth k)≤53000*B := by
    unfold per Slim.capacity bits;omega
  have s1:=Nat.mul_le_mul e fee
  have eq : 2^35*A*(53000*B)=2^35*53000*(A*B) := by ac_rfl
  rw [eq] at s1
  have l:=Nat.le_mul_of_pos_left B a
  have r:=Nat.le_mul_of_pos_right A b
  have yy : LinearPack.cost (width k v) (depth k) (depth k)≤2^51*(A*B) := by
    unfold LinearPack.cost;omega
  have z:=Nat.mul_le_mul (show depth k+1≤40*w by omega) yy
  rw [show 40*w*(2^51*(A*B))=40*2^51*(w*(A*B)) by ac_rfl] at z
  have l2:=Nat.le_mul_of_pos_left (A*B) w0
  have dd : 2^57*(level k)^6*v*k^2=2^57*(w*(A*B)) := by
    unfold A B w
    rw [show (6:Nat)=3+2+1 from rfl,Nat.pow_add,Nat.pow_add,Nat.pow_one];ac_rfl
  rw [dd]
  constructor
  · unfold cost limit;omega
  · change _≤2^13*w^2*v
    rw [Nat.mul_assoc];change _≤2^13*B
    unfold shell Packed.shell;omega

/-- Version with only the requested moment order and a ceiling for the
square root of its binary length as inputs. -/
theorem polynomial (k v : Nat) (p : 0<k) (q : level k≤v^2) :
    ∃ (G H : Net) (D : Nat),
      Synthesis.Admissible (2^57*(level k)^6*v*k^2) G H ∧ D≤2^13*(level k)^2*v ∧ ¬G.Iso H ∧
      (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
      G.atDistance D k≠H.atDistance D k ∧
      (∀ d, d≠D → ∀ z : Int, G.cell d z=H.cell d z) := by
  obtain ⟨G,H,⟨a1,a2,a3,a4,a5,a6,a7,a8⟩,u,l,e,c⟩:=flexible k v p q
  obtain ⟨x,y⟩:=estimates k v p q
  exact ⟨G,H,shell k v,⟨a1,a2,a3,a4,a5,Nat.le_trans a6 x,a7,a8⟩,y,u,l,e,c⟩

#print axioms polynomial
end
end Geodesics.Trim
