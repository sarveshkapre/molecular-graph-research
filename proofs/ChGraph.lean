import ChOrders
namespace Geodesics.Peak
open Pyrene Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Net Slim
open Packed (level)
noncomputable section

def volume (k v : Nat) := 1+limit k*(tileSize (width k v) 1+1)
def radius (k v : Nat) := depth (width k v) 1

/-- Once the magnitude is free we can place the first disagreement
at exactly k with polynomial order and distance. No unrelated shell moves. -/
theorem flexible (k v : Nat) (p : 0<k) (ok : level k≤v^2) :
    ∃ G H : Net, Admissible (volume k v) G H ∧ ¬G.Iso H ∧
       (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
       G.atDistance (radius k v) k ≠ H.atDistance (radius k v) k ∧
       (∀ d, d ≠ radius k v → ∀ z : Int, G.cell d z=H.cell d z) := by
  obtain ⟨l,r,n,s,a,c,lo,hi⟩:=Peak.exact_order k v p ok
  have bound : 1+l.length*(tileSize (width k v) 1+1)≤volume k v :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ n) _
  obtain ⟨G,H,ad,_,t⟩:=((Slim.zip _ _ _ a c s).weaken bound).extract
  have h : G.atDistance (radius k v) k≠H.atDistance (radius k v) k := by
    have u:=t (radius k v) k
    rw [if_pos (show radius k v=depth (width k v) 1 from rfl)] at u
    omega
  refine ⟨G,H,ad,fun iso => h (invariant_at_distance iso ad.2.2.2.2.1 _ _),?_,h,?_⟩
  · intro d e m
    have u:=t d e
    rw [lo e m,ite_self] at u;omega
  · intro d z key
    have u:=recover_cells (G:=G) (H:=H) (b:=difference l r) (D:=radius k v)
      (fun i e => by rw [difference_moment];exact t i e) d key
    rw [if_neg z] at u;omega

theorem resources (k v : Nat) (p : 0<k) (ok : level k≤v^2) :
    volume k v≤98113*(level k)^2*v*k^5 ∧ radius k v≤662*level k*v*k := by
  let w:=level k
  have wp : 0<w:=Nat.succ_pos _
  have pv : 0<v := by
    by_cases q : v=0
    · rw [q] at ok; change level k≤0 at ok;exact False.elim (Nat.not_lt.mpr ok wp)
    · omega
  have a : k<2^w:=Nat.lt_log2_self
  obtain ⟨pos,n,_⟩:=address k p
  change limit k≤16*w*k^4 at n
  have bound : level (limit k)≤9*w := by
    apply log_le pos
    have x : w<2^w:=Nat.lt_two_pow_self
    have t:=Nat.pow_le_pow_left (Nat.le_of_lt a) 4
    have j := Nat.lt_of_le_of_lt n (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left x (show 0<16 by decide)) (Nat.pow_pos p))
    have y := Nat.lt_of_lt_of_le j (Nat.mul_le_mul_left _ t)
    rw [show (16:Nat)=2^4 by rfl,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add] at y
    exact Nat.lt_of_lt_of_le y (Nat.pow_le_pow_right (by decide) (by omega))
  have b:=Nat.mul_le_mul_right (stride k v) bound
  have eq : 9*w*stride k v=216*(w*v*k) := by
    rw [stride,show (216:Nat)=9*24 from rfl];ac_rfl
  rw [eq] at b
  have x : 0<w*v*k := Nat.mul_pos (Nat.mul_pos wp pv) p
  have y : width k v≤218*(w*v*k) := by unfold width;omega
  have h : Slim.tileSize (width k v) 1+1≤6132*(w*v*k) := by
    unfold Slim.tileSize Slim.capacity;omega
  have t:=Nat.mul_le_mul n h
  have e : 16*w*k^4*(6132*(w*v*k))=98112*(w^2*v*k^5) := by
    rw [Nat.pow_succ k 4,Nat.pow_two,show 98112=16*6132 from rfl]
    ac_rfl
  rw [e] at t
  have u : 0<w^2*v*k^5 :=Nat.mul_pos (Nat.mul_pos (Nat.pow_pos wp) pv) (Nat.pow_pos p)
  change 1+limit k*(Slim.tileSize (width k v) 1+1)≤98113*w^2*v*k^5 ∧
    3*width k v+6+2*1≤662*w*v*k
  rw [Nat.mul_assoc 98113,Nat.mul_assoc 98113,Nat.mul_assoc 662,Nat.mul_assoc 662];omega

/-- A smaller simultaneous order and distance bound. Choose v the ceiling
    of the square root of the bit length of k. No constraint on the
    magnitude of the first nonzero moment difference. -/
theorem polynomial (k v : Nat) (p : 0<k) (ok : level k≤v^2) :
    ∃ (G H : Net) (D : Nat),
      Admissible (98113*(level k)^2*v*k^5) G H ∧
      D≤662*level k*v*k ∧ ¬G.Iso H ∧
      (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
      G.atDistance D k≠H.atDistance D k ∧
      (∀ d, d≠D → ∀ z : Int, G.cell d z=H.cell d z) := by
  obtain ⟨G,H,⟨b,c,f,j,x,y,g,r⟩,i,u,m,z⟩:=Peak.flexible k v p ok
  obtain ⟨s,t⟩:=Peak.resources k v p ok
  exact ⟨G,H,radius k v,⟨b,c,f,j,x,Nat.le_trans y s,g,r⟩,t,i,u,m,z⟩
end
end Geodesics.Peak
