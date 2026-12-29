import Rigidity
namespace Geodesics.Tarry
open Net Synthesis Packed FiniteDiff
set_option autoImplicit false

theorem log_le {m n : Nat} (p : 0<m) (h : m<2^n) : level m≤n :=
  (Nat.log2_lt (by omega)).mpr h

theorem address (k : Nat) (p : 0<k) :
    0<limit k ∧ limit k≤16*level k*k^4 ∧
    bits k≤290*(level k)^2*k^3 := by
  let w:=level k
  have wp : 0<w:=Nat.succ_pos _
  have hl : 0<level (k*k):=Nat.succ_pos _
  have v : k<2^w:=Nat.lt_log2_self
  have b : level (k*k)≤2*w := by
    apply log_le (Nat.mul_pos p p)
    rw [Nat.mul_comm 2 w,Nat.pow_mul,Nat.pow_two]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right v p)
      (Nat.mul_le_mul_left (2^w) (Nat.le_of_lt v))
  have pos : 0<limit k := Nat.mul_pos (Nat.mul_pos (by decide) hl)
    (Nat.mul_pos (Nat.mul_pos p p) (Nat.mul_pos p p))
  have n : limit k≤16*w*k^4 := by
    have e : (k*k)*(k*k)=k^4 := by rw [show (4:Nat)=2*2 by rfl,Nat.pow_mul,Nat.pow_two,Nat.pow_two]
    unfold limit horizon
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  have bound : level (limit k)≤9*w := by
    apply log_le pos
    have x : w<2^w:=Nat.lt_two_pow_self
    have t:=Nat.pow_le_pow_left (Nat.le_of_lt v) 4
    have j := Nat.lt_of_le_of_lt n (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left x (show 0<16 by decide)) (Nat.pow_pos p))
    have y := Nat.lt_of_lt_of_le j (Nat.mul_le_mul_left _ t)
    rw [show (16:Nat)=2^4 by rfl,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add] at y
    exact Nat.lt_of_lt_of_le y (Nat.pow_le_pow_right (by decide) (by omega))
  have exponent : maxDegree k ≤ 32*w*k^3 := by
    unfold maxDegree
    rw [Nat.pow_succ k 2,Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have z := Nat.mul_le_mul bound exponent
  have eq : 9*w*(32*w*k^3)=288*w^2*k^3 := by
    rw [Nat.pow_two,show (288:Nat)=9*32 from rfl];ac_rfl
  rw [eq] at z
  have t : 0<w^2*k^3 :=Nat.mul_pos (Nat.pow_pos wp) (Nat.pow_pos p)
  refine ⟨pos,n,?_⟩
  change level (limit k)*maxDegree k+2 ≤290*w^2*k^3
  rw [Nat.mul_assoc 288] at z
  rw [Nat.mul_assoc 290];omega

theorem poly_bound (k : Nat) (p : 0<k) :
    size k≤65000000*(level k)^5*k^10 ∧ distance k≤589*(level k)^2*k^3 := by
  obtain ⟨_,n,y⟩:=address k p
  let b:=bits k
  let w:=level k
  have wp : 0<w:=Nat.succ_pos _
  have bp : 1≤b:= by unfold b bits;omega
  have cost : tileSize b 1+1≤48*b^2 := by
    have z : b≤b^2 := Nat.le_self_pow (by decide) _
    unfold tileSize Binary.capacity
    rw [Nat.mul_assoc 2 b b,←Nat.pow_two];omega
  have t:=Nat.mul_le_mul n (Nat.le_trans cost (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left y 2)))
  have eq : 16*w*k^4*(48*(290*w^2*k^3)^2)=64588800*w^5*k^10 := by
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,
       show w^5=w*w^(2*2) by rw [show (5:Nat)=1+2*2 from rfl,Nat.pow_add,Nat.pow_one],
       show k^10=k^4*k^(3*2) from Nat.pow_add k 4 (3*2),
       show (64588800:Nat)=16*(48*290^2) from rfl]
    ac_rfl
  rw [eq,Nat.mul_assoc 64588800] at t
  have v : 0<w^5*k^10 :=Nat.mul_pos (Nat.pow_pos wp) (Nat.pow_pos p)
  have u : 0<w^2*k^3 :=Nat.mul_pos (Nat.pow_pos wp) (Nat.pow_pos p)
  change b ≤ 290*w^2*k^3 at y
  rw [Nat.mul_assoc 290] at y
  change 1+limit k*(tileSize b 1+1)≤65000000*w^5*k^10 ∧ 2*b+7+2*1≤589*w^2*k^3
  rw [Nat.mul_assoc 65000000,Nat.mul_assoc 589];omega

/-- Two regimes on the same first-difference problem. Bounding the
normalized first discrepancy by a constant forces exponential growth.
With unrestricted discrepancy a polynomial-size example always exists. -/
theorem dichotomy (k : Nat) (p : 0<k) :
    (∀ (G H : Net) (d M : Nat) (a : Int), G.vertices.length=H.vertices.length →
      (∀ e, e<k → G.atDistance d e=H.atDistance d e) →
      G.atDistance d k-H.atDistance d k=fac k*a → a≠0 → a.natAbs≤M →
      2^(k/M)+G.vertices.length≤G.vertices.length*G.vertices.length) ∧
    (∃ (G H : Net) (D : Nat),
      Admissible (65000000*(level k)^5*k^10) G H ∧ D≤589*(level k)^2*k^3 ∧ ¬G.Iso H ∧
      (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
      (G.atDistance D k≠H.atDistance D k) ∧
      (∀ d, d≠D → ∀ z : Int, G.cell d z=H.cell d z)) := by
  refine ⟨fun G H d M a => Dyadic.fixed_gap G H k d M a,?_⟩
  obtain ⟨G,H,⟨b,c,f,j,x,y,g,r⟩,v,u,m,z⟩:=flexible k p
  obtain ⟨s,t⟩:=poly_bound k p
  exact ⟨G,H,distance k,⟨b,c,f,j,x,Nat.le_trans y s,g,r⟩,t,v,u,m,z⟩
end Geodesics.Tarry
