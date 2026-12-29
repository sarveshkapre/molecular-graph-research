import Cover
import PowerLaw
namespace Geodesics.Cyclic
open Net Pyrene FiniteDiff
set_option autoImplicit false

theorem trade (G H : Net) (k d m u : Nat) (a : Int) (big : 64≤m)
    (ok : u*(2*m)*(2*m)≤k) (order : G.vertices.length=H.vertices.length)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*a) (pos : a≠0) :
    (2*m+1)^u+G.vertices.length ≤ G.vertices.length*G.vertices.length ∨
    2^(m*m)≤a.natAbs := by
  by_cases e : (2*m+1)^u+G.vertices.length ≤ G.vertices.length*G.vertices.length
  · exact .inl e
  apply Or.inr
  apply crowd m _ big (by omega)
  intro p pr hp upper
  apply Classical.byContradiction;intro miss
  have y : ¬(p:Int)^(0+1)∣a := by
    rw [Int.pow_one,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact miss
  have b:=rigidity G H p pr k d 0 a order lo hi y
  rw [Nat.pow_zero,Nat.mul_one] at b
  have l : u≤k/(p-1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_assoc] at ok
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) ok
  have z:=Nat.le_trans (Nat.pow_le_pow_left (show 2*m+1≤p by omega) u)
    (Nat.pow_le_pow_right (by omega) l)
  omega

theorem cutoff (k d r : Nat) (pd : 0<d) (ok : 24*d*(r*r)≤k) :
    ∃ m, r≤m ∧ 24*d*(m*m)≤k ∧ k<24*d*((m+1)*(m+1)) := by
  suffices go : ∀ fuel i, k<i+fuel → 24*d*(i*i)≤k →
      ∃ m, i≤m ∧ 24*d*(m*m)≤k ∧ k<24*d*((m+1)*(m+1)) from
    go (k+1) r (by omega) ok
  intro fuel
  induction fuel with
  | zero =>
    intro i h v
    have a : i≤i*i:=Nat.le_mul_of_pos_right _ (by omega)
    have b := Nat.le_mul_of_pos_left (i*i) (show 0<24*d by omega)
    omega
  | succ n ih =>
    intro i h v
    by_cases z : k<24*d*((i+1)*(i+1))
    · exact ⟨i,Nat.le_refl _,v,z⟩
    · obtain ⟨m,l,t⟩:=ih (i+1) (by omega) (by omega)
      exact ⟨m,by omega,t⟩

theorem powers (d m k : Nat) (u : 64+4*d≤m)
    (lim : k<24*d*((m+1)*(m+1))) : k≤28*d*(m*m) ∧ k^d*k^d < (2*m+1)^(6*d) := by
  have h : 24*((m+1)*(m+1))≤28*(m*m) := by
    have a:=Nat.mul_le_mul_right m (show 64≤m by omega)
    rw [Nat.add_mul m 1,Nat.mul_add m m 1,Nat.mul_one,Nat.one_mul];omega
  have z:=Nat.mul_le_mul_left d h
  rw [←Nat.mul_assoc d 24,←Nat.mul_assoc d 28,Nat.mul_comm d 24,Nat.mul_comm d 28] at z
  have b : k<7*(4*d)*(m*m) := by rw [show 7*(4*d)=28*d by omega];omega
  refine ⟨Nat.le_trans (Nat.le_of_lt lim) z,?_⟩
  have hm:=Nat.mul_le_mul_right (m*m) (Nat.mul_le_mul_left 7 (show 4*d≤m by omega))
  have e : 8*m*(m*m)=(2*m)^3 := by
    rw [Nat.mul_pow,Nat.pow_succ m 2,Nat.pow_two m]
    change _ = 8*(m*m*m)
    ac_rfl
  have w:=Nat.mul_le_mul_right (m*m) (Nat.mul_le_mul_right m (show 7≤8 by decide))
  rw [e] at w
  have t:=Nat.pow_le_pow_left (show 2*m≤2*m+1 by omega) 3
  have hd : 0<d := by
    by_cases y : d=0
    · simp [y] at lim
    · omega
  have hp:=Nat.pow_lt_pow_left (show k<(2*m+1)^3 by omega) (show d+d≠0 by omega)
  rw [←Nat.pow_add,show 6*d=3*(d+d) by omega,Nat.pow_mul]
  exact hp

/-- A first discrepancy in polynomial-size graphs must be exponentially
large even after dividing by the universal factorial. -/
theorem exponential (G H : Net) (k d b : Nat) (a : Int) (bp : 0<b)
    (large : 24*b*((64+4*b)*(64+4*b))≤k) (small : G.vertices.length≤k^b)
    (order : G.vertices.length=H.vertices.length)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*a) (ne : a≠0) :
    2^k ≤ a.natAbs^(28*b) := by
  obtain ⟨m,g,z,w⟩:=cutoff k b (64+4*b) bp large
  obtain ⟨limit,scale⟩:=powers b m k g w
  have y : 6*b*(2*m)*(2*m)≤k := by
    rw [show 6*b*(2*m)*(2*m)=24*b*(m*m) by rw [show (24:Nat)=6*2*2 from rfl];ac_rfl]
    exact z
  rcases trade G H k d m (6*b) a (by omega) y order lo hi ne with l|r
  · have:=Nat.mul_le_mul small small;omega
  · have := Nat.pow_le_pow_left r (28*b)
    rw [←Nat.pow_mul,Nat.mul_comm (m*m)] at this
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) limit) this
end Geodesics.Cyclic
