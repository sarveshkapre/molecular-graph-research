import Efficient
namespace Geodesics.Packed
open Net Synthesis FiniteDiff
set_option autoImplicit false
noncomputable section

theorem polynomial (L : Nat) (h : 40≤L) : 4096*L^4 ≤ 2^L := by
  have step (m : Nat) (g : 40≤m) : (m+1)^4 ≤ 2*m^4 := by
    have t:=Nat.pow_le_pow_left (show 8*(m+1)≤9*m by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow] at t
    omega
  have aux (n : Nat) : 4096*(40+n)^4 ≤ 2^(40+n) := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [←Nat.add_assoc,Nat.pow_succ 2]
      have t:=step (40+n) (by omega)
      omega
  have q:=aux (L-40)
  rwa [Nat.add_sub_of_le h] at q

theorem small_work (a L i : Nat) (l : 40≤L) (h : a≤3*L)
    (j : i≤3*L) (u : 2^i≤4*L) :
    (L+1)*work a L i ≤ 4096*L^4 := by
  have l2 : L≤L^2:=Nat.le_self_pow (by decide) _
  have l3 : L≤L^3:=Nat.le_self_pow (by decide) _
  have cap : Binary.capacity a≤40*L^2 := by
    have z:=Nat.pow_le_pow_left h 2
    rw [Nat.mul_pow] at z
    have g : 2*a*a=2*a^2 := by rw [Nat.pow_two,Nat.mul_assoc]
    unfold Binary.capacity;rw [g];omega
  have unit : unitCost a L≤200*L^2 := by unfold unitCost;omega
  have part : 2^i*unitCost a L≤800*L^3 := by
    have z:=Nat.mul_le_mul u unit
    have y : (4*L)*(200*L^2)=800*L^3 := by
      rw [Nat.pow_succ L 2,show (800:Nat)=4*200 from rfl];ac_rfl
    rw [y] at z;exact z
  have w : work a L i≤2048*L^3 := by
    unfold work radius;omega
  have z:=Nat.mul_le_mul (show L+1≤2*L by omega) w
  have y : (2*L)*(2048*L^3)=4096*L^4 := by
    rw [Nat.pow_succ L 3,show (4096:Nat)=2*2048 from rfl];ac_rfl
  rw [y] at z;exact z

theorem upper (k t : Nat) (hk : 79≤k) (ht : t+k < 2^(k+2)) :
    order k t≤10*2^half k := by
  have u : 2^level k ≤ 4*half k := by
    rw [level,Nat.pow_succ]
    have :=Nat.log2_self_le (n:=k) (by omega)
    unfold half;omega
  have v : level k ≤ 3*half k := by
    have := Nat.log2_le_self k
    unfold level half;omega
  have h : level (t+k)≤3*half k := by
    have :=(Nat.log2_lt (n:=t+k) (by omega)).mpr ht
    unfold level half;omega
  have p : 40≤half k := by unfold half;omega
  have z:=Nat.le_trans (small_work _ _ _ p h v u) (polynomial _ p)
  unfold order bound;omega

/-- A lower bound valid for all simple connected pairs, and a matching
growth rate realized in bipartite graphs of degree at most three. Every
other distance agrees, and k+1 consecutive bins attain the support minimum.
The starting location can be chosen throughout the indicated range. -/
theorem square_root_law (k t : Nat) (hk : 79≤k) (ht : 0<t) (h : t+k<2^(k+2)) :
    (∀ (G H : Net) (d : Nat) (a : Int), G.vertices.length=H.vertices.length →
      (∀ e, e<k → G.atDistance d e=H.atDistance d e) →
      G.atDistance d k-H.atDistance d k=fac k*(1+2*a) →
      2^k+G.vertices.length≤G.vertices.length*G.vertices.length) ∧
    (∃ G H : Net, Admissible (10*2^half k) G H ∧
      ¬G.Iso H ∧
      (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
      G.atDistance (distance k t) k-H.atDistance (distance k t) k=fac k ∧
      (∀ d z : Nat, G.cell d z≠H.cell d z ↔ d=distance k t ∧ t≤z ∧ z≤t+k)) := by
  refine ⟨fun G H d a => Parity.necessary G H k d a,?_⟩
  obtain ⟨G,H,⟨b,c,f,j,x,y,g,r⟩,p,u,m,v⟩:=compressed_sharp k t (by omega) ht
  exact ⟨G,H,⟨b,c,f,j,x,Nat.le_trans y (upper k t hk h),g,r⟩,p,u,m,v⟩

end
end Geodesics.Packed
