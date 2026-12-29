import TrimSeed
namespace Geodesics.Trim
open Packed Tarry
set_option autoImplicit false
set_option maxHeartbeats 1700000

def over (k : Nat) := level k*k
def pool (k : Nat) := horizon (over k)
def stretch : Nat := 2^28
def span (k : Nat) := (2*pool k)*(1+stretch)
def rate (k v : Nat) := 24*v*level k

theorem over_pos {k : Nat} (p : 0<k) : 0<over k := Nat.mul_pos (Nat.succ_pos _) p
theorem dimensions (k : Nat) (p : 0<k) :
    0<pool k ∧ pool k≤16*(level k)^3*k^2 ∧ pool k<2^(9*level k) := by
  let w:=level k
  have w0 : 0<w := Nat.succ_pos _
  have e : w<2^w := Nat.lt_two_pow_self
  have v : k<2^w := Nat.lt_log2_self
  have t:=over_pos p
  have a : level (over k)≤2*w := by
    apply log_le t
    rw [Nat.mul_comm 2 w,Nat.pow_mul,Nat.pow_two]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e p)
      (Nat.mul_le_mul_left _ (Nat.le_of_lt v))
  have b : pool k ≤16*w^3*k^2 := by
    unfold pool horizon
    have s:=Nat.mul_le_mul_right (over k*over k) (Nat.mul_le_mul_left 8 a)
    apply Nat.le_trans s
    unfold over
    change 8*(2*w)*(w*k*(w*k))≤_
    exact Nat.le_of_eq (by rw [Nat.pow_succ w 2,Nat.pow_two,Nat.pow_two,show (16:Nat)=8*2 from rfl];ac_rfl)
  have pos : 0<pool k:=Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.mul_pos t t)
  refine ⟨pos,b,?_⟩
  apply Nat.lt_of_le_of_lt b
  have r:=Nat.pow_lt_pow_left e (by decide : (3:Nat)≠0)
  have j:=Nat.pow_le_pow_left (Nat.le_of_lt v) 2
  have f:=Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left r (by decide : 0<16)) (Nat.pow_pos p))
    (Nat.mul_le_mul_left _ j)
  rw [show (16:Nat)=2^4 from rfl,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add] at f
  exact Nat.lt_of_lt_of_le f (Nat.pow_le_pow_right (by decide) (by change 4+w*3+w*2≤9*w;omega))

theorem reach (k v : Nat) (p : 0<k) (q : level k≤v^2) :
    2*horizon (over k)≤(6*v*over k)^2 := by
  have a:=Nat.mul_le_mul_left 2 (dimensions k p).2.1
  have l:=Nat.mul_le_mul_left 36 (Nat.mul_le_mul_right ((over k)^2) q)
  have e : (6*v*over k)^2=36*(v^2*(over k)^2) := by
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  have d : 36*(level k*(over k)^2)=36*(level k)^3*k^2 := by
    rw [over,Nat.mul_pow,Nat.pow_succ (level k) 2];ac_rfl
  rw [d] at l;rw [e]
  unfold pool at a
  rw [Nat.mul_assoc 16] at a
  rw [Nat.mul_assoc 36] at l
  omega

theorem finance (m a t K k : Nat) (q : a+t=m) (s : t<k)
    (z : over k≤m) (lo : k≤a) (cap : K≤2^(10*level k)) : Budget K (stretch*K) m t := by
  have le : m≤2*a := by omega
  have deck : K^t≤2^(10*m) := by
    have u:=Nat.pow_le_pow_left cap t
    rw [←Nat.pow_mul] at u
    refine Nat.le_trans u (Nat.pow_le_pow_right (by decide) ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 10 (Nat.le_trans (Nat.mul_le_mul_left (level k) (by omega : t≤k)) z)
  have fact : 4^m*2^(m+m)*K^t≤stretch^a := by
    have w:=Nat.mul_le_mul_left (4^m*2^(m+m)) deck
    rw [show (4:Nat)=2^2 from rfl,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add] at w
    rw [show (4:Nat)=2^2 from rfl,←Nat.pow_mul,←Nat.pow_add]
    apply Nat.le_trans w
    rw [stretch,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : 4^m*(stretch*K)^t*(2^(m+m)*K^m) ≤ (stretch*K)^m := by
    rw [Nat.mul_pow,Nat.mul_pow,show 4^m*(stretch^t*K^t)*(2^(m+m)*K^m)=
        stretch^t*(4^m*2^(m+m)*K^t)*K^m by ac_rfl]
    apply Nat.mul_le_mul_right
    apply Nat.le_trans (Nat.mul_le_mul_left _ fact)
    rw [←Nat.pow_add,show t+a=m by omega];exact Nat.le_refl _
  have y:=Int.ofNat_le.mpr h
  simp only [Int.natCast_mul,Int.natCast_pow] at y
  exact y

#print axioms finance
end Geodesics.Trim
