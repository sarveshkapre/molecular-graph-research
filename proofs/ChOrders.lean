import ChDetect
import Dichotomy
namespace Geodesics.Peak
open Pyrene Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Packed
def stride (k v : Nat) := 24*v*k
def width (k v : Nat) := level (limit k)*stride k v+2

theorem range (k v : Nat) (p : 0<k) (sv : level k≤v^2) :
    2*limit k≤(6*v*k^2)^2 := by
  have t:=Nat.le_trans (address k p).2.1 (Nat.mul_le_mul_right (k^4) (Nat.mul_le_mul_left 16 sv))
  have e : (6*v*k^2)^2=36*(v^2*k^4) := by
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
  rw [e];rw [Nat.mul_assoc 16] at t
  omega

theorem split_degree (k v j : Nat) (h : 0<k) (p : k*k≤j) (q : j≤4*(6*v*k^2)) :
    ∃ a s : Nat, 0<s ∧ s≤a ∧ a≤stride k v ∧ a*(k-1)+s=j := by
  let a:=(j-1)/k+1
  have near : (a-1)*k≤j-1 := by
    rw [show a-1=(j-1)/k from rfl];exact Nat.div_mul_le_self _ _
  have far : j-1<a*k:= (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
  have le : k≤a := by
    have := Nat.mul_pos h h
    exact Nat.le_of_mul_le_mul_right (by omega) h
  have low : a*(k-1)<j := by
    rw [Nat.mul_sub,Nat.mul_one]
    rw [Nat.sub_mul,Nat.one_mul] at near
    have :=Nat.mul_pos h h
    omega
  have cap : a≤stride k v := by
    have eq : stride k v*k=4*(6*v*k^2) := by
      unfold stride
      rw [Nat.pow_two,show (24:Nat)=4*6 from rfl];ac_rfl
    exact (Nat.div_lt_iff_lt_mul h).mpr (show j-1<stride k v*k by omega)
  refine ⟨a,j-a*(k-1),by omega,?_,cap,by omega⟩
  rw [Nat.mul_sub,Nat.mul_one];omega

theorem small_image (k v a s : Nat) (d : s≤a) (b : a≤stride k v)
    (f : Nat → Nat) (z : f=(fun x => x^a) ∨ f=phi a s)
    (l : List Nat) (u : allowed (limit k) l) :
    ∀ val∈l.map f, 0<val ∧ val<2^(width k v) := by
  intro val h
  obtain ⟨n,mem,rfl⟩:=List.mem_map.mp h
  obtain ⟨p,w⟩:=u n mem
  have r : limit k<2^level (limit k):=Nat.lt_log2_self
  have t : n^a≤2^(level (limit k)*stride k v) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) a)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) b)
  have y:=Nat.pow_le_pow_right p d
  have l : 0<n^a:=Nat.pow_pos p
  rw [width,Nat.pow_add 2 _ 2]
  rcases z with rfl|rfl
  · dsimp only;omega
  · unfold phi;omega

theorem exact_order (k v : Nat) (p : 0<k) (ok : level k≤v^2) :
    ∃ l r : List Nat, l.length≤limit k ∧ l.length=r.length ∧
      (∀ val∈l, 0<val ∧ val<2^(width k v)) ∧ (∀ val∈r, 0<val ∧ val<2^(width k v)) ∧
      (∀ i, i<k → transfer l r i=0) ∧ transfer l r k≠0 := by
  obtain ⟨l,r,u,_,g,t,j,low,high,d,mom⟩:=cutoff (k*k) _ (Nat.mul_pos p p) (range k v p ok)
  obtain ⟨a,s,h,w,y,e⟩:=split_degree k v j p low high
  obtain ⟨f,z,m,q⟩:=lower_exact l r a s j mom k p e h w d
  have count:=m 0 p
  rw [transfer,ones,ones] at count
  exact ⟨l.map f,r.map f,by rw [List.length_map];exact u,by omega,
    small_image k v a s w y f z l g,small_image k v a s w y f z r t,m,q⟩
end Geodesics.Peak
