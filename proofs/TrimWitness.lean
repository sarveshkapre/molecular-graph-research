import TrimParams
namespace Geodesics.Trim
open Packed Tarry
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem ambient {n b k : Nat} {x : Vec} (h : Fits n x) (p : n≤b) (v : Exact (pm n x 0) k) :
    Exact (pm b x 0) k :=
    (match_exact ..).mpr (same_size _ _ _ _ _ h p ((match_exact ..).mp v))

/-- The input needs only little integers, all powers are taken after
translation. The size bound is independent of the translation. -/
theorem witness (k v : Nat) (p : 0<k) (q : level k≤v^2) :
    ∃ n r x, n≤span k ∧ 0<n ∧ 0<r ∧ r≤rate k v ∧ Fits n x ∧
     (∀ s, Exact (pm n x s) (r*k)) ∧ mass n x*mass n x≤2*(n:Int)^3 := by
  obtain ⟨x,m,z,ub,small,f,u⟩:=seed _ _ (over_pos p) (reach k v p q)
  have k0 : k≤m:=Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) z
  have m0 : 0<m:=Nat.lt_of_lt_of_le p k0
  let r:=m/k
  let t:=m%k
  let K:=pool k/m+1
  let L:=stretch*K
  let n:=m*K+m*L
  have a : 0<r := Nat.div_pos k0 p
  have b : r≤rate k v := by
    have j : rate k v*k=4*(6*v*over k) := by
      unfold rate over;rw [show (24:Nat)=4*6 from rfl];ac_rfl
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self m k) (by rw [j];exact ub)) p
  have l : 0<K := Nat.succ_pos _
  have large : pool k+1≤m*K ∧ m*K≤2*pool k := by
    have h:=Nat.mod_lt (pool k) m0
    have g:=Nat.mod_add_div (pool k) m
    have i : m≤pool k:= Nat.le_of_lt_succ small
    unfold K;rw [Nat.mul_add,Nat.mul_one];omega
  have width : n≤span k := by
    unfold n L span
    rw [show m*K+m*(stretch*K)=m*K*(1+stretch) by
      rw [Nat.mul_add (m*K) 1 stretch,Nat.mul_one];ac_rfl]
    exact Nat.mul_le_mul_right _ large.2
  have cap : K≤2^(10*level k) := by
    have g:=(dimensions k p).2.2
    apply Nat.le_trans (show K≤pool k+1 from Nat.succ_le_succ (Nat.div_le_self _ _))
    exact Nat.le_trans g (Nat.pow_le_pow_right (by decide) (by omega))
  have h : r*k+t=m := by unfold r t;rw [Nat.mul_comm,Nat.add_comm];exact Nat.mod_add_div _ _
  have budget := finance m _ t K k h (Nat.mod_lt _ p) z
     (Nat.le_mul_of_pos_left _ a) cap
  have damp : 0<L := Nat.mul_pos (by decide : 0<stretch) l
  obtain ⟨y,c,e,d⟩:=lower _ _ _ _ _ x h budget damp (Nat.mul_pos m0 l)
      ⟨f.1.wide large.1,f.2⟩ (ambient f.1 large.1 u)
  refine ⟨n,r,y,width,?_,a,b,c,e,d⟩
  have :=large.1;unfold n;omega

#print axioms witness
end Geodesics.Trim
