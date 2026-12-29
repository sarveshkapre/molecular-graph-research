import TrimExpand
import TrimPack
/-! A graph pair for every order using small integral rounding and linear routing. -/
namespace Geodesics.Trim
open Synthesis Net
open Packed (level)
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

def depth (k : Nat) := level (span k)
def width (k v : Nat) := depth k*rate k v
def cost (k v : Nat) := LinearPack.limit (width k v) (depth k) (depth k)
def shell (k v : Nat) := Packed.shell (LinearPack.frame (width k v)) (depth k) (depth k)

theorem space (k n : Nat) (x : Vec) (q : n≤span k)
    (h : mass n x*mass n x≤2*(n:Int)^3) (b r : Nat) :
    (side x b r n).length+(side (other x) b r n).length≤2^depth k*2^depth k := by
  let A:=2^depth k
  have enough : span k<A:=Nat.lt_log2_self
  have d : 2≤A := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤depth k from Nat.succ_pos _)
  let z:=(side x b r n).length+(side (other x) b r n).length
  have le : z*z≤2*n^3 := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_pow,show (z:Int)=mass n x from cardinal x b r n]
    exact h
  have u:=Nat.mul_le_mul d (Nat.pow_le_pow_left (by omega : n≤A) 3)
  have top : z*z≤A*A*(A*A) := by
    apply Nat.le_trans le;apply Nat.le_trans u
    rw [Nat.pow_succ A 2,Nat.pow_two];exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_not_gt
  intro no
  exact (Nat.not_lt_of_ge top) (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right no
    (Nat.mul_pos (by omega : 0<A) (by omega : 0<A))) (Nat.mul_le_mul_left z (Nat.le_of_lt no)))

theorem locations (k v n r : Nat) (h : n≤span k) (p : 0<r) (q : r≤rate k v) :
    (places 0 r n).Nodup ∧ (places 0 r n).length≤2^depth k ∧
    ∀ i∈places 0 r n, 0<i ∧ i<2^LinearPack.bits (width k v) := by
  have mono (a b : Nat) (e : a<b) : node 0 r a < node 0 r b :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have inj (a b : Nat) (e : node 0 r a=node 0 r b) : a=b := by
    rcases Nat.lt_trichotomy a b with m|m|m
    · have:=mono _ _ m;omega
    · exact m
    have:=mono _ _ m;omega
  have t : span k<2^depth k:=Nat.lt_log2_self
  refine ⟨Census.nodup_map inj List.nodup_range,by rw [places,List.length_map,List.length_range];omega,?_⟩
  intro i a
  obtain ⟨j,b,rfl⟩:=List.mem_map.mp a
  have u:=List.mem_range.mp b
  refine ⟨Nat.pow_pos (by omega),?_⟩
  have d:=Nat.pow_lt_pow_left (by omega : j+1+0<2^depth k) (by omega : r≠0)
  rw [←Nat.pow_mul] at d
  apply Nat.lt_of_lt_of_le d;apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left (depth k) q
  unfold LinearPack.bits width;omega

theorem flexible (k v : Nat) (p : 0<k) (ok : level k≤v^2) :
    ∃ G H : Net, Admissible (cost k v) G H ∧ ¬G.Iso H ∧
       (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
       G.atDistance (shell k v) k ≠ H.atDistance (shell k v) k ∧
       (∀ d, d ≠ shell k v → ∀ z : Int, G.cell d z=H.cell d z) := by
  obtain ⟨n,r,x,s,_,u,b,_,c,e⟩:=witness k v p ok
  let l:=side x 0 r n
  let t:=side (other x) 0 r n
  have low : Exact (transfer l t) k:=exact_list n k r 0 x u c
  obtain ⟨fd,fl,fs⟩:=locations k v n r s u b
  have a : 1<2^LinearPack.bits (width k v) :=
      Nat.lt_of_lt_of_le (by decide : 1<2^1)
         (Nat.pow_le_pow_right (by decide) (Nat.succ_pos _))
  have pkt:=LinearPack.pack (width k v) (depth k) (depth k) (places 0 r n) l t
    a (Nat.succ_pos _) fl (space k n x s e 0 r) fs fd (shorter_list ..) (shorter_list ..)
    (equal_length _ _ (low.1 0 p))
  obtain ⟨G,H,ad,_,j⟩:=pkt.extract
  have h : G.atDistance (shell k v) k≠H.atDistance (shell k v) k := by
    have f:=j (shell k v) k
    rw [if_pos (show shell k v=Packed.shell (LinearPack.frame (width k v)) (depth k) (depth k) from rfl)] at f
    have :=low.2;omega
  refine ⟨G,H,ad,fun iso => h (invariant_at_distance iso ad.2.2.2.2.1 _ _),?_,h,?_⟩
  · intro d e m
    have w:=j d e
    rw [low.1 e m,ite_self] at w;omega
  · intro d z key
    have y:=recover_cells (G:=G) (H:=H) (b:=difference l t) (D:=shell k v)
      (fun i e => by rw [difference_moment];exact j i e) d key
    rw [if_neg z] at y;omega

#print axioms flexible
end
end Geodesics.Trim
