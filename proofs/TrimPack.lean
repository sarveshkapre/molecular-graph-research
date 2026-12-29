import Slim
/-! A specialization of v0.1.0 Lane, Program, Compact and Aggregate.
Use the linear Abacus counter in the shared-amplification construction,
with odd bit width to align its radius with the original signal type. -/
namespace Geodesics.LinearPack
open Net Sum Bundle Packed Synthesis
set_option autoImplicit false
noncomputable section

theorem full_counter (k q r : Nat) (p : 0<q) (b : q<2^k) (t : 0<r) (g : r<2^k) :
    ∃ H : Shoulders, H.height=3*k+2 ∧ H.hi=q ∧ H.lo=r ∧ H.size≤1+2*Slim.capacity k ∧
      H.toSectionPair.span = 2*(3*k+2) := by
  obtain ⟨A,i,j,l⟩:=Abacus.represent k q p b
  obtain ⟨B,s,u,v⟩:=Abacus.represent k r t g
  have eq:=i.trans s.symm
  obtain ⟨a,h,o,w⟩:=Shoulders.specifications A B eq
  refine ⟨Shoulders.glue A B eq,by omega,by omega,by omega,by unfold Slim.capacity;omega,?_⟩
  change A.g.D A.b A.a+1+dot.D 0 0+1+B.span=_
  rw [A.g.ok.symD,selfD]
  change A.span+1+0+1+B.span=_
  omega

def bits (k : Nat) := 2*k+1
def frame (k : Nat) := 3*k+1
def per (k L : Nat) := 4*Slim.capacity (bits k)+2*L+6

theorem linear (k L q r c : Nat) (l : 0<L)
    (p : 0<q) (u : q<2^(bits k)) (t : 0<r) (v : r<2^(bits k)) (b : c≤2^L) :
    Signal (frame k) L 0 (per k L+3*c) (move q r c) := by
  obtain ⟨H,s,y,z,n,span⟩:=full_counter (bits k) q r p u t v
  obtain ⟨A,B,i,j,_,w,x⟩:=Leaves.realize L c l b
  have same : (post H A i).span=(post H B j).rev.span := (SectionPair.rev_span _).symm
  refine ⟨fuse _ _ same,?_,?_,?_⟩
  · rw [middle]
    change H.toSectionPair.span+2=2*radius (frame k) 0
    unfold radius frame;unfold bits at s span;omega
  · rw [count]
    change (bridge H.g A.g H.m A.v).vertices.length +
      (bridge H.g B.g H.m B.v).vertices.length+2+2≤_
    rw [vertex_count,vertex_count]
    unfold Shoulders.size at n;unfold per;omega
  · intro e X
    have alg (r a b y : Int) : X*(r+y*a+ -(r+y*b))=X*y*(a-b) := by grind
    rw [add_response,SectionPair.rev_resp,post_response,post_response,alg,x,y,z,move]
    have d : radius (frame k) 0+1+L = (H.height+1+1)+L := by unfold radius frame;unfold bits at s span;omega
    rw [d,Int.pow_add X (H.height+1+1) L,Int.pow_succ X (H.height+1)];ac_rfl

theorem strip (k L i : Nat) (s : List Item) (w : Weight)
    (pk : 1<2^(bits k)) (p : 0<L) (v : valid (bits k) s) (size : s.length≤2^i)
    (b : ∀ a∈s, w a≤2^L) :
    Signal (frame k) L i (2^i*per k L+3*mass s w) (Packed.value s w) := by
  induction i generalizing s with
  | zero =>
    cases s with
    | nil =>
      have h:=linear k L 1 1 0 p (by decide) pk (by decide) pk (Nat.zero_le _)
      have z : move 1 1 0 = Packed.value [] w := by funext e; simp [Packed.value,move]
      rw [z] at h
      simpa [mass] using h
    | cons a s =>
      have h:=v a (by simp)
      have o:=b a (by simp)
      have nil : s=[] := by simpa using size
      subst s
      have z : move a.1 a.2 (w a) = Packed.value [a] w := by funext e;simp [Packed.value]
      have g:=linear k L a.1 a.2 (w a) p h.1 h.2.1 h.2.2.1 h.2.2.2 o
      rw [z] at g
      simpa [mass] using g
  | succ i ih =>
    rw [Nat.pow_succ] at size
    have f:=ih (s.take (2^i)) (fun q h => v q (List.mem_of_mem_take h))
      (by rw [List.length_take];omega) (fun q h => b q (List.mem_of_mem_take h))
    have g:=ih (s.drop (2^i)) (fun q h => v q (List.mem_of_mem_drop h))
      (by rw [List.length_drop];omega) (fun q h => b q (List.mem_of_mem_drop h))
    have h:=f.add g
    have z : (fun e => Packed.value (s.take (2^i)) w e+Packed.value (s.drop (2^i)) w e)=Packed.value s w := by
      funext e;rw [←value_add,List.take_append_drop]
    have a:=mass_add (s.take (2^i)) (s.drop (2^i)) w
    rw [List.take_append_drop] at a
    rw [z] at h
    rw [a,Nat.pow_succ,Nat.mul_right_comm (2^i) 2]
    exact (show 2^i*per k L +3*mass (s.take (2^i)) w +
        (2^i*per k L+3*mass (s.drop (2^i)) w) =
        2^i*per k L*2+3*(mass (s.take (2^i)) w+mass (s.drop (2^i)) w) by omega) ▸ h

def cost (k L i : Nat) := 2^i*per k L + 3*2^i + 2*radius (frame k) i + 2 + 2*L
def limit (k L i : Nat) := (L+1)*cost k L i + 9*2^L

theorem layers (k L i : Nat) (s : List Item)
    (pk : 1<2^(bits k)) (p : 0<L) (v : valid (bits k) s) (size : s.length≤2^i)
    (j b : Nat) (w : Weight) (full : b*2^j=2^L) (lim : b*mass s w≤2^L*2^L) :
    ∃ m, Packet (shell (frame k) L i) m (fun e => (b:Int)*Packed.value s w e) ∧
       m+3*b≤(j+1)*cost k L i + 9*2^L := by
  induction j generalizing b w with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at full
    subst b
    have ms:=Nat.le_of_mul_le_mul_left lim (Nat.pow_pos (by decide))
    have g:=strip k L i s w pk p v size (fun a ha => Nat.le_trans (each s w a ha) ms)
    refine ⟨_,g.scaleUp (2^L) p (Nat.le_refl _),?_⟩
    rw [Nat.one_mul,cost];omega
  | succ j ih =>
    have h : b*2*2^j=2^L := by
      rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,←Nat.mul_assoc] at full;exact full
    have cap : b≤2^L := by
      rw [←full];exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have t : b*2*mass s (high w)≤2^L*2^L := by
      rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left b (high_bound s w)) lim
    obtain ⟨m,q,r⟩:=ih (b*2) (high w) h t
    have small (a : Item) (_ : a∈s) : low w a≤2^L := by
      have f : 0<2^L := Nat.pow_pos (by decide)
      unfold low;omega
    have g:= (strip k L i s (low w) pk p v size small).scaleUp b p cap
    refine ⟨_,(g.join q).change ?_,?_⟩
    · intro e
      rw [split_value s w e,Int.mul_add,Int.natCast_mul,←Int.mul_assoc (b:Int) 2]
      rfl
    · have ms:=Nat.le_trans (low_bound s w) size
      rw [Nat.succ_mul (j+1) (cost k L i)]
      have n : 2^i*per k L+3*mass s (low w)+2*radius (frame k) i+1+2*L+1≤cost k L i := by
        unfold cost;omega
      omega

/-- Shared amplification for an arbitrary list of labelled transfers.
The dependence on the total mass is O(sqrt mass) plus a logarithmic
number of layers times their addressing cost. -/
theorem compress (k L i : Nat) (s : List Item) (w : Weight)
    (pk : 1<2^(bits k)) (p : 0<L) (v : valid (bits k) s) (size : s.length≤2^i)
    (lim : mass s w≤2^L*2^L) :
    Packet (shell (frame k) L i) (limit k L i) (Packed.value s w) := by
  obtain ⟨m,h,n⟩:=layers k L i s pk p v size L 1 w (Nat.one_mul _) (by simpa using lim)
  apply (h.weaken (n:=limit k L i) (by unfold limit;omega)).change
  intro e;simp

theorem pack (k L i : Nat) (s l r : List Nat)
    (p : 1<2^(bits k)) (h : 0<L) (b : s.length≤2^i) (g : l.length+r.length≤2^L*2^L)
    (u : ∀ q∈s, 0<q ∧ q<2^(bits k)) (nd : s.Nodup) (a : l⊆s) (c : r⊆s)
    (eq : l.length=r.length) :
    Packet (shell (frame k) L i) (limit k L i) (transfer l r) := by
  have v (q : Nat) (e : q∈s) := (u q e).1
  have total:=weight_bound s l r v
  rw [tally_ones s l nd a,tally_ones s r nd c] at total
  have allow : valid (bits k) (s.map (orient l r)) := by
    intro z mem
    obtain ⟨q,x,rfl⟩:=List.mem_map.mp mem
    obtain ⟨lo,hi⟩:=u q x
    unfold orient
    split <;> simp [lo,hi,p]
  have d:=compress k L i (s.map (orient l r)) (magnitude l r) p h allow
    (by rwa [List.length_map]) (by omega)
  apply d.change
  intro e
  rw [agree s l r e v,tally_exact s l _ nd a,tally_exact s r _ nd c,old,old,
    transfer,normalized,normalized,eq];omega

#print axioms pack
end
end Geodesics.LinearPack
