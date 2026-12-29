import Remap
namespace Geodesics.Tarry
open Pyrene Synthesis Packed
set_option autoImplicit false

def limit (k : Nat) := horizon (k*k)
def maxDegree (k : Nat) := 16 * level (k*k) * (k*k*k)
def bits (k : Nat) := level (limit k) * maxDegree k + 2

theorem split_degree (k j : Nat) (h : 0<k) (p : k*k≤j) (q : j<2*limit k) :
    ∃ a s : Nat, 0<s ∧ s≤a ∧ a≤maxDegree k ∧ a*(k-1)+s=j := by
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
  have cap : a≤maxDegree k := by
    have eq : maxDegree k*k=2*limit k := by
      unfold maxDegree limit horizon
      rw [show (16:Nat)=2*8 from rfl];ac_rfl
    exact (Nat.div_lt_iff_lt_mul h).mpr (show j-1<maxDegree k*k by omega)
  refine ⟨a,j-a*(k-1),by omega,?_,cap,by omega⟩
  rw [Nat.mul_sub,Nat.mul_one];omega

theorem small_image (k a s : Nat) (d : s≤a) (b : a≤maxDegree k)
    (f : Nat → Nat) (z : f=(fun x => x^a) ∨ f=phi a s)
    (l : List Nat) (u : allowed (limit k) l) :
    ∀ v∈l.map f, 0<v ∧ v<2^(bits k) := by
  intro v h
  obtain ⟨n,mem,rfl⟩:=List.mem_map.mp h
  obtain ⟨p,w⟩:=u n mem
  have r : limit k<2^level (limit k):=Nat.lt_log2_self
  have t : n^a≤2^(level (limit k)*maxDegree k) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) a)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) b)
  have y:=Nat.pow_le_pow_right p d
  have l : 0<n^a:=Nat.pow_pos p
  rw [bits,Nat.pow_add 2 _ 2]
  rcases z with rfl|rfl
  · dsimp only;omega
  · unfold phi;omega

theorem ones (l : List Nat) : moment (points l) 0=l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change moment (((a:Int),1)::points t) 0=_
    rw [moment_cons,ih,List.length_cons];simp;omega

/-- An elementary Tarry construction. The sizes are deliberately generous
    and give simultaneous bounds on list length and coordinate bit length. -/
theorem exact_order (k : Nat) (p : 0<k) :
    ∃ l r : List Nat, l.length≤limit k ∧ l.length=r.length ∧
      (∀ v∈l, 0<v ∧ v<2^bits k) ∧ (∀ v∈r, 0<v ∧ v<2^bits k) ∧
      (∀ i, i<k → transfer l r i=0) ∧ transfer l r k≠0 := by
  obtain ⟨l,r,u,_,g,t,j,low,high,d,v⟩:=overshoot (k*k) (Nat.mul_pos p p)
  obtain ⟨a,s,h,w,y,e⟩:=split_degree k j p low high
  obtain ⟨f,z,m,q⟩:=lower_exact l r a s j v k p e h w d
  have count:=m 0 p
  rw [transfer,ones,ones] at count
  exact ⟨l.map f,r.map f,by rw [List.length_map];exact u,by omega,
    small_image k a s w y f z l g,small_image k a s w y f z r t,m,q⟩
end Geodesics.Tarry
