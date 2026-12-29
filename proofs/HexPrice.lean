import HexSpectrum
/-! Exact multiplicative cost, including the saving at the last factor. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

/-- Inverse steps of the subtractive Euclidean algorithm with the smaller
entry first. The first index is the number of subtractions. -/
inductive Euclid : Nat → Nat → Nat → Prop where
| start : Euclid 0 1 1
| left {u a b} : Euclid u a b → Euclid (u+1) a (a+b)
| right {u a b} : Euclid u a b → Euclid (u+1) b (a+b)

namespace Euclid
variable {u a b : Nat}
theorem ord (w : Euclid u a b) : 0<a ∧ a≤b ∧ (u=0 ∨ a<b) := by
  induction w <;> omega

theorem first (w : Euclid u a b) (p : a≠1) : ∃ k i, Euclid k i a ∧ k<u := by
  induction w with
  | start => contradiction
  | left _ ih =>
    obtain ⟨k,i,c,d⟩:=ih p
    exact ⟨_,_,c,by omega⟩
  | right v => exact ⟨_,_,v,Nat.lt_succ_self _⟩

theorem append (w : Euclid u a b) {h n : Nat} (x : State h n n) :
    State (h+2*u) (n*a) (n*b) := by
  induction w with
  | start => simpa using x
  | @left t v y _ ih =>
    rw [show h+2*(t+1)=h+2*t+2 by omega,Nat.mul_add];exact ih.straight
  | @right t v y _ ih =>
    rw [show h+2*(t+1)=h+2*t+2 by omega,Nat.mul_add];exact ih.away

theorem all (n : Nat) : Euclid n 1 (n+1) := by
  induction n with
  | zero => exact .start
  | succ n ih => rw [Nat.add_comm (n+1)];exact ih.left
end Euclid

/-- If factors t_i have respective Euclidean costs u_i, then c is the sum
of 2 u_i + 3. The final two steps are not paid for the last factor. -/
inductive Budget : Nat → Nat → Prop where
| empty : Budget 1 0
| mul {n c t u i} : Budget n c → 1<t → Euclid u i t →
    Budget (n*t) (c+2*u+3)

theorem State.split {h a b : Nat} (s : State h a b) :
    ∃ n c u i j, Budget n c ∧ Euclid u i j ∧ a=n*i ∧ b=n*j ∧ c+2*u≤h := by
  induction s with
  | base => exact ⟨1,0,0,1,1,.empty,.start,rfl,rfl,by decide⟩
  | straight _ ih =>
    obtain ⟨n,c,u,i,j,p,q,rfl,rfl,l⟩:=ih
    exact ⟨_,_,_,_,_,p,q.left,rfl,(Nat.mul_add ..).symm,by omega⟩
  | away _ ih =>
    obtain ⟨n,c,u,i,j,p,q,rfl,rfl,l⟩:=ih
    exact ⟨_,_,_,_,_,p,q.right,rfl,(Nat.mul_add ..).symm,by omega⟩
  | turn _ ih =>
    obtain ⟨n,c,u,i,j,p,q,rfl,rfl,l⟩:=ih
    by_cases h : i=1
    · subst i
      exact ⟨_,_,_,_,_,p,.start,rfl,rfl,by omega⟩
    · obtain ⟨k,t,v,w⟩:=q.first h
      have :=q.ord
      exact ⟨_,_,_,_,_,p.mul (by omega : 1<i) v,.start,
        (Nat.mul_one _).symm,(Nat.mul_one _).symm,by omega⟩

theorem Hit.cost {d q : Nat} (z : Hit d q) : ∃ c, Budget q c ∧ c≤d+2 := by
  obtain ⟨h,a,b,s,w⟩:=z
  obtain ⟨n,c,u,i,j,p,t,rfl,rfl,k⟩:=s.split
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases m : i=1
    · subst i;rw [Nat.mul_one];exact ⟨_,p,by omega⟩
    obtain ⟨v,w,r,e⟩:=t.first m
    have :=t.ord
    exact ⟨_,p.mul (by omega : 1<i) r,by omega⟩
  · by_cases m : j=1
    · subst j;rw [Nat.mul_one];exact ⟨_,p,by omega⟩
    have :=t.ord
    exact ⟨_,p.mul (by omega : 1<j) t,by omega⟩

theorem Budget.atHeight {n c : Nat} (p : Budget n c) {h : Nat} (l : c≤h) :
    State h n n := by
  induction p generalizing h with
  | empty =>
    induction h with
    | zero => exact .base
    | succ k ih => exact (ih (by omega)).turn
  | @mul m d t u i r b a ih =>
    have e:=(a.append (ih (h:=h-(2*u+3)) (by omega))).away.turn
    rw [show h-(2*u+3)+2*u+2+1=h by omega] at e
    exact e

theorem Budget.hit {n c : Nat} (p : Budget n c) {d : Nat} (l : c≤d+2) : Hit d n := by
  cases p with
  | empty => exact State.live (Budget.empty.atHeight (h:=d) (by omega)) |>.see
  | @mul m g t u i r b a =>
    have y:=a.append (r.atHeight (h:=d-(2*u+1)) (by omega))
    exact ⟨_,_,_,y,Or.inr ⟨by omega,rfl⟩⟩

theorem factorization (d q : Nat) :
    Occurs d q ↔ ∃ c, Budget q c ∧ c≤d+2 := by
  rw [spectrum]
  exact ⟨Hit.cost,fun ⟨_,p,l⟩ => p.hit l⟩

#print axioms factorization

end
end Geodesics.Hex.Paths
