import ShellPeak
/-! Three or more spare edges always suffice. Normalizing the first move keeps the competing count strictly below the requested one. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

theorem preload (n : Nat) (l : 2≤n) : ∃ c e, c≤e ∧ Board n 1 1 c e := by
  let j:=(n-2)/2
  rcases (show n=2*j+2 ∨ n=2*j+2+1 by unfold j;omega) with m|m
  · rw [m];exact ⟨_,_,by omega,launch j⟩
  · rw [m];exact ⟨_,_,Nat.le_refl _,(launch j).turn⟩

namespace State
variable {h a b : Nat}
theorem raised (v : State h a b) (n : Nat) (m : 2≤n) :
    ∃ c e, c≤e ∧ Board (n+h) a b c e := by
  induction v with
  | base => exact preload n m
  | straight p ih =>
    obtain ⟨_,_,u,l⟩:=ih
    rw [←Nat.add_assoc];exact ⟨_,_,by omega,l.straight p.ord.2 u⟩
  | away p ih =>
    obtain ⟨_,_,u,l⟩:=ih
    rw [←Nat.add_assoc];exact ⟨_,_,by omega,l.away p.ord.2 u⟩
  | turn _ ih =>
    obtain ⟨_,_,_,l⟩:=ih
    rw [←Nat.add_assoc];exact ⟨_,_,Nat.le_refl _,l.turn⟩

theorem bounded (v : State h a b) :
    ∃ c e, c≤e ∧ c<2*a ∧ e≤2*b ∧ (a=b ∨ e<2*b) ∧ Board (2+h) a b c e := by
  induction v with
  | base => exact ⟨1,2,by decide,by decide,by decide,Or.inl rfl,launch 0⟩
  | straight p ih =>
    obtain ⟨c,e,u,l,s,_,w⟩:=ih
    rw [←Nat.add_assoc]
    exact ⟨c,c+e,by omega,l,by omega,Or.inr (by omega),w.straight p.ord.2 u⟩
  | @away h a b p ih =>
    obtain ⟨c,e,u,l,s,t,w⟩:=ih
    rw [←Nat.add_assoc]
    rcases t with rfl|r
    · exact ⟨c,c+e,by omega,l,by omega,Or.inr (by omega),w.straight p.ord.2 u⟩
    · exact ⟨e,c+e,by omega,r,by omega,Or.inr (by omega),w.away p.ord.2 u⟩
  | turn _ ih =>
    obtain ⟨c,e,_,l,_,_,w⟩:=ih
    rw [←Nat.add_assoc]
    exact ⟨c,c,Nat.le_refl _,l,by omega,Or.inl rfl,w.turn⟩

theorem firstLate (v : State h a b) (d : Nat) (m : h+3≤d) : Leading d a := by
  obtain ⟨c,e,j,w⟩:=v.raised (d-h-1) (by omega)
  have t:=w.bottom v.ord.2 j
  rwa [show d-h-1+h+1=d by omega] at t

theorem apex (v : State h a b) : Leading (h+6) (a+b) := by
  obtain ⟨c,e,j,k,s,_,w⟩:=v.bounded
  have l:=v.ord
  have t:=(w.straight l.2 j).second (by omega) (by omega) (by omega)
  rwa [show 2+h+2+2=h+6 by omega] at t

theorem nextLate (v : State h a b) : Leading (h+4) b := by
  cases v with
  | base => exact State.base.firstLate 4 (by omega)
  | straight p | away p => exact p.apex
  | turn p => exact p.firstLate _ (by omega)
end State

theorem Hit.late {d q : Nat} (v : Hit d q) (n : Nat) (m : d+3≤n) : Leading n q := by
  obtain ⟨h,a,b,w,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=v
  · exact w.firstLate _ m
  · by_cases p : n=h+4
    · rw [p];exact w.nextLate
    · exact w.away.firstLate _ (by omega)
#print axioms Hit.late

end
end Geodesics.Hex.Paths
