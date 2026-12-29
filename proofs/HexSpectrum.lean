import HexClosure
/-! Every state occurs on a chain of abstract hexagons. The sharp Fibonacci envelope. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

def Ends (r : Ray) := ∃ E : Edge, Built E.g ∧ E.Free ∧ ∃ x, E.ray x=r
def Occurs (d q : Nat) :=
  ∃ G : Net, Built G ∧ ∃ x y, G.D x y=d ∧ G.W x y=q

theorem Ends.move {r : Ray} (w : Ends r) (p : Port ring) : Ends (project p r) := by
  obtain ⟨E,b,f,x,rfl⟩:=w
  let J:=Join.join E ring
  refine ⟨p.move J.swap,.join J.swap hexagon.free f .ring b,p.moveFree J.swap,J.i x,?_⟩
  exact readFar J.swap p x

theorem State.ends {h a b : Nat} (s : State h a b) : Ends (beam h a b) := by
  induction s with
  | base => exact ⟨ring,.ring,hexagon.free,ring.u,by decide +kernel⟩
  | straight t ih => rw [←projLine _ _ _ t.ord.2];exact ih.move line
  | away t ih => rw [←projectFar _ _ _ t.ord.2];exact ih.move far
  | turn _ ih => rw [←projTurn];exact ih.move Geodesics.Hex.turn

theorem spectrum (d q : Nat) : Occurs d q ↔ Hit d q := by
  constructor
  · rintro ⟨G,b,x,y,rfl,rfl⟩
    exact b.seen x y
  · rintro ⟨h,a,b,s,k⟩
    obtain ⟨E,c,_,x,n⟩:=s.ends
    simp only [Edge.ray,beam,Prod.mk.injEq] at n
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,c,E.u,x,n.1,n.2.1⟩
    · exact ⟨_,c,E.v,x,n.2.2.1,n.2.2.2⟩

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n+fib (n+1)

theorem mono (n : Nat) : fib n ≤ fib (n+1) := by
  cases n with
  | zero => decide +kernel
  | succ n => rw [show fib (n+1+1)=fib n+fib (n+1) by rw [fib]]; omega

theorem monoStep (x y : Nat) (l : x≤y) (u : y≤x+1) : fib x≤fib y := by
  rcases (show y=x ∨ y=x+1 by omega) with rfl|rfl
  · exact Nat.le_refl _
  · exact mono _

theorem State.bound {h a b : Nat} (s : State h a b) :
    a≤fib (h/2+1) ∧ b≤fib (h/2+2) := by
  induction s with
  | base => decide +kernel
  | @turn h a b s ih =>
    have x:=monoStep (h/2+1) ((h+1)/2+1) (by omega) (by omega)
    have t:=Nat.le_trans ih.1 x
    exact ⟨t,Nat.le_trans t (mono _)⟩
  | @straight h a b s ih | @away h a b s ih =>
    rw [show (h+2)/2=h/2+1 by omega,show h/2+1+1=h/2+2 by omega,
      show fib (h/2+1+2)=fib (h/2+1)+fib (h/2+2) by rw [fib]]
    have := s.ord;omega

theorem Hit.bound {d q : Nat} (p : Hit d q) : q≤fib ((d+3)/2) := by
  obtain ⟨h,a,b,s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=p
  · exact Nat.le_trans s.bound.1 (monoStep _ _ (by omega) (by omega))
  · rw [show (h+1+3)/2=h/2+2 by omega];exact s.bound.2

theorem zig (t : Nat) (z : State t 1 1) (m : Nat) :
    State (t+2*m) (fib (m+1)) (fib (m+2)) := by
  induction m with
  | zero => exact z
  | succ m ih =>
    rw [show t+2*(m+1)=t+2*m+2 by omega,
      show fib (m+1+2)=fib (m+1)+fib (m+2) by rw [fib]]
    exact ih.away

theorem maximum (d : Nat) (hd : 0<d) :
    Occurs d (fib ((d+3)/2)) ∧ ∀ q, Occurs d q → q≤fib ((d+3)/2) := by
  refine ⟨(spectrum ..).mpr ?_,fun q p => ((spectrum _ q).mp p).bound⟩
  let m:=(d-1)/2
  have j : (d+3)/2=m+2 := by unfold m;omega
  rw [j]
  rcases (show d=2*m+1 ∨ d=2*m+2 by unfold m;omega) with r|r
  · exact ⟨_,_,_,zig 0 .base m,.inr ⟨by omega,rfl⟩⟩
  · exact ⟨_,_,_,zig 1 State.base.turn m,.inr ⟨by omega,rfl⟩⟩

#print axioms spectrum
#print axioms maximum

end
end Geodesics.Hex.Paths
