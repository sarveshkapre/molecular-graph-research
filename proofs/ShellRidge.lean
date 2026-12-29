import ShellDelay
/-! Complete triangularization at every distance from eight onwards. This uses no external number theory. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

def Ridge (h x y : Nat) := State h x y ∧ Peak h x y
def Attained (d q : Nat) := ∃ h x y, Ridge h x y ∧ q=x+y ∧ h+3≤d
namespace Ridge
variable {h x y : Nat}
theorem start (j : Nat) : Ridge (2*j+4) (j+2) (j+3) := by
  have z (k : Nat) : State (2*k) 1 (k+1) := by
    induction k with
    | zero => exact .base
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega,show k+1+1=1+(k+1) by omega]
      exact ih.straight
  refine ⟨?_,Peak.beginAt j⟩
  have p:=(z (j+1)).away
  rwa [show 2*(j+1)+2=2*j+4 by omega,show 1+(j+1+1)=j+3 by omega] at p
theorem straight (v : Ridge h x y) : Ridge (h+2) x (x+y) :=
  ⟨v.1.straight,v.2.straight⟩
theorem away (v : Ridge h x y) : Ridge (h+2) y (x+y) :=
  ⟨v.1.away,v.2.away⟩
theorem turn (v : Ridge h x y) : Ridge (h+1) x x := ⟨v.1.turn,v.2.turn⟩

theorem follow (w : Ridge h x y) (j : Nat) : Ridge (h+2*j) x (y+x*j) := by
  induction j with
  | zero => simpa using w
  | succ j ih =>
    rw [Nat.mul_succ x,show h+2*(j+1)=h+2*j+2 by omega,
      show y+(x*j+x)=x+(y+x*j) by omega]
    exact ih.straight
end Ridge

theorem Attained.leading {d q : Nat} (p : Attained d q) : Leading d q := by
  obtain ⟨h,x,y,u,rfl,l⟩:=p
  obtain ⟨a,b,c⟩:=u.2.covers
  rcases (show d=h+3 ∨ d=h+4 ∨ d=h+5 ∨ h+6≤d by omega) with rfl|rfl|rfl|m
  · exact a
  · exact b
  · exact c
  · have hit : Hit (h+3) (x+y) := ⟨_,_,_,u.1.straight,.inr ⟨rfl,rfl⟩⟩
    exact hit.late d m

theorem stretch {d q : Nat} (p : 5≤q) (m : 2*q≤d+1) : Attained d q := by
  let j:=(q-4)/2
  rcases (show q=4+2*j ∨ q=5+2*j by unfold j;omega) with a|a
  · exact ⟨_,_,_,(Ridge.start 0).turn.follow j,by omega,by omega⟩
  · exact ⟨_,_,_,(Ridge.start 0).follow j,by omega,by omega⟩

/-- As soon as the lower count first exceeds one, the same two
counts are available on the highest input row at no greater cost. -/
theorem State.reduce {h a b : Nat} (s : State h a b) :
    (a=1 ∧ 2*b≤h+2) ∨ (1<a ∧ ∃ n, n≤h ∧ Ridge n a b) := by
  induction s with
  | base => exact .inl ⟨rfl,by decide⟩
  | straight _ ih =>
    rcases ih with ⟨rfl,k⟩|⟨p,n,y,r⟩
    · exact .inl ⟨rfl,by omega⟩
    · exact .inr ⟨p,_,by omega,r.straight⟩
  | @away h a b s ih =>
    rcases ih with ⟨rfl,k⟩|⟨p,n,y,r⟩
    · by_cases t : b=1
      · exact .inl ⟨t,by omega⟩
      · have :=s.ord
        have z:=Ridge.start (b-2)
        rw [show b-2+2=b by omega,show b-2+3=1+b by omega] at z
        exact .inr ⟨by omega,_,by omega,z⟩
    · have :=s.ord
      exact .inr ⟨by omega,_,by omega,r.away⟩
  | turn _ ih =>
    rcases ih with ⟨rfl,k⟩|⟨p,n,y,r⟩
    · exact .inl ⟨rfl,by omega⟩
    · exact .inr ⟨p,_,by omega,r.turn⟩

theorem State.last {h a b : Nat} (s : State h a b) :
    (a=1 ∨ ∃ n x y, State n x y ∧ a=x+y ∧ n+3≤h) ∧
    (b=1 ∨ ∃ n x y, State n x y ∧ b=x+y ∧ n+3≤h+1) := by
  induction s with
  | base => exact ⟨.inl rfl,.inl rfl⟩
  | straight p ih =>
    refine ⟨?_,.inr ⟨_,_,_,p,rfl,by omega⟩⟩
    rcases ih.1 with t|⟨_,_,_,w,u,v⟩
    · exact .inl t
    · exact .inr ⟨_,_,_,w,u,by omega⟩
  | away p ih =>
    refine ⟨?_,.inr ⟨_,_,_,p,rfl,by omega⟩⟩
    rcases ih.2 with t|⟨_,_,_,w,u,v⟩
    · exact .inl t
    · exact .inr ⟨_,_,_,w,u,by omega⟩
  | turn p ih =>
    rcases ih.1 with t|⟨_,_,_,w,u,v⟩
    · exact ⟨.inl t,.inl t⟩
    · exact ⟨.inr ⟨_,_,_,w,u,by omega⟩,.inr ⟨_,_,_,w,u,by omega⟩⟩

theorem Hit.leading {d q : Nat} (s : Hit d q) (k : 8≤d) : Leading d q := by
  have latest : q=1 ∨ ∃ n x y, State n x y ∧ q=x+y ∧ n+3≤d := by
    obtain ⟨h,a,b,p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=s
    · exact p.last.1
    · exact p.last.2
  by_cases big : 5≤q
  · rcases latest with w|⟨n,x,y,t,rfl,l⟩
    · omega
    rcases t.reduce with ⟨rfl,v⟩|⟨_,i,j,r⟩
    · exact (stretch big (by omega : 2*(1+y)≤d+1)).leading
    · exact (show Attained d (x+y) from ⟨_,_,_,r,rfl,by omega⟩).leading
  have pos : 0<q := by
    obtain ⟨h,a,b,p,w⟩:=s
    have :=p.ord;omega
  rcases (show q=1 ∨ q=2 ∨ q=3 ∨ q=4 by omega) with rfl|rfl|rfl|rfl
  · exact (show Hit 1 1 from ⟨_,_,_,.base,.inr ⟨rfl,rfl⟩⟩).late d (by omega)
  · exact (show Hit 3 2 from ⟨_,_,_,State.base.straight,.inr ⟨rfl,rfl⟩⟩).late d (by omega)
  · exact (show Hit 5 3 from ⟨_,_,_,State.base.straight.straight,.inr ⟨rfl,rfl⟩⟩).late d (by omega)
  · exact (show Attained d 4 from ⟨_,_,_,(Ridge.start 0).turn,rfl,by omega⟩).leading

#print axioms Hit.leading

end
end Geodesics.Hex.Paths
