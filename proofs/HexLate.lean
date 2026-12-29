import HexFive
import HexTerminal
/-! Construct a prescribed pair of path counts at every sufficiently late
distance. Only the abstract mosaic, without lattice coordinates, is used. -/
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

def Reach (a b : Nat) := a≤b ∧ ∃ r, ∀ h, r≤h → ∃ n, Along n h a b

def far : Port ring :=
  ⟨2,3,by decide +kernel,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    ringFree _,ringFree _⟩

theorem projectFar (h a b : Nat) (le : a≤b) :
    project far (beam h a b) = beam (h+2) b (a+b) := by
  have x : ring.ray far.x=(2,1,1,1) := by decide +kernel
  have y : ring.ray far.y=(3,2,2,1) := by decide +kernel
  simp [project,x,y,cross,extend,beam]
  omega

namespace Along
variable {n h a b : Nat}
theorem bend (z : Along n h a b) : Along (n+1) (h+1) a a := by
  obtain ⟨c,d,_,u⟩:=z
  have g:=u.up turn
  rw [projTurn,projTurn] at g
  exact ⟨c,c,Nat.le_refl _,g⟩

theorem reflectFront (z : Along n h a b) (le : a≤b) : Along (n+1) (h+2) b (a+b) := by
  obtain ⟨c,d,l,u⟩:=z
  have g:=u.up far
  rw [projectFar _ _ _ le,projectFar _ _ _ l,show h+1+2=h+2+1 by omega] at g
  exact ⟨d,c+d,by omega,g⟩
end Along

namespace Reach
variable {a b : Nat}

theorem origin : Reach 1 1 := by
  refine ⟨Nat.le_refl _,1,?_⟩
  intro h p
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases a : h=0
    · subst h
      exact ⟨2,1,2,by decide,elbow 0⟩
    obtain ⟨n,w⟩:=ih (by omega)
    exact ⟨n+1,w.bend⟩

theorem next (z : Reach a b) : Reach a (a+b) := by
  obtain ⟨l,r,p⟩:=z
  refine ⟨by omega,r+2,?_⟩
  intro h m
  obtain ⟨n,w⟩:=p (h-2) (by omega)
  exact ⟨n+1,by simpa only [Nat.sub_add_cancel (show 2≤h by omega)] using w.line l⟩

theorem rev (z : Reach a b) : Reach b (a+b) := by
  obtain ⟨l,r,p⟩:=z
  refine ⟨by omega,r+2,?_⟩
  intro h m
  obtain ⟨n,w⟩:=p (h-2) (by omega)
  exact ⟨n+1,by simpa only [Nat.sub_add_cancel (show 2≤h by omega)] using w.reflectFront l⟩

theorem bend (z : Reach a b) : Reach a a := by
  obtain ⟨_,r,p⟩:=z
  refine ⟨Nat.le_refl _,r+1,?_⟩
  intro h m
  obtain ⟨n,w⟩:=p (h-1) (by omega)
  exact ⟨n+1,by simpa only [Nat.sub_add_cancel (show 1≤h by omega)] using w.bend⟩

theorem level (q : Nat) (l : 0<q) : Reach q q := by
  have s : Reach 1 q := by
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases e : q=0
      · subst q;exact origin
      rw [show q+1=1+q by omega]
      exact (ih (by omega)).next
  exact s.rev.bend
end Reach

def Late (P : Nat → Test → Int) :=
  ∃ r, ∀ h : Nat, r≤h → ∃ n, Found n (P h)
namespace Late
variable {P Q : Nat → Test → Int}
theorem add (p : Late P) (q : Late Q) : Late (fun h f => P h f+Q h f) := by
  obtain ⟨i,a⟩:=p
  obtain ⟨j,b⟩:=q
  refine ⟨i+j,fun h l => ?_⟩
  obtain ⟨m,g⟩:=a h (by omega)
  obtain ⟨n,k⟩:=b h (by omega)
  exact ⟨m+n,g.add k⟩

theorem sub (p : Late P) (q : Late Q) : Late (fun h f => P h f-Q h f) := by
  obtain ⟨i,a⟩:=p
  obtain ⟨j,b⟩:=q
  refine ⟨i+j,fun h l => ?_⟩
  obtain ⟨m,g⟩:=a h (by omega)
  obtain ⟨n,k⟩:=b h (by omega)
  exact ⟨m+n,g.sub k⟩

theorem congr (p : Late P) (e : ∀ h f, P h f=Q h f) : Late Q :=
  (funext fun h => funext (e h) : P=Q) ▸ p

theorem shift (p : Late P) (s : Nat) : Late (fun h => P (h+s)) := by
  obtain ⟨r,a⟩:=p
  exact ⟨r,fun h l => a (h+s) (by omega)⟩

theorem earlier (s : Nat) (p : Late (fun h => P (h+s))) : Late P := by
  obtain ⟨r,a⟩:=p
  exact ⟨r+s,fun h l => by
    have z:=a (h-s) (by omega)
    dsimp only at z
    rw [Nat.sub_add_cancel (show s≤h by omega)] at z
    exact z⟩
end Late

#print axioms Reach.level
end
end Geodesics.Hex
