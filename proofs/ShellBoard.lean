import ShellPulse
/-! Exact signed distribution of the sixteen exclusive terminal pairs. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Board
variable {h a b c e : Nat}
theorem straight (w : Board h a b c e) (r : a≤b) (t : c≤e) :
    Board (h+2) a (a+b) c (c+e) := by
  have p:=(show Pulse _ from w).step line
  simp only [table,List.map_cons,List.map_nil,projLine _ _ _ r,projLine _ _ _ t,
    projLine _ _ _ (Nat.add_le_add r t)] at p
  rw [show h+1+2=h+2+1 by omega,show a+c+(b+e)=a+b+(c+e) by omega] at p
  exact p
theorem away (w : Board h a b c e) (r : a≤b) (t : c≤e) :
    Board (h+2) b (a+b) e (c+e) := by
  have p:=(show Pulse _ from w).step far
  simp only [table,List.map_cons,List.map_nil,projectFar _ _ _ r,projectFar _ _ _ t,
    projectFar _ _ _ (Nat.add_le_add r t)] at p
  rw [show h+1+2=h+2+1 by omega,show a+c+(b+e)=a+b+(c+e) by omega] at p
  exact p
theorem turn (w : Board h a b c e) : Board (h+1) a a c c := by
  have p:=(show Pulse _ from w).step Geodesics.Hex.turn
  simp only [table,List.map_cons,List.map_nil,projTurn] at p
  rw [show h+2+1=h+1+2 by omega] at p
  exact p
end Board

def stroke (h a b : Nat) (f : Test) :=
  f (h+1,a)+f (h+2,a)+f (h+2,b)+f (h+3,a+b)

def result (h a b c e : Nat) (f : Test) :=
  stroke h a b f+stroke (h+1) a b f+stroke (h+2) (a+c) (b+e) f+stroke (h+1) c e f

theorem atEnd (h a b : Nat) (r : a≤b) (f : Test) :
    sum ring.readings (fun y => f (cross (beam h a b) y))=stroke h a b f := by
  rw [sum_permute ringRead]
  have p : cross (beam h a b) (2,1,1,1)=(h+2,b) := by
    simp [cross,extend,beam,Nat.add_sub_of_le r]
  have q : cross (beam h a b) (3,2,2,1)=(h+3,a+b) := by
    simp [cross,extend,beam];omega
  have u : cross (beam h a b) (2,1,3,2)=(h+2,a) := by simp [cross,extend,beam]
  have v : cross (beam h a b) (1,1,2,1)=(h+1,a) := by simp [cross,extend,beam]
  simp only [sum_cons,sum_nil,p,q,u,v,stroke]
  omega

theorem Board.effect {h a b c e : Nat} (w : Board h a b c e) (r : a≤b) (t : c≤e) :
    Effect (result h a b c e) := by
  apply (Pulse.finish w).congr
  intro f
  simp only [table,interact,sum_cons,sum_nil,atEnd _ _ _ r,atEnd _ _ _ t,
    atEnd _ _ _ (Nat.add_le_add r t),result]
  omega
#print axioms Board.effect

end
end Geodesics.Hex.Paths
