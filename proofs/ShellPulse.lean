import ShellMix
/-! A variable end of an arbitrary straight arm puts four readings on the new branch. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

def Pulse (l : List Ray) := ∃ P Q : Tip, P.X=Q.X ∧ P.Y=Q.Y ∧
    ∀ g, sum P.body.e.readings g-sum Q.body.e.readings g=sum l g

namespace Pulse
variable {l : List Ray}
theorem step (w : Pulse l) (r : Port ring) : Pulse (l.map (project r)) := by
  obtain ⟨P,Q,a,b,s⟩:=w
  refine ⟨P.add r,Q.add r,?_,?_,?_⟩
  · rw [Tip.nextX,Tip.nextX,a]
  · rw [Tip.nextY,Tip.nextY,b]
  · intro g;rw [Tip.forward,Tip.forward,sum_map]
    have :=s (fun x => g (project r x))
    omega

theorem finish (w : Pulse l) : Effect (interact l ring.readings) := by
  obtain ⟨P,Q,a,b,s⟩:=w
  have m : Balanced (P.add line).piece P.piece (Q.add line).piece Q.piece := by
    intro g
    rw [sum_permute (P.outside line),sum_permute (Q.outside line),sum_append,sum_append,a,b]
    omega
  refine (m.effect (Tip.built _) (Tip.built _) (Tip.built _) (Tip.built _)).congr ?_
  intro f
  unfold quartet
  rw [Tip.delta,Tip.delta]
  unfold interact
  have :=s (fun x => sum ring.readings fun y => f (cross x y))
  omega
end Pulse

def stem : Nat → Frame
| 0 => Frame.base
| j+1 => (stem j).extend line

theorem moreTop {P : Frame} (w : ValidTile P.top) (r : Port ring) :
    ValidTile (P.extend r).top := .join (Join.join P.top.e ring) P.top.free hexagon.free w .ring

theorem stemOk (j : Nat) : ValidTile (stem j).top := by
  induction j with
  | zero => exact .ring
  | succ k ih => exact moreTop (P:=stem k) ih line

theorem stemRead (j : Nat) : (stem j).X=reflect (beam (2*j+1) 1 (j+1)) ∧
    (stem j).Y=reflect (beam (2*j+2) 1 (j+2)) := by
  induction j with
  | zero => decide +kernel
  | succ k ih =>
    rw [stem,Frame.newX,Frame.newY,ih.1,ih.2,projOther _ _ _ (by omega),projOther _ _ _ (by omega)]
    rw [show 2*k+1+2=2*(k+1)+1 by omega,show 2*k+2+2=2*(k+1)+2 by omega,
      show 1+(k+1)=k+1+1 by omega,show 1+(k+2)=k+1+2 by omega]
    exact ⟨rfl,rfl⟩

def front (P : Frame) (h : ValidTile P.top) : Tip := ⟨P.root,h,P.gate⟩
theorem init (j : Nat) :
    Pulse (ring.readings.map (carry (stem j).X (stem j).Y)) := by
  let P:=stem j
  let r:=line
  let J:=Join.join P.top.e ring
  refine ⟨front (P.extend r) (moreTop (P:=P) (stemOk j) r),front P (stemOk j),?_,?_,?_⟩
  · exact P.input.moveOld J P.outlet.x
  · exact P.input.moveOld J P.outlet.y
  · intro g
    change sum (P.extend r).inside g-sum P.inside g=_
    rw [sum_permute (P.newIn r),sum_append]
    change sum P.inside g + sum (ring.readings.map (carry P.X P.Y)) g - sum P.inside g = sum (ring.readings.map (carry P.X P.Y)) g
    omega

def table (h a b c e : Nat) : List Ray :=
  [beam h a b,beam (h+1) a b,beam (h+2) (a+c) (b+e),beam (h+1) c e]
def Board (h a b c e : Nat) := Pulse (table h a b c e)

theorem launch (j : Nat) : Board (2*j+2) 1 1 (j+1) (j+2) := by
  obtain ⟨P,Q,a,b,r⟩:=init j
  refine ⟨P,Q,a,b,?_⟩
  intro g
  rw [r,(stemRead j).1, (stemRead j).2,sum_map,sum_permute ringRead]
  rw [←sum_map]
  apply congrArg (fun l => sum l g)
  simp [table,beam,carry,cross,extend,reflect,show ¬2*j+1<2*j by omega]
  <;> omega
#print axioms launch
#print axioms Pulse.finish

end
end Geodesics.Hex.Paths
