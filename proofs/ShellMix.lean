import ShellBuffer
/-! Cancellation of two independent end choices. The signed comparison is exact through any finite distance. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

variable {P Q R U : Tile}

theorem Balanced.mix (p : Balanced P Q R U) (l : List Ray) (f : Test) :
    interact l P.e.readings f-interact l Q.e.readings f =
    interact l R.e.readings f-interact l U.e.readings f := by
  unfold interact
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sum_cons]
    have :=p (fun y => f (cross x y))
    omega

def quartet (P Q R U : Tile) (f : Test) :=
    score P.e.g f-score Q.e.g f - (score R.e.g f-score U.e.g f)

theorem Balanced.wrap (p : Balanced P Q R U) (d : Nat) (f : Test) :
    quartet (buffer d P) (buffer d Q) (buffer d R) (buffer d U) f=quartet P Q R U f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have := (p.all d).mix hexagon.e.readings f
    unfold quartet at *
    simp only [buffer,jacket]
    rw [hexagon.pasteVal (buffer d P) line f,hexagon.pasteVal (buffer d Q) line f,
      hexagon.pasteVal (buffer d R) line f,hexagon.pasteVal (buffer d U) line f]
    omega

theorem Balanced.effect (p : Balanced P Q R U)
    (a : ValidTile P) (b : ValidTile Q) (c : ValidTile R) (e : ValidTile U) :
    Effect (quartet P Q R U) := by
  intro d
  have left:=allNear P Q d
  have right:=allNear U R d
  refine ⟨_,_,(buffered a d).forked (buffered e d),
    (buffered b d).forked (buffered c d),?_,left.forked right,?_⟩
  · rw [forkLength,forkLength,(p.all d).length]
  · intro f h
    rw [left.joinScore right f h,←p.wrap d f]
    unfold quartet;omega

/-- A mouth at the far end and a distinct marked edge left free for mounting. -/
structure Tip where
  body : Tile
  well : ValidTile body
  outlet : Port body.e

namespace Tip
def edge (S : Tip) := S.body.e
def piece (S : Tip) : Tile := ⟨S.outlet.edge,S.body.form,S.outlet.free⟩
theorem built (S : Tip) : ValidTile S.piece := S.well
def add (S : Tip) (r : Port ring) : Tip :=
  let J:=Join.join S.body.e ring
  ⟨⟨r.move J.swap,.fuse J S.body.free hexagon.free S.body.form .unit,r.moveFree J.swap⟩,
    .join J S.body.free hexagon.free S.well .ring,r.across J.swap S.outlet⟩

def X (S : Tip) := S.body.e.ray S.outlet.x
def Y (S : Tip) := S.body.e.ray S.outlet.y

theorem nextRay (S : Tip) (r : Port ring) (z : S.body.e.g.V) :
    (S.add r).body.e.ray ((Join.join S.body.e ring).i z)=project r (S.body.e.ray z) :=
  readFar (Join.join S.body.e ring).swap r z
theorem nextX (S : Tip) (r : Port ring) : (S.add r).X = project r S.X :=
  S.nextRay r _
theorem nextY (S : Tip) (r : Port ring) : (S.add r).Y = project r S.Y :=
  S.nextRay r _

theorem forward (S : Tip) (r : Port ring) (f : Ray → Int) :
    sum (S.add r).body.e.readings f =
      sum r.edge.readings f + sum S.body.e.readings (fun x => f (project r x)) := by
  let J:=Join.join S.body.e ring
  have w : (S.add r).body.e.readings.Perm
      (r.edge.readings++S.body.e.readings.map (carry (ring.ray r.x) (ring.ray r.y))) :=
    r.moved J.swap
  rw [sum_permute w,sum_append,sum_map]
  apply congrArg (fun v => sum r.edge.readings f+v)
  apply sum_congr
  intro x hx
  obtain ⟨z,_,rfl⟩:=List.mem_map.mp hx
  have h : (S.add r).body.e.ray (J.i z)=
      carry (ring.ray r.x) (ring.ray r.y) (S.body.e.ray z) := r.moveNew J.swap z
  rw [←h]
  exact congrArg f (S.nextRay r z)

theorem outside (S : Tip) (r : Port ring) :
    (S.add r).piece.e.readings.Perm (S.piece.e.readings++ring.readings.map (carry S.X S.Y)) :=
  S.outlet.moved (Join.join S.body.e ring)
theorem delta (S : Tip) (r : Port ring) (f : Test) :
    score (S.add r).piece.e.g f-score S.piece.e.g f=
      score Six f-f (1,1)+interact S.body.e.readings ring.readings f := by
  have z:=(Join.join S.body.e ring).expand f
  change score (Join.join S.body.e ring).net f-score S.body.e.g f=_
  change _=score S.body.e.g f+score Six f-_+_ at z
  omega
end Tip
#print axioms Balanced.effect
#print axioms Tip.forward

end
end Geodesics.Hex.Paths
