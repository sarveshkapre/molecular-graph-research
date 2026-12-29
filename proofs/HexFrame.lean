import HexTransfer

/-! Free edges on three sides. Growing the front leaves the other two ports
untouched. No drawing or assumed chemical interpretation enters this result. -/
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

structure Frame where
  top : Tile
  outlet : Port top.e
  input : Port top.e
  sep1 : input.edge.Inside outlet.x
  sep2 : input.edge.Inside outlet.y

namespace Frame

def base : Frame :=
  ⟨hexagon,turn,far,by change (5:Fin 6)≠2 ∧ (5:Fin 6)≠3;decide +kernel,
    by change (4:Fin 6)≠2 ∧ (4:Fin 6)≠3;decide +kernel⟩

def extend (P : Frame) (r : Port ring) : Frame :=
  let J := Join.join P.top.e ring
  { top := ⟨r.move J.swap,.fuse J P.top.free hexagon.free P.top.form .unit,r.moveFree J.swap⟩
    outlet := r.across J.swap P.outlet
    input := r.across J.swap P.input
    sep1 := ⟨fun h => P.sep1.1 (J.ii _ _ h),fun h => P.sep1.2 (J.ii _ _ h)⟩
    sep2 := ⟨fun h => P.sep2.1 (J.ii _ _ h),fun h => P.sep2.2 (J.ii _ _ h)⟩ }

def X (P : Frame) := P.top.e.ray P.input.x
def Y (P : Frame) := P.top.e.ray P.input.y
def U (P : Frame) := P.top.e.ray P.outlet.x
def V (P : Frame) := P.top.e.ray P.outlet.y
def inside (P : Frame) := P.input.edge.readings
def outside (P : Frame) := P.outlet.edge.readings

theorem project_old (P : Frame) (r : Port ring) (z : P.top.e.g.V) :
    (P.extend r).top.e.ray ((Join.join P.top.e ring).i z) = project r (P.top.e.ray z) := by
  let J := Join.join P.top.e ring
  have a:=J.through z r.x
  have b:=J.through z r.y
  have c:=congrArg Prod.fst a
  have d:=congrArg Prod.snd a
  have k := (val_comm J.net (J.j r.y) (J.i z)).trans b
  exact Prod.ext ((J.net.ok.symD (J.j r.x) (J.i z)).trans c)
    (Prod.ext ((J.net.ok.symW (J.j r.x) (J.i z)).trans d) k)

@[simp] theorem newX (P : Frame) (r : Port ring) : (P.extend r).X = project r P.X :=
  project_old P r P.input.x
@[simp] theorem newY (P : Frame) (r : Port ring) : (P.extend r).Y = project r P.Y :=
  project_old P r P.input.y
@[simp] theorem newU (P : Frame) (r : Port ring) : (P.extend r).U = project r P.U :=
  project_old P r P.outlet.x
@[simp] theorem newV (P : Frame) (r : Port ring) : (P.extend r).V = project r P.V :=
  project_old P r P.outlet.y

theorem newIn (P : Frame) (r : Port ring) :
    (P.extend r).inside.Perm (P.inside ++ ring.readings.map (carry P.X P.Y)) :=
  P.input.moved (Join.join P.top.e ring)

theorem newOut (P : Frame) (r : Port ring) :
    (P.extend r).outside.Perm (P.outside ++ ring.readings.map (carry P.U P.V)) :=
  P.outlet.moved (Join.join P.top.e ring)

def Surface (P Q : Frame) : Prop :=
  P.outside.Perm Q.outside ∧
  P.input.edge.ray P.outlet.x=Q.input.edge.ray Q.outlet.x ∧
  P.input.edge.ray P.outlet.y=Q.input.edge.ray Q.outlet.y

theorem Surface.step {P Q : Frame} (s : Surface P Q) (u : P.U=Q.U) (v : P.V=Q.V)
    (r t : Port ring) : Surface (P.extend r) (Q.extend t) := by
  refine ⟨?_,?_,?_⟩
  · apply (P.newOut r).trans
    refine List.Perm.trans ?_ (Q.newOut t).symm
    rw [u,v]
    exact s.1.append_right _
  · exact (P.input.moveOld (Join.join P.top.e ring) P.outlet.x).trans
       (s.2.1.trans (Q.input.moveOld (Join.join Q.top.e ring) Q.outlet.x).symm)
  · exact (P.input.moveOld (Join.join P.top.e ring) P.outlet.y).trans
       (s.2.2.trans (Q.input.moveOld (Join.join Q.top.e ring) Q.outlet.y).symm)

def root (P : Frame) : Tile := ⟨P.input.edge,P.top.form,P.input.free⟩
def gate (P : Frame) : Port P.root.e :=
  ⟨P.outlet.x,P.outlet.y,P.outlet.step,P.sep1,P.sep2,P.outlet.fx,P.outlet.fy⟩

theorem Surface.closed {P Q : Frame} (s : Surface P Q) (T : Tile) :
    Twin (P.root.paste T P.gate) (Q.root.paste T Q.gate) := by
  apply (P.root.pasteRead T P.gate).trans
  refine List.Perm.trans ?_ (Q.root.pasteRead T Q.gate).symm
  apply s.1.append
  have a : P.root.e.ray P.gate.x=Q.root.e.ray Q.gate.x := s.2.1
  have b : P.root.e.ray P.gate.y=Q.root.e.ray Q.gate.y := s.2.2
  rw [a,b]
end Frame
#print axioms Frame.Surface.closed
end
end Geodesics.Hex
