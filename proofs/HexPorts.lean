import HexMass

/-! An outward-facing edge and its transfer through a splice. -/
namespace Geodesics.Hex
set_option autoImplicit false
open Edge
noncomputable section

def carry (x y z : Ray) : Ray :=
  ((cross x z).1,(cross x z).2,(cross y z).1,(cross y z).2)

theorem Edge.full (E : Edge) :
    (E.g.vertices.map E.ray).Perm ((0,1,1,1)::(1,1,0,1)::E.readings) := by
  have x : E.ray E.u = (0,1,1,1) := by
    simp only [ray,E.g.selfD,E.g.selfW,E.g.ok.symD E.v E.u,E.g.ok.symW E.v E.u,
      E.unitD,E.unitW]
  have y : E.ray E.v = (1,1,0,1) := by
    simp only [ray,E.g.selfD,E.g.selfW,E.unitD,E.unitW]
  simpa only [List.map_cons,x,y,readings] using E.reorder.map E.ray

structure Port (E : Edge) where
  x : E.g.V
  y : E.g.V
  step : y ∈ E.g.near x
  ix : E.Inside x
  iy : E.Inside y
  fx : E.g.Free x
  fy : E.g.Free y

namespace Port
variable {E F : Edge} (p : Port E) (J : Join E F)
def edge : Edge := ⟨E.g,p.x,p.y,p.step,E.alt⟩
theorem free : p.edge.Free := ⟨p.fx,p.fy⟩
def move : Edge := J.keepEdge p.x p.y p.step
theorem moveFree : (p.move J).Free := ⟨J.keep p.ix p.fx,J.keep p.iy p.fy⟩
def flip (he : E.Free) : Port p.edge where
  x := E.u
  y := E.v
  step := E.adj
  ix := ⟨Ne.symm p.ix.1,Ne.symm p.iy.1⟩
  iy := ⟨Ne.symm p.ix.2,Ne.symm p.iy.2⟩
  fx := he.1
  fy := he.2

theorem moveOld (z : E.g.V) :
    (p.move J).ray (J.i z)=p.edge.ray z :=
  Prod.ext (J.old p.x z).1 (Prod.ext (J.old p.x z).2 (Prod.ext
    (J.old p.y z).1 (J.old p.y z).2))

theorem moveNew (z : F.g.V) :
    (p.move J).ray (J.j z) = carry (E.ray p.x) (E.ray p.y) (F.ray z) := by
  have a:=J.through p.x z
  have b:=J.through p.y z
  have h₁:=congrArg Prod.fst a
  have h₂:=congrArg Prod.snd a
  exact Prod.ext h₁ (Prod.ext h₂ b)

theorem moved :
    (p.move J).readings.Perm
      (p.edge.readings ++ F.readings.map (carry (E.ray p.x) (E.ray p.y))) := by
  let psi : J.b.V → Ray := (p.move J).ray
  have h := J.listing.map psi
  have g : ((p.move J).g.vertices.map (p.move J).ray).Perm
      (p.edge.g.vertices.map p.edge.ray ++ F.readings.map (carry (E.ray p.x) (E.ray p.y))) := by
    rw [List.map_append,List.map_map,List.map_map] at h
    have h₁ : (psi ∘ J.i) = p.edge.ray := funext (p.moveOld J)
    have h₂ : (psi ∘ J.j) = carry (E.ray p.x) (E.ray p.y) ∘ F.ray :=
      funext (p.moveNew J)
    rw [h₁,h₂] at h
    rw [readings,List.map_map]
    exact h
  exact ((p.move J).full.symm.trans (g.trans
    (p.edge.full.append_right _))).cons_inv.cons_inv

def across (q : Port F) : Port (p.move J) where
  x := J.j q.x
  y := J.j q.y
  step := J.swap.edge q.x q.y q.step
  ix := ⟨Ne.symm (J.separate p.ix),Ne.symm (J.separate p.iy)⟩
  iy := ⟨Ne.symm (J.separate p.ix),Ne.symm (J.separate p.iy)⟩
  fx := J.swap.keep q.ix q.fx
  fy := J.swap.keep q.iy q.fy

def along (q : Port E) (a : p.edge.Inside q.x) (b : p.edge.Inside q.y) :
    Port (p.move J) where
  x := J.i q.x
  y := J.i q.y
  step := J.edge q.x q.y q.step
  ix := ⟨fun h => a.1 (J.ii _ _ h),fun h => a.2 (J.ii _ _ h)⟩
  iy := ⟨fun h => b.1 (J.ii _ _ h),fun h => b.2 (J.ii _ _ h)⟩
  fx := J.keep q.ix q.fx
  fy := J.keep q.iy q.fy

end Port
#print axioms Port.moved
end
end Geodesics.Hex
