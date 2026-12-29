import HexExtra
import HexPorts
/-!
A mosaic is built from the certified patches and a hexagon by free-edge
amalgamation. This is a combinatorial predicate. The geometric realization
in the planar lattice requires an additional argument.
-/
namespace Geodesics.Hex
set_option autoImplicit false
open Edge
open HexCaps (A B)
noncomputable section
abbrev SixRaw : Raw where
  V := Fin 6
  vertices := [0,1,2,3,4,5]
  near i := ([[1,5],[2,0],[3,1],[4,2],[5,3],[0,4]] : List (List (Fin 6)))[i.val]!
  D i j := (([[0,1,2,3,2,1],[1,0,1,2,3,2],[2,1,0,1,2,3],[3,2,1,0,1,2],[2,3,2,1,0,1],[1,2,3,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W i j := (([[1,1,1,2,1,1],[1,1,1,1,2,1],[1,1,1,1,1,2],[2,1,1,1,1,1],[1,2,1,1,1,1],[1,1,2,1,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem sixValid : Valid SixRaw := by constructor <;> decide +kernel
abbrev Six : Net := ⟨SixRaw,sixValid⟩
abbrev ring : Edge := ⟨Six,0,1,by decide +kernel,by unfold Net.Alternating;decide +kernel⟩
theorem ringFree : ∀ x, Six.Free x := by unfold Net.Free;decide +kernel

def turn : Port ring :=
  ⟨5,4,by decide +kernel,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    ringFree _,ringFree _⟩
def line : Port ring :=
  ⟨4,3,by decide +kernel,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    ringFree _,ringFree _⟩
def away : Port ring :=
  ⟨3,2,by decide +kernel,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    ringFree _,ringFree _⟩

theorem ringRead : ring.readings.Perm [(2,1,1,1),(3,2,2,1),(2,1,3,2),(1,1,2,1)] := by
  have h : ring.g.vertices.map ring.ray = [(0,1,1,1),(1,1,0,1),
      (2,1,1,1),(3,2,2,1),(2,1,3,2),(1,1,2,1)] := by decide +kernel
  have q := ring.full
  rw [h] at q
  exact q.symm.cons_inv.cons_inv

inductive Mosaic : Net → Prop
 | first : Mosaic A
 | second : Mosaic B
 | third : Mosaic HexCaps.E
 | fourth : Mosaic HexCaps.F
 | unit : Mosaic Six
 | fuse {E F : Edge} (J : Join E F) (a : E.Free) (b : F.Free) :
    Mosaic E.g → Mosaic F.g → Mosaic J.net

structure Tile where
  e : Edge
  form : Mosaic e.g
  free : e.Free

theorem Mosaic.subcubic {G : Net} (m : Mosaic G) : G.Subcubic := by
  induction m with
  | first => exact HexCaps.ADegree.1
  | second => exact HexCaps.BDegree.1
  | third => exact HexCaps.EDegree.1
  | fourth => exact HexCaps.FDegree.1
  | unit => unfold Net.Subcubic;decide +kernel
  | fuse J a b _ _ c d => exact J.subcubic c d a b

def hexagon : Tile := ⟨ring,.unit,ringFree _,ringFree _⟩

namespace Tile
def paste (S T : Tile) (p : Port S.e) : Tile :=
  let J := Join.join S.e T.e
  ⟨p.move J, .fuse J S.free T.free S.form T.form,p.moveFree J⟩

theorem pasteRead (S T : Tile) (p : Port S.e) :
    (S.paste T p).e.readings.Perm
      (p.edge.readings ++ T.e.readings.map (carry (S.e.ray p.x) (S.e.ray p.y))) :=
  p.moved (Join.join S.e T.e)

theorem pasteVal (S T : Tile) (p : Port S.e) (f : Test) :
    score (S.paste T p).e.g f = score S.e.g f + score T.e.g f - f (1,1) +
      interact S.e.readings T.e.readings f := (Join.join S.e T.e).expand f
end Tile
end
end Geodesics.Hex
