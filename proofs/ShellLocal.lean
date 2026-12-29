import HexRecover
import HexFrame
/-! Finite distance tests and the algebra of attaching separated branches. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

def Scoped (d : Nat) (f : Test) := ∀ x, d≤x.1 → f x=0
def Local (d : Nat) (g : Ray → Int) := ∀ x, d≤x.1 → d≤x.2.2.1 → g x=0
def Same (d : Nat) (l r : List Ray) := ∀ g, Local d g → sum l g=sum r g
def Near (d : Nat) (P Q : Tile) := Same d P.e.readings Q.e.readings
def ValidTile (S : Tile) := Built S.e.g

theorem pureRing : ValidTile hexagon := .ring

theorem ValidTile.paste {S T : Tile} (s : ValidTile S) (t : ValidTile T)
    (p : Port S.e) : ValidTile (S.paste T p) :=
  .join (Join.join S.e T.e) S.free T.free s t

theorem ValidTile.forked {S T : Tile} (s : ValidTile S) (t : ValidTile T) :
    ValidTile (fork S T) := (pureRing.paste s away).paste t (arm1 S)

theorem forkLength (S T : Tile) : (fork S T).e.g.vertices.length=
    S.e.g.vertices.length+T.e.g.vertices.length+2 := by
  have a : (arm0 S).e.g.vertices.length+2=6+S.e.g.vertices.length :=
    (Join.join ring S.e).size
  have b : (fork S T).e.g.vertices.length+2=(arm0 S).e.g.vertices.length+T.e.g.vertices.length :=
    (Join.join (arm0 S).e T.e).size
  omega

theorem sum_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ x, f x=0) : sum l f=0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [sum_cons,h,ih,Int.add_zero]

variable {d : Nat} {P Q R U : Tile}

theorem reflectFar (x y : Ray) (a : d≤x.1) (b : d≤x.2.2.1) : d≤(cross x y).1 := by
  unfold cross extend;split <;> simp <;> omega

theorem enterFar (x y : Ray) (a : d≤y.1) (b : d≤y.2.2.1) : d≤(cross x y).1 := by
  unfold cross extend;split <;> simp [reflect] <;> omega

theorem Local.carryIn {g : Ray → Int} (h : Local d g) (u v : Ray) :
    Local d (fun x => g (carry u v x)) :=
  fun _ l r => h _ (enterFar _ _ l r) (enterFar _ _ l r)

theorem Same.refl (l : List Ray) : Same d l l := fun _ _ => rfl

theorem Same.blend {a b c e : List Ray} (s : Same d a b) (t : Same d c e)
    (f : Test) (h : Scoped d f) : interact a c f=interact b e f := by
  unfold interact
  have a0 : Local d (fun x => sum c fun y => f (cross x y)) := by
    intro x u v;exact sum_zero _ _ (fun y => h _ (reflectFar x y u v))
  rw [s _ a0]
  apply sum_congr
  intro x _
  apply t
  intro y u v;exact h _ (enterFar x y u v)

theorem Near.up (h : Near d P Q) (p : Port ring) :
    Near d (hexagon.paste P p) (hexagon.paste Q p) := by
  intro g u
  rw [sum_permute (hexagon.pasteRead P p),sum_permute (hexagon.pasteRead Q p)]
  simp only [sum_append,sum_map]
  rw [h _ (u.carryIn _ _)]

theorem Near.forked (h : Near d P Q) (t : Near d R U) :
    Near d (fork P R) (fork Q U) := by
  have base : Same d (arm1 P).edge.readings (arm1 Q).edge.readings := h.up turn
  have x (V : Tile) : (arm0 V).e.ray (arm1 V).x=away.edge.ray turn.x :=
    away.moveOld (Join.join ring V.e) turn.x
  have y (V : Tile) : (arm0 V).e.ray (arm1 V).y=away.edge.ray turn.y :=
    away.moveOld (Join.join ring V.e) turn.y
  intro g s
  unfold fork
  rw [sum_permute ((arm0 P).pasteRead R (arm1 P)),sum_permute ((arm0 Q).pasteRead U (arm1 Q))]
  simp only [sum_append,sum_map,x,y]
  rw [base _ s,t _ (s.carryIn _ _)]

theorem Near.joinScore (h : Near d P Q) (t : Near d R U) (f : Test) (s : Scoped d f) :
    score (fork P R).e.g f-score (fork Q U).e.g f =
      (score P.e.g f-score Q.e.g f)+(score R.e.g f-score U.e.g f) := by
  have z:= Same.blend (show Near d (arm0 P) (arm0 Q) from h.up away) t f s
  have w:= Same.blend (Same.refl hexagon.e.readings) h f s
  unfold fork
  rw [Tile.pasteVal,Tile.pasteVal _ U,z]
  have start (V : Tile) : score (arm0 V).e.g f = score hexagon.e.g f+
      score V.e.g f-f (1,1)+interact hexagon.e.readings V.e.readings f :=
    hexagon.pasteVal V away f
  rw [start P,start Q,w]
  omega
#print axioms Near.joinScore

end
end Geodesics.Hex.Paths
