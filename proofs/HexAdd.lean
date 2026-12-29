import HexTile
/-!
Add differences by hanging two rooted pieces from alternate sides of
one hexagon. The unused side is the outlet. Count the cells plus one
so that costs add under this operation.
-/
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

def Cost (S : Tile) (n : Nat) := S.e.g.vertices.length+2=4*n
def Twin (S T : Tile) := S.e.readings.Perm T.e.readings

theorem Twin.sameSize {S T : Tile} (h : Twin S T) :
    S.e.g.vertices.length=T.e.g.vertices.length := by
  have e := List.Perm.length_eq h
  simp only [readings,List.length_map] at e
  rw [S.e.size,T.e.size,e]

theorem interact_perm {a b c d : List Ray} (p : a.Perm b) (q : c.Perm d)
    (f : Test) : interact a c f=interact b d f := by
  unfold interact
  rw [sum_permute p]
  apply sum_congr
  intro x _
  exact sum_permute q _

theorem pasteCost (S T : Tile) (p : Port S.e) (k m : Nat)
    (a : Cost S k) (b : Cost T m) : Cost (S.paste T p) (k+m-1) := by
  unfold Cost at *
  have s := (Join.join S.e T.e).size
  change (Join.join S.e T.e).b.vertices.length+2=_
  omega

def arm0 (S : Tile) : Tile := hexagon.paste S away

def arm1 (S : Tile) : Port (arm0 S).e :=
  away.along (Join.join ring S.e) turn
    (by change (5:Fin 6)≠3 ∧ (5:Fin 6)≠2;decide +kernel)
    (by change (4:Fin 6)≠3 ∧ (4:Fin 6)≠2;decide +kernel)

def fork (S U : Tile) : Tile := (arm0 S).paste U (arm1 S)

theorem liftTwin {S T : Tile} (h : Twin S T) (p : Port ring) :
    Twin (hexagon.paste S p) (hexagon.paste T p) := by
  exact (hexagon.pasteRead S p).trans (((List.Perm.map _ h).append_left _).trans
    (hexagon.pasteRead T p).symm)

theorem forkTwin {S T U V : Tile} (h : Twin S T) (g : Twin U V) :
    Twin (fork S U) (fork T V) := by
  have base : (arm1 S).edge.readings.Perm (arm1 T).edge.readings := liftTwin h turn
  have x (P : Tile) : (arm0 P).e.ray (arm1 P).x=away.edge.ray turn.x :=
    away.moveOld (Join.join ring P.e) turn.x
  have y (P : Tile) : (arm0 P).e.ray (arm1 P).y=away.edge.ray turn.y :=
    away.moveOld (Join.join ring P.e) turn.y
  apply ((arm0 S).pasteRead U (arm1 S)).trans
  refine List.Perm.trans ?_ ((arm0 T).pasteRead V (arm1 T)).symm
  rw [x S,y S,x T,y T]
  exact base.append (List.Perm.map _ g)

theorem forkCost (S U : Tile) (k m : Nat) (h : Cost S k) (g : Cost U m) :
    Cost (fork S U) (k+m) := by
  have w := pasteCost hexagon S away 2 k (by rfl) h
  have z := pasteCost (arm0 S) U (arm1 S) _ m w g
  rw [show 2+k-1+m-1=k+m by omega] at z
  exact z

theorem forkScore {S T U V : Tile} (h : Twin S T) (g : Twin U V) (f : Test) :
    score (fork S U).e.g f-score (fork T V).e.g f =
      (score S.e.g f-score T.e.g f)+(score U.e.g f-score V.e.g f) := by
  have z := interact_perm (show Twin (arm0 S) (arm0 T) from liftTwin h away) g f
  have w := interact_perm (List.Perm.refl hexagon.e.readings) h f
  unfold fork
  rw [Tile.pasteVal,Tile.pasteVal _ V, z]
  have start (P : Tile) : score (arm0 P).e.g f = score hexagon.e.g f +
      score P.e.g f - f (1,1) + interact hexagon.e.readings P.e.readings f :=
    hexagon.pasteVal P away f
  rw [start S,start T,w]
  omega

def Found (n : Nat) (d : Test → Int) : Prop :=
  ∃ S T : Tile, Cost S n ∧ Twin S T ∧ ∀ f, score S.e.g f-score T.e.g f=d f

namespace Found
variable {n m : Nat} {p q : Test → Int}

theorem neg (h : Found n p) : Found n (fun f => -p f) := by
  obtain ⟨S,T,c,t,a⟩:=h
  refine ⟨T,S,?_,List.Perm.symm t,fun f => ?_⟩
  · unfold Cost;rw [← t.sameSize];exact c
  · change _ = -p f;have := a f;omega

theorem add (h : Found n p) (g : Found m q) : Found (n+m) (fun f => p f+q f) := by
  obtain ⟨S,T,c,t,a⟩:=h
  obtain ⟨U,V,d,u,b⟩:=g
  exact ⟨fork S U,fork T V,forkCost S U n m c d,forkTwin t u,
    fun f => by rw [forkScore t u,a,b]⟩

theorem sub (h : Found n p) (g : Found m q) : Found (n+m) (fun f => p f-q f) := by
  simpa only [Int.sub_eq_add_neg] using h.add g.neg

theorem congr (h : Found n p) (g : ∀ f, p f=q f) : Found n q := funext g ▸ h

end Found
#print axioms Found.sub
end
end Geodesics.Hex
