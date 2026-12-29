import HexStem
/-! Taking a difference at each end of a branch cancels all but the
interactions of its two new hexagons. -/
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

theorem mosaicCost {G : Net} (p : Mosaic G) : ∃ n : Nat, G.vertices.length+2=4*n := by
  induction p with
  | first => exact ⟨5,rfl⟩
  | second => exact ⟨5,rfl⟩
  | third => exact ⟨6,rfl⟩
  | fourth => exact ⟨6,rfl⟩
  | unit => exact ⟨2,rfl⟩
  | fuse J _ _ _ _ h j =>
    obtain ⟨k,h⟩:=h
    obtain ⟨l,j⟩:=j
    have d:=J.size
    refine ⟨k+l-1,?_⟩
    unfold Join.net
    change J.b.vertices.length+2=_
    omega

def Possible (g : Test → Int) := ∃ n, Found n g

theorem Possible.sub {g h : Test → Int} (u : Possible g) (v : Possible h) :
    Possible (fun f => g f-h f) := by
  obtain ⟨_,u⟩:=u
  obtain ⟨_,v⟩:=v
  exact ⟨_,u.sub v⟩

theorem Possible.eq {g h : Test → Int} (u : Possible g) (e : ∀ f, g f=h f) :
    Possible h := (funext e : g=h) ▸ u

def meet (P : Frame) (R : Tile) (f : Test) :=
  score P.top.e.g f+interact P.inside R.e.readings f

theorem Frame.Surface.meet {P Q : Frame} (s : P.Surface Q) (R : Tile) :
    Possible (fun f => Hex.meet P R f-Hex.meet Q R f) := by
  refine ⟨_,P.root.paste R P.gate,Q.root.paste R Q.gate,mosaicCost
    (P.root.paste R P.gate).form |>.choose_spec,s.closed R,?_⟩
  intro f
  rw [Tile.pasteVal,Tile.pasteVal]
  change score P.top.e.g f+_ - _ + interact P.inside _ f -
    (score Q.top.e.g f + _ - _ + interact Q.inside _ f) = _
  simp only [Hex.meet]
  omega

def fresh (x y : Ray) := ring.readings.map (carry x y)
def double (P : Frame) (r : List Ray) (f : Test) :=
  interact (fresh P.X P.Y) r f

theorem Frame.grow (P : Frame) (R : Tile) (f : Test) :
    meet (P.extend line) R f-meet P R f =
      score (P.extend line).top.e.g f-score P.top.e.g f+double P R.e.readings f := by
  unfold meet
  rw [interact_perm (P.newIn line) (List.Perm.refl _)]
  simp only [interact,sum_append,double,fresh]
  omega

theorem Frame.Matched.one {P Q : Frame} (s : P.Matched Q) (R : Tile) :
    Possible (fun f => (score (P.extend line).top.e.g f-score P.top.e.g f+double P R.e.readings f)-
      (score (Q.extend line).top.e.g f-score Q.top.e.g f+double Q R.e.readings f)) := by
  apply (((s.step line).surface.meet R).sub (s.surface.meet R)).eq
  intro f
  rw [← Frame.grow,← Frame.grow]
  omega

theorem double_add (P : Frame) {S R : Tile} {l : List Ray}
    (e : S.e.readings.Perm (R.e.readings++l)) (f : Test) :
    double P S.e.readings f=double P R.e.readings f+double P l f := by
  unfold double
  rw [interact_perm (List.Perm.refl _) e]
  simp only [interact,sum_append,sum_plus]

theorem Frame.Matched.two {P Q : Frame} (s : P.Matched Q)
    {n : Nat} {x y : Ray} (h : Signal n x y) :
    Possible (fun f => double P (fresh x y) f-double Q (fresh x y) f) := by
  obtain ⟨S,p,_,rfl,rfl⟩:=h
  let R : Tile := ⟨p.edge,S.form,p.free⟩
  let T := S.paste hexagon p
  have u : T.e.readings.Perm (R.e.readings++fresh (S.e.ray p.x) (S.e.ray p.y)) :=
    S.pasteRead hexagon p
  apply ((s.one T).sub (s.one R)).eq
  intro f
  rw [double_add P u,double_add Q u]
  omega

#print axioms Frame.Matched.two
end
end Geodesics.Hex
