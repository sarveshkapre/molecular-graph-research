import HexSeed
/-! No port of the joined piece touches the seam. Readings on the far side compose. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

theorem more (E : Edge) (e : Built E.g) : ∃ x, x∈E.g.near E.u ∧ E.Inside x := by
  obtain ⟨a,b,c,d,h,_,_,_,_,_,z⟩:=e.mosaic.faces.1 _ _ E.adj
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  refine ⟨d,(E.g.ok.undirected _ _).mpr z,?_⟩
  unfold Inside
  grind

variable {E F : Edge} (J : Join E F)
theorem closed (e : Built E.g) (f : Built F.g) : ¬J.net.Free (J.i E.u) := by
  obtain ⟨a,x,h⟩:=more E e
  obtain ⟨b,y,k⟩:=more F f
  have r : J.i E.v≠J.i a := fun m => h.2 (J.ii _ _ m.symm)
  have t : J.i E.v≠J.j b := by
    rw [J.snd]
    exact fun m => k.2 (J.jj _ _ m.symm)
  have b0 : J.j b ∈ J.net.near (J.i E.u) := by
    rw [J.fst]
    exact J.swap.edge _ _ y
  have l : [J.i E.v,J.i a,J.j b].Nodup := by simp [r,t,J.separate (y:=b) h]
  have m : [J.i E.v,J.i a,J.j b] ⊆ J.net.near (J.i E.u) := by
    intro z w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl
    · exact J.edge _ _ E.adj
    · exact J.edge _ _ x
    · exact b0
  have w : 3≤(J.net.near (J.i E.u)).length:=l.length_le_of_subset m
  unfold Net.Free
  omega

theorem openOld (e : Built E.g) (f : Built F.g) (z : E.g.V) (h : J.net.Free (J.i z)) :
    E.Inside z ∧ E.g.Free z := by
  have a : E.Inside z := by
    constructor
    · intro w;subst z;exact closed J e f h
    · intro w;subst z;exact closed J.reverse (E:=E.rev) (F:=F.rev) e f h
  refine ⟨a,?_⟩
  unfold Net.Free at *
  rwa [J.inside_degree a] at h

theorem splitOld (e : Built E.g) (f : Built F.g) (x y : J.net.V) (h : OpenSide J.net x y) :
    (∃ p : Port E, x=J.i p.x ∧ y=J.i p.y) ∨ (∃ q : Port F, x=J.j q.x ∧ y=J.j q.y) := by
  rcases (J.adj ..).mp h.1 with ⟨u,v,rfl,rfl,s⟩|⟨u,v,rfl,rfl,s⟩
  · obtain ⟨a,c⟩:=openOld J e f u h.2.1
    obtain ⟨b,d⟩:=openOld J e f v h.2.2
    exact .inl ⟨⟨u,v,s,a,b,c,d⟩,rfl,rfl⟩
  · obtain ⟨a,c⟩:=openOld J.swap f e u h.2.1
    obtain ⟨b,d⟩:=openOld J.swap f e v h.2.2
    exact .inr ⟨⟨u,v,s,a,b,c,d⟩,rfl,rfl⟩

theorem openPort (p : Port E) : OpenSide E.g p.x p.y := ⟨p.step,p.fx,p.fy⟩
theorem openEdge (a : E.Free) : OpenSide E.g E.u E.v := ⟨E.adj,a⟩
theorem sepPort (p : Port E) : Apart E.u E.v p.x p.y := ⟨p.ix,p.iy⟩
theorem readFar (p : Port E) (y : F.g.V) :
    read J.net (J.i p.x) (J.i p.y) (J.j y)=run E.g E.u E.v p.x p.y (F.ray y) := by
  have h₁:=(val_comm J.net (J.i p.x) (J.j y)).trans (J.swap.through y p.x)
  have h₂:=(val_comm J.net (J.i p.y) (J.j y)).trans (J.swap.through y p.y)
  have a:=congrArg Prod.fst h₁
  have b:=congrArg Prod.snd h₁
  exact Prod.ext a (Prod.ext b h₂)
#print axioms splitOld

end
end Geodesics.Hex.Paths
