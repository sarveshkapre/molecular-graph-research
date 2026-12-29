import HexFlow

/-! Gluing two finite graphs along a common ordered edge. -/

namespace Geodesics.Hex
open Classical
set_option autoImplicit false
noncomputable section
namespace Edge
variable (E : Edge)
def Inside (t : E.g.V) := t ≠ E.u ∧ t ≠ E.v
def inner := E.g.vertices.filter fun t => decide (E.Inside t)

@[simp] theorem mem_inner (t : E.g.V) : t∈E.inner ↔ E.Inside t := by
  simp [inner,E.g.ok.all]

theorem unique_inner : E.inner.Nodup := List.Pairwise.filter _ E.g.ok.once

theorem reorder : E.g.vertices.Perm (E.u::E.v::E.inner) := by
  apply (List.perm_ext_iff_of_nodup E.g.ok.once ?_).2
  · intro x
    simp only [E.g.ok.all,List.mem_cons,mem_inner,Inside]
    grind
  · simp [List.nodup_cons,mem_inner,Inside,E.ne,E.unique_inner]

theorem size : E.g.vertices.length=E.inner.length+2 := E.reorder.length_eq

def side {T : Type} (i : E.g.V → T) (x y : T) :=
  ∃ u v, x=i u ∧ y=i v ∧ v∈E.g.near u

theorem side_symm {T : Type} (i : E.g.V → T) (x y : T) :
    E.side i x y ↔ E.side i y x := by
  have r (x y : T) : E.side i x y → E.side i y x := by
    rintro ⟨u,v,rfl,rfl,h⟩
    exact ⟨v,u,rfl,rfl,(E.g.ok.undirected _ _).mp h⟩
  exact ⟨r x y,r y x⟩

theorem side_irrefl {T : Type} (i : E.g.V → T) (hi : Census.injective i) (x : T) :
    ¬ E.side i x x := by
  rintro ⟨u,v,rfl,r,h⟩
  obtain rfl:=hi _ _ r
  exact E.g.ok.noLoops _ h
end Edge

structure Join (E F : Edge) where
  b : Bare
  i : E.g.V → b.V
  j : F.g.V → b.V
  ii : Census.injective i
  jj : Census.injective j
  fst : i E.u=j F.u
  snd : i E.v=j F.v
  cover : ∀ z, (∃ x, z=i x) ∨ (∃ y, z=j y)
  common : ∀ x y, i x=j y → (x=E.u ∧ y=F.u) ∨ (x=E.v ∧ y=F.v)
  adj : ∀ x y, y∈b.near x ↔ E.side i x y ∨ F.side j x y

namespace Join
variable {E F : Edge} (J : Join E F)

def swap : Join F E where
  b := J.b
  i := J.j
  j := J.i
  ii := J.jj
  jj := J.ii
  fst := J.fst.symm
  snd := J.snd.symm
  cover z := (J.cover z).symm
  common x y h := by
    rcases J.common y x h.symm with ⟨s,t⟩|⟨s,t⟩
    · exact Or.inl ⟨t,s⟩
    · exact Or.inr ⟨t,s⟩
  adj x y := (J.adj x y).trans or_comm

theorem existsJoin (E F : Edge) : Nonempty (Join E F) := by
  let T := E.g.V ⊕ {z // F.Inside z}
  let f : E.g.V → T := Sum.inl
  let h : F.g.V → T := fun t =>
    if a : F.Inside t then Sum.inr ⟨t,a⟩ else if t=F.u then f E.u else f E.v
  have hi (t : F.g.V) (p : F.Inside t) : h t=Sum.inr ⟨t,p⟩ := dif_pos p
  have ff : Census.injective f := fun _ _ => Sum.inl.inj
  have hu : h F.u=f E.u := by simp [h,Edge.Inside]
  have hv : h F.v=f E.v := by simp [h,Edge.Inside,F.ne.symm]
  have split (x : F.g.V) : x=F.u ∨ x=F.v ∨ F.Inside x := by unfold Edge.Inside;grind
  have both (x : E.g.V) (y : F.g.V) (p : f x=h y) :
      (x=E.u ∧ y=F.u) ∨ (x=E.v ∧ y=F.v) := by
    rcases split y with rfl|rfl|q
    · exact Or.inl ⟨ff _ _ (p.trans hu),rfl⟩
    · exact Or.inr ⟨ff _ _ (p.trans hv),rfl⟩
    · rw [hi _ q] at p
      contradiction
  have hh : Census.injective h := by
    intro x y p
    rcases split x with rfl|rfl|q
    · rcases both _ _ (hu.symm.trans p) with ⟨_,rfl⟩|⟨bad,_⟩
      · rfl
      · exact False.elim (E.ne bad)
    · rcases both _ _ (hv.symm.trans p) with ⟨bad,_⟩|⟨_,rfl⟩
      · exact False.elim (E.ne bad.symm)
      · rfl
    rcases split y with rfl|rfl|r
    · rw [hi _ q,hu] at p;contradiction
    · rw [hi _ q,hv] at p;contradiction
    · rw [hi _ q,hi _ r] at p
      exact congrArg Subtype.val (Sum.inr.inj p)
  let vs := E.g.vertices.map f ++ F.inner.map h
  have simple : vs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Census.nodup_map ff E.g.ok.once,Census.nodup_map hh F.unique_inner,?_⟩
    intro a p b q eq
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp p
    obtain ⟨y,yin,rfl⟩:=List.mem_map.mp q
    have y' := (F.mem_inner _).mp yin
    rcases both x y eq with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact y'.1 rfl
    · exact y'.2 rfl
  have all (z : T) : z∈vs := by
    cases z with
    | inl x => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,E.g.ok.all x,rfl⟩))
    | inr y => exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨y.val,(F.mem_inner _).mpr y.property,hi _ y.property⟩))
  let a := fun x y => E.side f x y ∨ F.side h x y
  let adj := fun x => vs.filter fun y => decide (a x y)
  have spec (x y : T) : y∈adj x ↔ a x y := by simp [adj,all]
  let b : Bare := {
    V := T, vertices := vs, near := adj, once := simple, all := all
    simple := fun _ => List.Pairwise.filter _ simple
    noLoops := fun x p => ((spec _ _).mp p).elim
      (E.side_irrefl _ ff _) (F.side_irrefl _ hh _)
    undirected := fun x y => by
      rw [spec,spec]
      exact or_congr (E.side_symm ..) (F.side_symm ..) }
  refine ⟨b,f,h,ff,hh,hu.symm,hv.symm,?_,both,spec⟩
  intro z
  rcases List.mem_append.mp (all z) with p|p
  · obtain ⟨x,_,eq⟩:=List.mem_map.mp p;exact Or.inl ⟨x,eq.symm⟩
  · obtain ⟨x,_,eq⟩:=List.mem_map.mp p;exact Or.inr ⟨x,eq.symm⟩

def join (E F : Edge) : Join E F := Classical.choice (existsJoin E F)

end Join
end
end Geodesics.Hex
