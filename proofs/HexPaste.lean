import HexJoin
namespace Geodesics.Hex
set_option autoImplicit false
noncomputable section
open Classical

theorem bySupport {α : Type} (l r : List α) (hl : l.Nodup) (hr : r.Nodup) (su : r ⊆ l)
    (f : α → Nat) (h : ∀ a∈l, a∉r → f a=0) : (l.map f).sum = (r.map f).sum := by
  let p := fun a => decide (a∈r)
  have g : r.Perm (l.filter p) := by
    apply (List.perm_ext_iff_of_nodup hr (List.Pairwise.filter _ hl)).2
    intro a
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact ⟨fun m => ⟨su m,m⟩, And.right⟩
  rw [(g.map f).sum_nat]
  clear g hl su
  induction l with
  | nil => rfl
  | cons a l ih =>
    specialize ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases m : a∈r
    · rw [List.filter_cons_of_pos (show p a=true by simp [p,m]),List.map_cons,
        List.map_cons,List.sum_cons,List.sum_cons,ih]
    · rw [List.filter_cons_of_neg (show ¬p a=true by simp [p,m]),List.map_cons,
        List.sum_cons,h a (by simp) m,Nat.zero_add,ih]

namespace Join
variable {E F : Edge} (J : Join E F)

theorem extra {x : E.g.V} {z : J.b.V} (h : z∈J.b.near (J.i x))
    (no : z∉(E.g.near x).map J.i) :
    (x=E.u ∨ x=E.v) ∧ ∃ t, z=J.j t ∧ F.Inside t := by
  rcases (J.adj ..).mp h with ⟨a,b,ea,eb,ad⟩|⟨a,b,ea,eb,ad⟩
  · obtain rfl := J.ii _ _ ea
    exact False.elim (no (List.mem_map.mpr ⟨b,ad,eb.symm⟩))
  rcases J.common _ _ ea with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨.inl rfl,b,eb,?_,?_⟩
    · rintro rfl;exact F.g.ok.noLoops _ ad
    · rintro rfl;exact no (List.mem_map.mpr ⟨E.v,E.adj,J.snd.trans eb.symm⟩)
  · refine ⟨.inr rfl,b,eb,?_,?_⟩
    · rintro rfl
      exact no (List.mem_map.mpr ⟨E.u,(E.g.ok.undirected _ _).mp E.adj,J.fst.trans eb.symm⟩)
    · rintro rfl;exact F.g.ok.noLoops _ ad

theorem subset (x : E.g.V) : (E.g.near x).map J.i ⊆ J.b.near (J.i x) := by
  intro z h
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
  exact (J.adj ..).mpr (.inl ⟨x,y,rfl,rfl,m⟩)

theorem inside_near (x : E.g.V) (p : E.Inside x) :
    (J.b.near (J.i x)).Perm ((E.g.near x).map J.i) := by
  apply (List.perm_ext_iff_of_nodup (J.b.simple _) (Census.nodup_map J.ii (E.g.ok.simple _))).2
  intro z
  refine ⟨fun h => ?_,fun h => J.subset _ h⟩
  apply Classical.byContradiction
  intro no
  exact (J.extra h no).1.elim p.1 p.2

theorem listing : J.b.vertices.Perm (E.g.vertices.map J.i ++ F.inner.map J.j) := by
  have nd : (E.g.vertices.map J.i ++ F.inner.map J.j).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Census.nodup_map J.ii E.g.ok.once,Census.nodup_map J.jj F.unique_inner,?_⟩
    intro a p b q eq
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp p
    obtain ⟨y,yin,rfl⟩:=List.mem_map.mp q
    have y' := (F.mem_inner _).mp yin
    rcases J.common x y eq with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact y'.1 rfl
    · exact y'.2 rfl
  apply (List.perm_ext_iff_of_nodup J.b.once nd).2
  intro z
  refine ⟨fun _ => ?_,fun _ => J.b.all z⟩
  rw [List.mem_append]
  rcases J.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact .inl (List.mem_map.mpr ⟨x,E.g.ok.all _,rfl⟩)
  by_cases h : F.Inside y
  · exact .inr (List.mem_map.mpr ⟨y,(F.mem_inner _).mpr h,rfl⟩)
  · apply Or.inl
    by_cases a : y=F.u
    · subst y;exact List.mem_map.mpr ⟨E.u,E.g.ok.all _,J.fst⟩
    · have : y=F.v := by unfold Edge.Inside at h;grind
      subst y;exact List.mem_map.mpr ⟨E.v,E.g.ok.all _,J.snd⟩

theorem size : J.b.vertices.length+2=E.g.vertices.length+F.g.vertices.length := by
  rw [J.listing.length_eq,List.length_append,List.length_map,List.length_map,F.size]
  omega

def paste {T : Type} (a : E.g.V → T) (b : F.g.V → T) (z : J.b.V) : T :=
  if h : ∃ x, z=J.i x then a h.choose
  else b ((J.cover z).resolve_left h).choose

theorem paste_i {T : Type} (a : E.g.V → T) (b : F.g.V → T) (x : E.g.V) :
    J.paste a b (J.i x) = a x := by
  have p : ∃ y, J.i x=J.i y := ⟨x,rfl⟩
  rw [paste,dif_pos p,J.ii _ _ p.choose_spec.symm]

theorem paste_j {T : Type} (a : E.g.V → T) (b : F.g.V → T) (p : a E.u=b F.u)
    (q : a E.v=b F.v) (y : F.g.V) : J.paste a b (J.j y) = b y := by
  by_cases h : ∃ x, J.j y=J.i x
  · obtain ⟨x,e⟩:=h
    rw [e,J.paste_i]
    rcases J.common _ _ e.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    · exact q
  · rw [paste,dif_neg h,J.jj _ _ ((J.cover _).resolve_left h).choose_spec.symm]
end Join
end
end Geodesics.Hex
