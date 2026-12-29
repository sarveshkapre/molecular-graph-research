import HexHierarchy
import HexLocal
/-! Every edge of a mosaic is in a six-cycle and a perfect matching. -/
namespace Geodesics.Hex
set_option autoImplicit false
noncomputable section

namespace Join
variable {E F : Edge} (J : Join E F)

theorem circle (x y : E.g.V) (h : y∈E.g.near x) (f : EveryFace E.g) :
    ∃ a b c d, Circuit J.net (J.i x) (J.i y) a b c d := by
  obtain ⟨a,b,c,d,k,_,p,q,r,s,t⟩:=f x y h
  have inj : Function.Injective J.i := fun {_ _} h => J.ii _ _ h
  exact ⟨J.i a,J.i b,J.i c,J.i d,List.Pairwise.map J.i (fun _ _ ne e => ne (inj e)) k,J.edge _ _ h,J.edge _ _ p,
    J.edge _ _ q,J.edge _ _ r,J.edge _ _ s,J.edge _ _ t⟩

theorem liftFaces (a : EveryFace E.g) (b : EveryFace F.g) : EveryFace J.net := by
  intro x y m
  rcases (J.adj ..).mp m with ⟨u,v,rfl,rfl,h⟩ | ⟨u,v,rfl,rfl,h⟩
  · exact J.circle u v h a
  · exact J.swap.circle u v h b

theorem onRight {T : Type} (a : E.g.V → T) (b : F.g.V → T)
    {y : F.g.V} (h : F.Inside y) : J.paste a b (J.j y)=b y := by
  have no : ¬ ∃ x, J.j y=J.i x := by
    rintro ⟨x,e⟩
    exact J.swap.separate h e
  rw [paste,dif_neg no,J.jj _ _ ((J.cover _).resolve_left no).choose_spec.symm]

theorem liftMate (x y : E.g.V) (h : y∈E.g.near x) (a : Extendible E.g)
    (b : Extendible F.g) : ∃ m, Mate J.net m ∧ m (J.i x)=J.i y := by
  obtain ⟨f,k,p⟩:=a x y h
  obtain ⟨g,l,q⟩:=b F.u F.v F.adj
  have q' : g F.v=F.u := by rw [←q,(l _).2]
  let m : J.net.V → J.net.V := J.paste (J.i ∘ f) (J.j ∘ g)
  have left (u : E.g.V) : m (J.i u)=J.i (f u) := J.paste_i _ _ u
  have right (v : F.g.V) (t : F.Inside v) : m (J.j v)=J.j (g v) := J.onRight _ _ t
  have part (u : E.g.V) : m (J.i u)∈J.net.near (J.i u) ∧ m (m (J.i u))=J.i u := by
    rw [left,left,(k u).2]
    exact ⟨J.edge u _ (k u).1,rfl⟩
  refine ⟨m,?_,?_⟩
  · intro z
    rcases J.cover z with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact part u
    by_cases s : v=F.u
    · rw [s,←J.fst];exact part E.u
    by_cases t : v=F.v
    · rw [t,←J.snd];exact part E.v
    have w : F.Inside (g v) := by
      constructor
      · intro e
        have a:=(l v).2
        rw [e,q] at a;exact t a.symm
      · intro e
        have a:=(l v).2
        rw [e,q'] at a;exact s a.symm
    rw [right _ ⟨s,t⟩,right _ w,(l v).2]
    exact ⟨J.swap.edge v _ (l v).1,rfl⟩
  · rw [left,p]

theorem liftCover (a : Extendible E.g) (b : Extendible F.g) : Extendible J.net := by
  intro x y m
  rcases (J.adj ..).mp m with ⟨u,v,rfl,rfl,h⟩ | ⟨u,v,rfl,rfl,h⟩
  · exact J.liftMate u v h a b
  · exact J.swap.liftMate u v h b a
end Join

theorem Mosaic.faces {G : Net} (h : Mosaic G) : EveryFace G ∧ Extendible G := by
  induction h with
  | first => exact certA
  | second => exact certB
  | third => exact certE
  | fourth => exact certF
  | unit => exact certSix
  | fuse J _ _ _ _ a b => exact ⟨J.liftFaces a.1 b.1,J.liftCover a.2 b.2⟩
#print axioms Mosaic.faces
end
end Geodesics.Hex
