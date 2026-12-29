import HexPaste

/-! An exact metric formula for gluing along an edge, via first-arrival counts. -/
namespace Geodesics.Hex.Join
open Classical Edge
set_option autoImplicit false
noncomputable section
variable {E F : Edge} (J : Join E F)

def reverse : Join E.rev F.rev where
  b := J.b
  i := J.i
  j := J.j
  ii := J.ii
  jj := J.jj
  fst := J.snd
  snd := J.fst
  cover := J.cover
  common _ _ e := (J.common _ _ e).symm
  adj := J.adj

private theorem rootFrom (s : E.g.V) (h : E.g.D s E.u+1=E.g.D s E.v) :
    ∃ r : J.b.V → Nat × Nat, J.b.Root (J.i s) (fun z => (r z).1) (fun z => (r z).2) ∧
      (∀ x, r (J.i x) = (E.g.D s x,E.g.W s x)) ∧
      (∀ y, r (J.j y) = F.field (E.g.D s E.u) (E.g.W s E.u) (E.g.W s E.v) y) := by
  let g := fun x => (E.g.D s x,E.g.W s x)
  let f := F.field (E.g.D s E.u) (E.g.W s E.u) (E.g.W s E.v)
  let r := J.paste g f
  have a (x) : r (J.i x)=(E.g.D s x,E.g.W s x) := J.paste_i g f x
  have b (y) : r (J.j y)=f y := by
    refine J.paste_j g f ?_ ?_ y
    · exact (F.field_left ..).symm
    · rw [show f F.v = _ from F.field_right _ _ _ (E.lower s h),h]
  have dep (y) : (r (J.j y)).1=E.g.D s E.u+F.g.D F.u y := by rw [b];rfl
  have ext (y : F.g.V) (hy : F.Inside y) :
      E.g.D s E.u < (r (J.j y)).1 := by
    have : F.g.D F.u y≠0 := fun e => hy.1 ((F.g.ok.zero _ _).mp e).symm
    rw [dep];omega
  have casesAll (z : J.b.V) : (∃ x,z=J.i x) ∨ ∃ y,z=J.j y ∧ F.Inside y := by
    rcases J.cover z with hx|⟨y,rfl⟩
    · exact .inl hx
    by_cases u : y=F.u
    · subst y;exact .inl ⟨_,J.fst.symm⟩
    by_cases v : y=F.v
    · subst y;exact .inl ⟨_,J.snd.symm⟩
    exact .inr ⟨y,rfl,u,v⟩
  refine ⟨r,?_,a,b⟩
  constructor
  · intro z
    rcases casesAll z with ⟨x,rfl⟩|⟨y,rfl,hy⟩
    · rw [a]
      exact ⟨fun e => congrArg J.i ((E.g.ok.zero _ _).mp e).symm,
        fun e => (E.g.ok.zero _ _).mpr (J.ii _ _ e).symm⟩
    have := ext y hy
    constructor
    · intro e;omega
    · intro e
      rcases J.common _ _ e.symm with ⟨_,p⟩|⟨_,p⟩
      · exact False.elim (hy.1 p)
      · exact False.elim (hy.2 p)
  · intro x y xy
    rcases (J.adj ..).mp xy with ⟨i,j,rfl,rfl,m⟩|⟨i,j,rfl,rfl,m⟩
    · rw [a,a];exact E.g.ok.lip _ _ _ m
    · rw [b,b];exact F.field_adj _ _ _ _ _ m
  · intro z
    rcases J.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [a];exact E.g.ok.pos _ _
    · rw [b];exact F.field_pos _ _ _ (E.g.ok.pos _ _) _
  · intro z
    unfold incomingAt
    rcases casesAll z with ⟨x,rfl⟩|⟨y,rfl,hy⟩
    · let t := fun z => step (r z).1 (r z).2 (r (J.i x)).1
      have out (z : J.b.V) (hz : z∈J.b.near (J.i x)) (no : z∉(E.g.near x).map J.i) :
          t z=0 := by
        obtain ⟨hx,y,rfl,hy⟩:=J.extra hz no
        have := ext y hy
        unfold t
        rw [a]
        simp only [step]
        split
        · rcases hx with rfl|rfl <;> omega
        · rfl
      rw [bySupport _ _ (J.b.simple _) (Census.nodup_map J.ii (E.g.ok.simple _))
        (J.subset x) t out]
      simp only [t,List.map_map,Function.comp_def,a]
      exact E.g.ok.flow s x
    · have d : initial (r (J.j y)).1=0 := by
        have := ext y hy
        exact if_neg (by omega)
      have perm : (J.b.near (J.j y)).Perm ((F.g.near y).map J.j) := J.swap.inside_near _ hy
      rw [d,Nat.zero_add,(perm.map _).sum_nat]
      simp only [List.map_map,Function.comp_def,b]
      exact F.field_flow _ _ _ _ hy.1 hy.2

theorem root (s : E.g.V) :
    ∃ r : J.b.V → Nat × Nat, J.b.Root (J.i s) (fun z => (r z).1) (fun z => (r z).2) ∧
      (∀ x, r (J.i x) = (E.g.D s x,E.g.W s x)) ∧
      (∀ y, r (J.j y) = cross (E.ray s) (F.ray y)) := by
  rcases E.alt s E.u E.v E.adj with h|h
  · obtain ⟨r,t,a,b⟩ := J.reverse.rootFrom s h.symm
    refine ⟨r,t,a,fun y => ?_⟩
    simp only [cross,ray,E.g.ok.symD E.u s,E.g.ok.symD E.v s,
      E.g.ok.symW E.u s,E.g.ok.symW E.v s,if_neg (show ¬E.g.D s E.u < E.g.D s E.v by omega)]
    exact b y
  · obtain ⟨r,t,a,b⟩ := J.rootFrom s h.symm
    refine ⟨r,t,a,fun y => ?_⟩
    simp only [cross,ray,E.g.ok.symD E.u s,E.g.ok.symD E.v s,
      E.g.ok.symW E.u s,E.g.ok.symW E.v s,if_pos (show E.g.D s E.u < E.g.D s E.v by omega)]
    exact b y

theorem connected : J.b.Connected := by
  obtain ⟨_,h,_,_⟩ := J.root E.u
  exact h.connected

abbrev net := J.b.net J.connected

theorem old (s x : E.g.V) :
    J.net.D (J.i s) (J.i x)=E.g.D s x ∧ J.net.W (J.i s) (J.i x)=E.g.W s x := by
  obtain ⟨r,h,a,_⟩ := J.root s
  have v:=h.correct J.connected (J.i x)
  rw [a] at v
  exact v

theorem through (s : E.g.V) (y : F.g.V) :
    (J.net.D (J.i s) (J.j y),J.net.W (J.i s) (J.j y))=cross (E.ray s) (F.ray y) := by
  obtain ⟨r,h,_,b⟩ := J.root s
  obtain ⟨u,v⟩:=h.correct J.connected (J.j y)
  exact (Prod.ext u v).trans (b y)

#print axioms old
#print axioms through
end
end Geodesics.Hex.Join
