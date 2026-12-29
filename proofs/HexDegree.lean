import HexMetric
namespace Geodesics.Hex
open Classical
set_option autoImplicit false
noncomputable section

def Edge.Free (E : Edge) := E.g.Free E.u ∧ E.g.Free E.v

namespace Join
variable {E F : Edge} (J : Join E F)

theorem alt : J.net.Alternating := by
  apply coloring _ (J.net.D (J.i E.u))
  intro x y h
  rcases (J.adj ..).mp h with ⟨u,v,rfl,rfl,a⟩|⟨u,v,rfl,rfl,a⟩
  · rw [(J.old ..).1,(J.old ..).1]
    exact E.alt E.u u v a
  · have p (z : F.g.V) : J.net.D (J.j F.u) (J.j z)=F.g.D F.u z := (J.swap.old ..).1
    rw [J.fst,p,p]
    exact F.alt F.u u v a

theorem inside_degree {x : E.g.V} (hx : E.Inside x) :
    (J.net.near (J.i x)).length=(E.g.near x).length :=
  (J.inside_near x hx).length_eq.trans (List.length_map ..)

private theorem first_degree :
    (J.net.near (J.i E.u)).length+1 ≤ (E.g.near E.u).length+(F.g.near F.u).length := by
  let r := (F.g.near F.u).filter (fun y => decide (y≠F.v))
  have small : r.length < (F.g.near F.u).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨F.v,F.adj,by simp⟩
  have incl : (J.b.near (J.i E.u)) ⊆ ((E.g.near E.u).map J.i ++ r.map J.j) := by
    intro z h
    rw [List.mem_append]
    by_cases a : z∈(E.g.near E.u).map J.i
    · exact .inl a
    obtain ⟨_,y,rfl,hy⟩:=J.extra h a
    apply Or.inr
    refine List.mem_map.mpr ⟨y,?_,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true hy.2⟩
    rcases (J.adj ..).mp h with ⟨u,v,p,q,w⟩|⟨u,v,p,q,w⟩
    · obtain rfl:=J.ii _ _ p
      exact False.elim (a (List.mem_map.mpr ⟨v,w,q.symm⟩))
    · obtain rfl:=J.jj _ _ (J.fst.symm.trans p)
      obtain rfl:=J.jj _ _ q
      exact w
  have sz:=(J.b.simple _).length_le_of_subset incl
  rw [List.length_append,List.length_map,List.length_map] at sz
  change (J.b.near (J.i E.u)).length+1 ≤ _
  omega

theorem subcubic (c : E.g.Subcubic) (d : F.g.Subcubic) (u : E.Free) (v : F.Free) :
    J.net.Subcubic := by
  intro z
  rcases J.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
  · by_cases a : x=E.u
    · subst x
      exact Nat.le_of_succ_le_succ (Nat.le_trans J.first_degree (Nat.add_le_add u.1 v.1))
    by_cases b : x=E.v
    · subst x
      exact Nat.le_of_succ_le_succ (Nat.le_trans J.reverse.first_degree (Nat.add_le_add u.2 v.2))
    rw [J.inside_degree ⟨a,b⟩]
    exact c x
  · by_cases a : y=F.u
    · subst y
      rw [← J.fst]
      exact Nat.le_of_succ_le_succ (Nat.le_trans J.first_degree (Nat.add_le_add u.1 v.1))
    by_cases b : y=F.v
    · subst y
      rw [← J.snd]
      exact Nat.le_of_succ_le_succ (Nat.le_trans J.reverse.first_degree (Nat.add_le_add u.2 v.2))
    have z : (J.net.near (J.j y)).length=(F.g.near y).length := J.swap.inside_degree ⟨a,b⟩
    rw [z];exact d y

theorem keep {x : E.g.V} (h : E.Inside x) (f : E.g.Free x) : J.net.Free (J.i x) := by
  unfold Net.Free
  rw [J.inside_degree h]
  exact f

theorem edge (x y : E.g.V) (h : y∈E.g.near x) : J.i y ∈ J.net.near (J.i x) :=
  J.subset x (List.mem_map.mpr ⟨y,h,rfl⟩)

def keepEdge (x y : E.g.V) (h : y∈E.g.near x) : Edge :=
  ⟨J.net,J.i x,J.i y,J.edge x y h,J.alt⟩

theorem separate {x : E.g.V} {y : F.g.V} (hx : E.Inside x) : J.i x≠J.j y := by
  intro e
  rcases J.common _ _ e with ⟨e,_⟩|⟨e,_⟩
  · exact hx.1 e
  · exact hx.2 e

end Join
end
end Geodesics.Hex
