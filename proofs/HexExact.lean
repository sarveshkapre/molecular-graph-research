import HexFactor
import HexFaces

/-!
Unconditional single-shell separation for every positive moment order.
The symbol Mosaic records only the abstract gluing steps. All degree,
bipartition, cycle, matching and histogram conclusions are intrinsic
properties of the graphs.
-/
namespace Geodesics.Hex
open FiniteDiff
set_option autoImplicit false
noncomputable section

theorem sequence (k t : Nat) (a : 0<t) :
    Late (fun d f => test (fun q => isolated q d f) k t) := by
  induction k generalizing t with
  | zero =>
    simpa only [test,stencil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.add_zero,Int.sub_zero] using isolation t a
  | succ k ih =>
    simpa only [test_step] using (ih (t+1) (by omega)).sub (ih t a)

def RegularPatch (G : Net) :=
  Mosaic G ∧ G.Subcubic ∧ G.Bipartite ∧ EveryFace G ∧ Extendible G

theorem Tile.regular (S : Tile) : RegularPatch S.e.g :=
  ⟨S.form,S.form.subcubic,S.e.g.bipartite S.e.alt S.e.u,S.form.faces⟩

theorem exact_hierarchy (k : Nat) (hk : 0<k) :
    0<factor k ∧ factor k%2=1 ∧
    ∃ cutoff, ∀ d : Nat, cutoff≤d →
      ∃ G H : Net, RegularPatch G ∧ RegularPatch H ∧
        G.vertices.length=H.vertices.length ∧ ¬G.Iso H ∧
        (∀ i e, e<k → G.atDistance i e=H.atDistance i e) ∧
        G.atDistance d k-H.atDistance d k=factor k*fac k ∧
        (∀ i q, i≠d → G.cell i q=H.cell i q) := by
  obtain ⟨r,u⟩:=sequence k 1 (by decide)
  refine ⟨factor_pos k hk,factor_odd k hk,r,?_⟩
  intro d hd
  obtain ⟨_,S,T,_,w,z⟩:=u d hd
  have calcM (i e : Nat) (le : e≤k) :
      S.e.g.atDistance i e-T.e.g.atDistance i e=
        (if d=i then factor e else 0)*(if e=k then fac k else 0) := by
    have a:=z (shell i e)
    simp only [score_shell,isolated_eval] at a
    rw [multiply (fun q => (q:Int)^e),powerTest e k 1 le] at a
    exact a
  have top : S.e.g.atDistance d k-T.e.g.atDistance d k=factor k*fac k := by
    simpa using calcM d k (Nat.le_refl k)
  refine ⟨S.e.g,T.e.g,S.regular,T.regular,w.sameSize,?_,?_,top,?_⟩
  · intro iso
    have := invariant_at_distance iso w.sameSize k d
    have pos:=Int.mul_pos (factor_pos k hk) (fac_pos k)
    omega
  · intro i e lt
    have a:=calcM i e (by omega)
    rw [if_neg (show e≠k by omega),Int.mul_zero] at a
    omega
  · intro i q ne
    have a:=z (dot i q)
    simp only [score_dot,isolated_dot d i _ q (Ne.symm ne)] at a
    cases k with
    | zero => omega
    | succ k => rw [constant] at a;omega

#print axioms exact_hierarchy
end
end Geodesics.Hex
