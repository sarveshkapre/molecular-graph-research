import HexRoute
/-! One cell, in both orientations. Any two valid readings give a legal cross pair. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

def r1 : Ray := (1,1,2,1)
def r2 : Ray := (2,1,3,2)
def r3 : Ray := (3,2,2,1)
def r4 : Ray := (2,1,1,1)
def T := transf r1 r2
def S := transf r2 r3
def A := T ∘ reflect

theorem stepT {x : Ray} (p : Live x) : Live (T x) := by
  obtain ⟨h,a,b,n,rfl|rfl⟩:=p
  · rw [show T (beam h a b)=beam (h+1) a a from projTurn ..]
    exact n.turn.live
  · rw [show T (reflect (beam h a b))=beam (h+2) b (a+b) from projOtherTurn _ _ _ n.ord.2]
    exact n.away.live

theorem stepS {x : Ray} (p : Live x) : Live (S x) := by
  obtain ⟨h,a,b,n,rfl|rfl⟩:=p
  · rw [show S (beam h a b)=beam (h+2) a (a+b) from projLine _ _ _ n.ord.2]
    exact n.straight.live
  · rw [show S (reflect (beam h a b))=reflect (beam (h+2) a (a+b)) from projOther _ _ _ n.ord.2]
    exact n.straight.live.flip

theorem turnDual : Dual T T := by
  refine ⟨stepT,stepT,?_⟩
  intro x y p q
  obtain ⟨h,a,t,u,rfl|rfl⟩:=p.caseOf <;> obtain ⟨d,b,r,v,rfl|rfl⟩:=q.caseOf <;>
    simp [T,transf,r1,r2,beam,reflect,cross,extend,show ¬h+1<h by omega,
      show ¬d+1<d by omega] <;> grind

theorem straightDual : Dual S S := by
  refine ⟨stepS,stepS,?_⟩
  intro x y p q
  obtain ⟨h,a,t,u,rfl|rfl⟩:=p.caseOf <;> obtain ⟨d,b,r,v,rfl|rfl⟩:=q.caseOf <;>
    simp [S,transf,r2,r3,beam,reflect,cross,extend,Nat.mul_two,Nat.add_assoc,show ¬h+1<h by omega,
      show ¬d+1<d by omega] <;> grind

theorem beam_meet {h a b : Nat} (s : State h a b) (t : Ray) (q : Live t) :
    Allowed (cross (beam h a b) t) := by
  induction s generalizing t with
  | base =>
    have e : cross (beam 0 1 1) t=(t.1,t.2.1) := by simp [beam,cross,extend]
    rw [e];exact q.see
  | @straight h a b s ih =>
    rw [←show S (beam h a b)=beam (h+2) a (a+b) from projLine _ _ _ s.ord.2,
      straightDual.dual s.live q]
    exact ih _ (stepS q)
  | @turn h a b s ih =>
    rw [←show T (beam h a b)=beam (h+1) a a from projTurn ..,turnDual.dual s.live q]
    exact ih _ (stepT q)
  | @away h a b s ih =>
    rw [←show T (reflect (beam h a b))=beam (h+2) b (a+b) from projOtherTurn _ _ _ s.ord.2,
      turnDual.dual s.live.flip q,Dual.flip.dual s.live (stepT q)]
    exact ih _ (stepT q).flip

theorem meet {x y : Ray} (p : Live x) (q : Live y) : Allowed (cross x y) := by
  obtain ⟨h,a,b,u,rfl|rfl⟩:=p
  · exact beam_meet u y q
  · rw [Dual.flip.dual u.live q];exact beam_meet u _ q.flip
#print axioms meet

end
end Geodesics.Hex.Paths
