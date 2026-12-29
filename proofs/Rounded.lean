import Circulation
namespace Geodesics.Sites
set_option autoImplicit false
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

def flatten (ts : List Trial) := ts.flatMap fun t => t.paths.flatMap Path.steps

theorem cat (es fs : List Edge) :
    fitted (es++fs)=fitted es+fitted fs := by
  induction es with
  | nil => simp [fitted]
  | cons e es h => simp only [List.cons_append,fitted,h,Int.add_assoc]

theorem path_sum (s : Nat → Int) (ps : List Path) :
    let xs:=ps.flatMap Path.steps
    fitted xs=(sheet s ps).fitted ∧ xs.length=(sheet s ps).n := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps h =>
    obtain ⟨a,b⟩:=h
    simp only [List.flatMap_cons,cat,List.length_append,merge,sheet,value,a,b,and_self]

theorem flatten_sum (ts : List Trial) :
    fitted (flatten ts)=(tally ts).fitted ∧ (flatten ts).length=(tally ts).n := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts h =>
    obtain ⟨a,b⟩:=path_sum (site t) t.paths
    rw [show flatten (t::ts)=t.paths.flatMap Path.steps++flatten ts by rfl]
    simp only [cat,List.length_append,tally,evaluate,merge,a,b,h,and_self]

noncomputable section
open Classical
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A list of arbitrary predictions within half a tick of the
stored predictions. Length mismatch is rejected. -/
def within : List Edge → List R → Prop
  | [],[] => True
  | e::es,x::xs => 2*absolute (x-(e.pred:R))≤1 ∧ within es xs
  | _,_ => False

def rawLoss : List Edge → List R → R
  | e::es,x::xs => absolute ((e.obs:R)-x)+rawLoss es xs
  | _,_ => 0

theorem rounding {es : List Edge} {xs : List R} (h : within es xs) :
    2*rawLoss es xs ≤ 2*(fitted es:R)+(es.length:R) := by
  induction es generalizing xs with
  | nil =>
    cases xs with
    | nil => simp only [rawLoss,fitted,Ring.intCast_zero,List.length_nil,Semiring.natCast_zero];grind
    | cons => contradiction
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,b⟩:=h
      have c:=ih b
      have d:=ties (e.obs:R) x (e.pred:R)
      rw [rawLoss,fitted,Ring.intCast_add,←cast_mag,Ring.intCast_sub,
          List.length_cons,Semiring.natCast_succ]
      grind

theorem robust (ts : List Trial) (s : Nat → Nat → R) (xs : List R)
    (h : 2*(tally ts).fitted+(tally ts).n<2*(tally ts).bound)
    (m : within (flatten ts) xs) : rawLoss (flatten ts) xs < total s ts := by
  apply margin ts s _ h
  have r:=rounding m
  rw [(flatten_sum ts).1,(flatten_sum ts).2] at r
  exact r
end
end Geodesics.Sites
