import Rounded
import Networks

namespace Geodesics.Sites
set_option autoImplicit false
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

/-- Two tasks on the same displacement and route count. Entries are
signed half-differences in micro-electronvolts. Magnitudes of fitted
contrasts were rounded once to this grid. -/
structure Observation (A : Type) where
  i : A
  j : A
  distance : Nat
  ways : Nat
  orbital : Int
  before : Int
  after : Int
  excitation : Int
  expBefore : Int
  expAfter : Int

def correct (G : Net) (x : Observation G.V) :=
  decide (G.D x.i x.j=x.distance ∧ G.W x.i x.j=x.ways)

theorem from_walks (G : Net) {rows : List (Observation G.V)}
    (h : rows.all (correct G)) (x : Observation G.V) (a : x∈rows) :
    (∀ n, n<x.distance → G.walks x.i x.j n=0) ∧
    G.walks x.i x.j x.distance=x.ways ∧ 0<x.ways := by
  have u:=List.all_eq_true.mp h x a
  unfold correct at u
  simp only [decide_eq_true_eq] at u
  rw [←u.1,←u.2]
  exact G.certified x.i x.j

variable {A : Type}

def old (exc : Bool) (x : Observation A) : Edge :=
  if exc then ⟨0,x.excitation,x.expBefore⟩ else ⟨0,x.orbital,x.before⟩

def plus (exc : Bool) (x : Observation A) : Edge :=
  if exc then ⟨0,x.excitation,x.expAfter⟩ else ⟨0,x.orbital,x.after⟩

def ahead (exc : Bool) (xs : List (Observation A)) :=
  fitted (xs.map (plus exc))+(xs.length:Int)<fitted (xs.map (old exc))

instance (exc : Bool) (xs : List (Observation A)) : Decidable (ahead exc xs) := by
  unfold ahead;infer_instance

noncomputable section
open Classical
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem lower_rounding {es : List Edge} {xs : List R} (h : within es xs) :
    2*(fitted es:R) ≤ 2*rawLoss es xs+(es.length:R) := by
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
      have d:=ties (e.obs:R) (e.pred:R) x
      have k : absolute ((e.pred:R)-x)=absolute (x-(e.pred:R)) := by
        unfold absolute;split <;> split <;> grind
      rw [k] at d
      rw [rawLoss,fitted,Ring.intCast_add,←cast_mag,Ring.intCast_sub,
          List.length_cons,Semiring.natCast_succ]
      grind

theorem compare_losses {xs : List (Observation A)} (exc : Bool)
    (q : ahead exc xs) (v w : List R)
    (h : within (xs.map (old exc)) v) (z : within (xs.map (plus exc)) w) :
    rawLoss (xs.map (plus exc)) w<rawLoss (xs.map (old exc)) v := by
  have a:=lower_rounding h
  have b:=rounding z
  rw [List.length_map] at a b
  unfold ahead at q
  have e:=OrderedRing.pos_intCast_of_pos (R:=R) _
    (show 0<fitted (xs.map (old exc))-(fitted (xs.map (plus exc))+(xs.length:Int)) from by omega)
  simp only [Ring.intCast_add,Ring.intCast_sub,Ring.intCast_natCast] at e
  grind
end
end Geodesics.Sites
