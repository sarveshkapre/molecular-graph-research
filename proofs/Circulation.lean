import Std

/-!
Exact L1 nonadditivity certificates. A trial lists paths of observation
edges, each counted once. Reversing an edge and negating both its measured
contrast and fitted prediction does not change either absolute loss.
The lower bound takes weight one around each closed walk, zero otherwise.
This is a standard feasible circulation dual. A matching feasible primal
certifies equality. Within a trial, each site's score is shared by all
occurrences. Across trials there is no restriction at all.
-/
namespace Geodesics.Sites
set_option autoImplicit false
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

structure Edge where
  dest : Nat
  obs : Int
  pred : Int

structure Path where
  src : Nat
  steps : List Edge

structure Trial where
  values : List Int
  paths : List Path

/-- All finite checking here uses unbounded integers. -/
structure Result where
  n : Nat
  bound : Int
  cost : Int
  fitted : Int
  deriving DecidableEq

def merge (a b : Result) : Result :=
  ⟨a.n+b.n,a.bound+b.bound,a.cost+b.cost,a.fitted+b.fitted⟩

def mag (i : Int) : Int := i.natAbs

def endpoint (x : Nat) : List Edge → Nat
  | [] => x
  | e::es => endpoint e.dest es

def sumObs : List Edge → Int
  | [] => 0
  | e::es => e.obs+sumObs es

def expense (s : Nat → Int) (x : Nat) : List Edge → Int
  | [] => 0
  | e::es => mag (e.obs-s x+s e.dest)+expense s e.dest es

def fitted : List Edge → Int
  | [] => 0
  | e::es => mag (e.obs-e.pred)+fitted es

def value (s : Nat → Int) (p : Path) : Result :=
  ⟨p.steps.length,if endpoint p.src p.steps=p.src then sumObs p.steps else 0,
     expense s p.src p.steps,fitted p.steps⟩

def sheet (s : Nat → Int) : List Path → Result
  | [] => ⟨0,0,0,0⟩
  | p::ps => merge (value s p) (sheet s ps)

def site (t : Trial) (i : Nat) := t.values[i]?.getD 0

def evaluate (t : Trial) := sheet (site t) t.paths

def tally : List Trial → Result
  | [] => ⟨0,0,0,0⟩
  | t::ts => merge (evaluate t) (tally ts)

noncomputable section
open Classical
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def absolute (x : R) : R := if 0 ≤ x then x else -x

theorem change_sign (z a b : R) :
    absolute (-z-b+a) = absolute (z-a+b) := by
  unfold absolute
  split <;> split <;> grind

theorem cast_mag (x : Int) : absolute (x : R) = (mag x : R) := by
  unfold absolute
  by_cases h : 0≤x
  · rw [if_pos (OrderedRing.nonneg_intCast_of_nonneg x h),
      show mag x=x from by unfold mag;omega]
  · have a : (x:R) ≤ 0 := OrderedRing.nonpos_intCast_of_nonpos x (by omega)
    rw [show mag x= -x from by unfold mag;omega,Ring.intCast_neg]
    split <;> grind

def err (s : Nat → R) (x : Nat) : List Edge → R
  | [] => 0
  | e::es => absolute ((e.obs:R)-s x+s e.dest)+err s e.dest es

def loss (s : Nat → R) : List Path → R
  | [] => 0
  | p::ps => err s p.src p.steps+loss s ps

def total (s : Nat → Nat → R) : List Trial → R
  | [] => 0
  | t::ts => loss (s 0) t.paths+total (fun i => s (i+1)) ts

def attained : List Trial → Nat → Nat → R
  | [],_ => fun _ => 0
  | t::_,0 => fun i => (site t i : R)
  | _::ts,j+1 => attained ts j

theorem ties (gap₁ gap₂ guess : R) :
    absolute (gap₁-gap₂) ≤ absolute (gap₁-guess) + absolute (gap₂-guess) := by
  unfold absolute
  split <;> split <;> split <;> grind

/-- When swapping two marked sites changes only two independent
site terms, taking the paired contrast removes the common term. -/
theorem additive {T : Type} [CommRing T] (a b c d y : T) :
    (y+a+d)-(y+b+c)=(a-c)-(b-d) := by grind

theorem no_cycle (a b c : R) :
    ¬ (0<a-b ∧ 0<b-c ∧ 0<c-a) := by grind

/-- Telescoping along an arbitrary directed walk. -/
theorem segment (s : Nat → R) (x : Nat) (es : List Edge) :
    0 ≤ err s x es ∧
    (sumObs es:R)-s x+s (endpoint x es) ≤ err s x es := by
  induction es generalizing x with
  | nil => rw [err,endpoint,sumObs,Ring.intCast_zero];grind
  | cons e es h =>
    obtain ⟨a,b⟩:=h e.dest
    rw [err,sumObs,endpoint,Ring.intCast_add]
    unfold absolute;split <;> grind

theorem lower (s : Nat → R) (v : Nat → Int) (ps : List Path) :
    ((sheet v ps).bound:R) ≤ loss s ps := by
  induction ps with
  | nil => simp [sheet,loss,Ring.intCast_zero]
  | cons p ps h =>
    have q : ((value v p).bound:R) ≤ err s p.src p.steps := by
      obtain ⟨a,b⟩:=segment s p.src p.steps
      simp only [value]
      split
      · next e => rw [e] at b;grind
      · rw [Ring.intCast_zero];exact a
    simp only [sheet,merge,loss,Ring.intCast_add]
    grind

theorem bridge (s : Nat → Int) (x : Nat) (es : List Edge) :
    err (fun i => (s i:R)) x es=(expense s x es:R) := by
  induction es generalizing x with
  | nil => rw [err,expense,Ring.intCast_zero]
  | cons e es h =>
    rw [err,expense,h,Ring.intCast_add,←cast_mag,Ring.intCast_add,Ring.intCast_sub]

theorem fixed (v : Nat → Int) (ps : List Path) :
    loss (fun i => (v i:R)) ps=((sheet v ps).cost:R) := by
  induction ps with
  | nil => simp [sheet,loss,Ring.intCast_zero]
  | cons p ps h =>
    simp only [loss,sheet,merge,value,bridge,h,Ring.intCast_add]

theorem optimum (ts : List Trial) (s : Nat → Nat → R) :
    ((tally ts).bound:R) ≤ total s ts ∧
    total (attained (R:=R) ts) ts=((tally ts).cost:R) := by
  induction ts generalizing s with
  | nil => simp only [tally,total,Ring.intCast_zero];grind
  | cons t ts ih =>
    obtain ⟨a,b⟩:=ih (fun i => s (i+1))
    have c:=lower (s 0) (site t) t.paths
    have d:=fixed (R:=R) (site t) t.paths
    simp only [total,attained,tally,merge,evaluate,Ring.intCast_add]
    constructor
    · grind
    · rw [d,b]

/-- A strict advantage survives every rounding perturbation up to half
a tick per prediction. The condition below is phrased directly on
absolute losses, so it applies to arbitrary original predictions with
that error budget. -/
theorem margin (ts : List Trial) (s : Nat → Nat → R) (unrounded : R)
    (h : 2*(tally ts).fitted+(tally ts).n<2*(tally ts).bound)
    (e : 2*unrounded ≤ 2*((tally ts).fitted:R)+((tally ts).n:R)) :
    unrounded<total s ts := by
  have a:= (optimum ts s).1
  have b : 0<2*(tally ts).bound-(2*(tally ts).fitted+(tally ts).n) := by omega
  have c:= OrderedRing.pos_intCast_of_pos (R:=R) _ b
  simp only [Ring.intCast_sub,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast] at c
  grind
end
end Geodesics.Sites
