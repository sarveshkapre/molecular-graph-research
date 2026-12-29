import Iso

/-!
Finite sums and unordered, weighted two-point functions. Generic commutative
ring so the equalities do not depend on machine representations of reals.
-/
namespace Geodesics.Spectral
open Lean.Grind
set_option autoImplicit false
variable {V U R : Type} [CommRing R]

def add (l : List V) (f : V → R) : R :=
  l.foldr (fun x a => f x+a) 0
theorem cons (x : V) (xs : List V) (f : V → R) :
    add (x::xs) f=f x+add xs f := rfl

theorem same {l : List V} {f g : V → R} (h : ∀ v∈l, f v=g v) :
    add l f=add l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons,cons,h x (by simp),ih (fun y t => h y (by simp [t]))]

theorem perm {l v : List V} (h : l.Perm v) (f : V → R) :
    add l f=add v f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [cons,cons,ih]
  | swap x y l => simp only [cons];grind
  | trans _ _ a b => exact a.trans b

theorem move (l : List V) (t : V → U) (f : U → R) :
    add (l.map t) f=add l (fun x => f (t x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,cons,cons,ih]

theorem scale (l : List V) (c : R) (f : V → R) :
    add l (fun x => c*f x)= c*add l f := by
  induction l with
  | nil => exact (Semiring.mul_zero _).symm
  | cons x l ih => rw [cons,cons,ih,Semiring.left_distrib]

theorem both (l : List V) (f g : V → R) :
    add l (fun x => f x+g x) = add l f+add l g := by
  induction l with
  | nil => exact (Semiring.add_zero (0:R)).symm
  | cons x l ih => rw [cons,cons,cons,ih];grind

theorem swap (l : List V) (u : List U) (f : V → U → R) :
    add l (fun x => add u (f x))=add u (fun y => add l (fun x => f x y)) := by
  induction l with
  | nil =>
    change 0=add u (fun _ => (0:R))
    induction u with
    | nil => rfl
    | cons a u ih => rw [cons,←ih,Semiring.add_zero]
  | cons x l ih =>
    rw [cons,ih,←both];rfl

/-- Strictly upper triangular enumeration in the given vertex order. -/
def pairs (f : V → V → R) : List V → R
| [] => 0
| x::xs => add xs (f x) + pairs f xs

theorem reorder {l r : List V} (p : l.Perm r) (f : V → V → R)
    (s : ∀ x y, f x y=f y x) : pairs f l=pairs f r := by
  induction p with
  | nil => rfl
  | cons x h ih => rw [pairs,pairs,perm h,ih]
  | swap x y l => simp only [pairs,cons];rw [s y x];grind
  | trans _ _ a b => exact a.trans b

theorem carry (l : List V) (t : V → U) (f : U → U → R) :
    pairs f (l.map t)=pairs (fun x y => f (t x) (t y)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,pairs,pairs,move,ih]

theorem combine (l : List V) (f g : V → V → R) :
    pairs (fun x y => f x y+g x y) l=pairs f l+pairs g l := by
  induction l with
  | nil => exact (Semiring.add_zero (0:R)).symm
  | cons x xs ih =>
    rw [pairs,pairs,pairs,ih,both xs (f x) (g x)]
    grind

theorem mass (l : List V) (w : V → R) :
    2 * pairs (fun x y => w x*w y) l + add l (fun x => w x*w x)=
    add l w*add l w := by
  induction l with
  | nil => change 2*(0:R)+0=0*0;grind
  | cons x l ih =>
    rw [pairs,scale l (w x) w,cons,cons]
    grind

end Geodesics.Spectral
