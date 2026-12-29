import Orbitals
namespace Geodesics.Spectral
open Lean.Grind
set_option autoImplicit false
noncomputable section
open Classical

variable {R V : Type} [CommRing R] {G : Net}

theorem drop (l : List V) (p : V → Prop) [DecidablePred p] (u : V → R) :
    add (l.filter (fun x => decide (p x))) u = add l (fun x => if p x then u x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x
    · simp [h,cons,ih]
    · simp [h,cons,ih] <;> grind

theorem full (G : Net) (v : G.V → R) (x : G.V) :
    add (G.near x) v=add G.vertices (fun y => if y∈G.near x then v y else 0) := by
  have e : (G.vertices.filter (fun y => decide (y∈G.near x))).Perm (G.near x) := by
    apply (List.perm_ext_iff_of_nodup (G.ok.once.filter _) (G.ok.simple _)).2
    intro y
    simp [G.ok.all y]
  rw [←perm e,drop G.vertices (fun y => y∈G.near x)]

def dot (G : Net) (v w : G.V → R) : R := add G.vertices (fun x => v x*w x)
def applyA (G : Net) (w : G.V → R) (x : G.V) := add (G.near x) w

theorem self_adjoint (G : Net) (v w : G.V → R) :
    dot G v (applyA G w)=dot G w (applyA G v) := by
  unfold dot applyA
  have s:=swap G.vertices G.vertices
    (fun x y => v x * (if y∈G.near x then w y else 0))
  calc
    _ = add G.vertices (fun x => add G.vertices (fun y => v x * (if y∈G.near x then w y else 0))) := by
      apply same;intro x _
      rw [full,scale]
    _ = _ := by
      rw [s]
      apply same;intro y _
      rw [full,←scale]
      apply same;intro x _
      simp only [G.ok.undirected x y]
      split <;> grind

theorem bilinear (G : Net) (v w b : G.V → R) :
    dot G v (fun x => w x+b x)=dot G v w+dot G v b := by
  unfold dot
  simp only [Semiring.left_distrib]
  exact both _ _ _

theorem stretch (G : Net) (c : R) (v w : G.V → R) :
    dot G v (fun x => c*w x)=c * dot G v w := by
  unfold dot
  rw [←scale]
  apply same;intro x _;grind

theorem adjoint_eigen {v : G.V → R} {r : R} (h : Eigen G r v) (w : G.V → R) :
    dot G v (applyA G w)=r * dot G v w := by
  rw [self_adjoint,show applyA G v=(fun x => r*v x) from funext h,stretch]
  have a : dot G w v=dot G v w:=same fun _ _ => CommSemiring.mul_comm _ _
  rw [a]

/-- Exact first-order response for the site scaling
(I+t diag(s)) A (I+t diag(s)). Assumes only the eigen-equation
and its first-order part, with no assertion that a differentiable
eigenbranch exists. The vector v need not have unit length. -/
theorem sensitivity (G : Net) (r dr : R) (v dv s : G.V → R) (e : Eigen G r v)
    (linear : ∀ x, applyA G dv x + (s x*applyA G v x + applyA G (fun y => s y*v y) x) =
                     dr*v x+r*dv x) :
    dr * dot G v v = 2*r * add G.vertices (fun x => s x*(v x*v x)) := by
  have h:=congrArg (dot G v) (funext linear)
  rw [bilinear,bilinear,bilinear,adjoint_eigen e,adjoint_eigen e,stretch,stretch] at h
  have a : dot G v (fun x => s x*applyA G v x)=r*add G.vertices (fun x => s x*(v x*v x)) := by
    unfold dot applyA
    rw [←scale];apply same;intro x _
    change v x*(s x*add (G.near x) v)=_
    rw [e x];grind
  have b : dot G v (fun y => s y*v y)=add G.vertices (fun x => s x*(v x*v x)) := by
    apply same;intro x _;grind
  rw [a,b] at h
  grind

/-- A single-site perturbation isolates that site's squared component. -/
theorem individual (G : Net) (r dr : R) (v dv : G.V → R) (z : G.V) (e : Eigen G r v)
    (linear : let s:=fun x => if x=z then (1:R) else 0
              ∀ x, applyA G dv x + (s x*applyA G v x + applyA G (fun y => s y*v y) x) =
                     dr*v x+r*dv x) :
    dr*dot G v v=2*r*(v z*v z) := by
  let s:=fun x => if x=z then (1:R) else 0
  have a : (G.vertices.filter fun x => decide (x=z)).Perm [z] := by
    apply (List.perm_ext_iff_of_nodup (G.ok.once.filter _) (by simp)).2
    intro x;simp [G.ok.all x]
  have y:=perm a (fun x => v x*v x)
  rw [drop _ (fun x => x=z),cons] at y
  change _ = v z*v z+0 at y
  rw [Semiring.add_zero] at y
  rw [sensitivity G r dr v dv s e linear,←y]
  congr 1
  apply same;intro x _
  unfold s;split <;> grind
end
end Geodesics.Spectral
