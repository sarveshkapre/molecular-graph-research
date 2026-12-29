import Projector
namespace Geodesics.Spectral
open Lean.Grind
set_option autoImplicit false
variable {R I : Type} [CommRing R] {G : Net}

/-- A weighted list of eigenvectors with an exact reconstruction formula.
An orthonormal eigenbasis uses b=1. Unnormalized orthogonal vectors may
instead use the reciprocal of each squared norm. -/
structure Frame (G : Net) (r : R) (js : List I) (u : I → G.V → R)
    (b : I → R) : Prop where
  levels : ∀ j∈js, Eigen G r (u j)
  unit : ∀ j∈js, b j * add G.vertices (fun x => u j x*u j x)=1
  rebuild : ∀ v, Eigen G r v → ∀ x,
    add js (fun j => b j * u j x * add G.vertices (fun y => u j y*v y))=v x

def kernel (js : List I) (u : I → G.V → R) (b : I → R) (x y : G.V) : R :=
  add js (fun j => b j*u j x*u j y)

variable {js : List I} {r : R} {u : I → G.V → R} {b : I → R}

theorem project (h : Frame G r js u b) : Projection G r (kernel (G:=G) js u b) := by
  constructor
  · intro x y;apply same;intro i _;grind
  · intro x y
    unfold kernel
    rw [swap (G.near y) js (fun z j => b j*u j x*u j z),←scale]
    apply same;intro j v
    rw [scale (G.near y) _ (u j),h.levels j v y];grind
  · intro v e x
    have first (y : G.V) :
        kernel (G:=G) js u b x y*v y=add js (fun j => b j*u j x*(u j y*v y)) := by
      rw [CommSemiring.mul_comm,kernel,←scale]
      apply same;intro j _;grind
    calc
      _ = add G.vertices (fun y => add js (fun j => b j*u j x*(u j y*v y))) :=
        same (fun y _ => first y)
      _ = _ := by
        rw [swap G.vertices js (fun y j => b j*u j x*(u j y*v y)),←h.rebuild v e x]
        apply same
        intro j _
        exact scale _ _ _

theorem trace (h : Frame G r js u b) :
    add G.vertices (fun x => kernel (G:=G) js u b x x)=add js (fun _ => (1:R)) := by
  unfold kernel
  rw [swap G.vertices js (fun x j => b j*u j x*u j x)]
  apply same;intro j t
  simp only [Semiring.mul_assoc]
  rw [scale,h.unit j t]

/-- The normalized atom weights have total one. The omitted diagonal in
the pair histogram accounts for exactly the sum of squared site weights. -/
theorem accounting (h : Frame G r js u b) (c : R)
    (rank : c*add js (fun _ => (1:R))=1) (eta : G.V → Nat) :
    let w:=fun x => c*kernel (G:=G) js u b x x
    add G.vertices w=1 ∧ 2*obs G eta w (fun _ => 1)+add G.vertices (fun x => w x*w x)=1 := by
  dsimp only
  have t:=scale G.vertices c (fun x => kernel (G:=G) js u b x x)
  rw [trace h,rank] at t
  exact ⟨t,by rw [all_pairs,t,Semiring.one_mul]⟩

/-- The corresponding histogram gives exactly the same value for any
resolving frame at the opposite level, including repeated eigenvalues. -/
theorem opposite {J : Type} {ks : List J} {v : J → G.V → R} {a : J → R} {s : G.V → R}
    (color : Coloring G s) (p : Frame G r js u b) (q : Frame G (-r) ks v a)
    (c : R) (eta : G.V → Nat) (t : Bin → R) :
    obs G eta (fun x => c*kernel (G:=G) js u b x x) t =
    obs G eta (fun x => c*kernel (G:=G) ks v a x x) t := by
  have eq:=paired color (project p) (project q)
  simp only [eq]

end Geodesics.Spectral
