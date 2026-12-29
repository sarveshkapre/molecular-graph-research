import Response
namespace Geodesics.Spectral
open Lean.Grind
set_option autoImplicit false
noncomputable section
variable {R : Type} [CommRing R] {G : Net}

/-- The equation for A plus a diagonal potential d. This definition does not
exclude the zero vector. The transformation below is its own inverse. -/
def Shifted (G : Net) (d : G.V → R) (r : R) (v : G.V → R) : Prop :=
  ∀ x, applyA G v x+d x*v x=r*v x

variable {s d v : G.V → R} {r : R}

theorem switch_back (h : Coloring G s) (v : G.V → R) :
    (fun i => s i*(s i*v i))=v := by
  funext i
  rw [←Semiring.mul_assoc,h.unit,Semiring.one_mul]

theorem switch (h : Coloring G s) :
    Shifted G d r v ↔ Shifted G (fun i => -d i) (-r) (fun i => s i*v i) := by
  have forward (a b : G.V → R) (t : R) (w : Shifted G a t b) :
      Shifted G (fun i => -a i) (-t) (fun i => s i*b i) := by
    intro x
    have f : applyA G (fun i => s i*b i) x= -s x*applyA G b x := by
      unfold applyA
      rw [←scale]
      apply same
      intro i u
      rw [h.neg x i u]
    rw [f]
    have q:=w x
    grind
  refine ⟨forward _ _ _,?_⟩
  intro a
  have z:=forward _ _ _ a
  rw [switch_back h,show (fun i => - -d i)=d from funext fun i => by grind,
    show - -r=r by grind] at z
  exact z

/-- The reversed pair (-hi,-lo) has exactly the same difference.
This is an algebraic assertion given two levels, not a floating point
certification of which ordered pair is central. -/
theorem reflected_gap {lo hi : R} {u w : G.V → R} (h : Coloring G s)
    (a : Shifted G d lo u) (b : Shifted G d hi w) :
    Shifted G (fun i => -d i) (-hi) (fun i => s i*w i) ∧
    Shifted G (fun i => -d i) (-lo) (fun i => s i*u i) ∧
    -lo-(-hi)=hi-lo := by
  exact ⟨(switch h).mp b,(switch h).mp a,by grind⟩

/-- Perturb A by two-sided scaling and the diagonal potential by t*k.
Assume the differentiated eigen-equation explicitly. No regularity of
eigenvectors near a degeneracy is assumed. -/
theorem shifted_sensitivity (G : Net) (d s k v dv : G.V → R) (r dr : R)
    (eig : Shifted G d r v)
    (lin : ∀ i, applyA G dv i+d i*dv i+
      (s i*applyA G v i+applyA G (fun j => s j*v j) i+k i*v i)=dr*v i+r*dv i) :
    dr*dot G v v = add G.vertices (fun i => (2*s i*(r-d i)+k i)*(v i*v i)) := by
  have left (a : G.V → R) :
      dot G v (applyA G a)=add G.vertices (fun i => (r-d i)*a i*v i) := by
    rw [self_adjoint]
    apply same;intro i _
    have e:=eig i
    grind
  have eq:=congrArg (dot G v) (funext lin)
  simp only [bilinear,left,stretch] at eq
  have b : dot G v (fun i => s i*applyA G v i)=
      add G.vertices (fun i => s i*(r-d i)*(v i*v i)) := by
    apply same;intro i _
    have e:=eig i
    grind
  rw [b] at eq
  unfold dot at eq
  rw [←scale G.vertices r] at eq
  have c : add G.vertices (fun i => (r-d i)*dv i*v i) +
      add G.vertices (fun i => v i*(d i*dv i)) =
      add G.vertices (fun i => r*(v i*dv i)) := by
    rw [←both];apply same;intro i _;grind
  rw [c] at eq
  have a : add G.vertices (fun i => s i*(r-d i)*(v i*v i))+
      add G.vertices (fun i => (r-d i)*(s i*v i)*v i)+
      add G.vertices (fun i => v i*(k i*v i)) =
      add G.vertices (fun i => (2*s i*(r-d i)+k i)*(v i*v i)) := by
    rw [←both,←both];apply same;intro i _;grind
  unfold dot
  rw [←a]
  grind
end
end Geodesics.Spectral
