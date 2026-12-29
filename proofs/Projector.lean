import Sites

/-!
The spectral data are mathematical inputs. We do not axiomatize an
eigensolver. Exact projection, relabeling and the two sides of the
bipartite spectrum are treated separately from floating-point computation.
-/
namespace Geodesics.Spectral
open Lean.Grind
set_option autoImplicit false

variable {R V : Type} [CommRing R]
variable {G H : Net} {f : G.V → H.V}

def Eigen (G : Net) (r : R) (w : G.V → R) : Prop :=
  ∀ x, add (G.near x) w = r*w x

/-- Symmetric linear operator with image in the r-eigenspace and which
fixes that entire space. No uniqueness or basis choice assumed. -/
structure Projection (G : Net) (r : R) (K : G.V → G.V → R) : Prop where
  sym : ∀ x y, K x y=K y x
  row : ∀ x, Eigen G r (K x)
  act : ∀ w, Eigen G r w → ∀ x, add G.vertices (fun y => K x y*w y)=w x

theorem Rename.onto (m : Rename G H f) (y : H.V) : ∃ x, f x=y := by
  obtain ⟨x,_,t⟩:=List.mem_map.mp (m.verts.mem_iff.mpr (H.ok.all y))
  exact ⟨x,t⟩

theorem Rename.eigen (m : Rename G H f) (r : R) (v : H.V → R) :
    Eigen H r v ↔ Eigen G r (fun x => v (f x)) := by
  constructor
  · intro e x
    rw [← move,perm (m.neighbors x),e (f x)]
  · intro e y
    obtain ⟨x,rfl⟩:=m.onto y
    rw [←perm (m.neighbors x),move]
    exact e x

omit [CommRing R] in
theorem Rename.fill (m : Rename G H f) (w : G.V → R) :
    ∃ v : H.V → R, ∀ x, v (f x)=w x := by
  refine ⟨fun y => w (Classical.choose (m.onto y)),?_⟩
  intro x
  exact congrArg w (m.inj _ x (Classical.choose_spec (m.onto (f x))))

theorem conjugate (m : Rename G H f) (r : R) (K : H.V → H.V → R)
    (pr : Projection H r K) : Projection G r (fun x y => K (f x) (f y)) := by
  refine ⟨fun x y => pr.sym _ _,fun x => (m.eigen r _).mp (pr.row _),?_⟩
  intro v h x
  obtain ⟨u,q⟩:=m.fill v
  have b : Eigen H r u := by
    apply (m.eigen r _).mpr
    rwa [show (fun i => u (f i))=v from funext q]
  have y:=pr.act u b (f x)
  rw [←perm m.verts,move,q] at y
  simp only [q] at y
  exact y

theorem unique {r : R} {K L : G.V → G.V → R}
    (p : Projection G r K) (q : Projection G r L) (x y : G.V) :
    K x y=L x y := by
  calc
    K x y = add G.vertices (fun z => L y z*K x z) := (q.act (K x) (p.row x) y).symm
    _ = add G.vertices (fun z => K x z*L y z) := same fun _ _ => CommSemiring.mul_comm _ _
    _ = L y x := p.act (L y) (q.row y) x
    _ = L x y := q.sym y x

/-- A bipartition expressed by site signs. -/
structure Coloring (G : Net) (s : G.V → R) : Prop where
  unit : ∀ x, s x*s x=1
  neg : ∀ x y, y∈G.near x → s y= -s x

theorem twist {r : R} {v s : G.V → R} (sign : Coloring G s)
    (e : Eigen G r v) : Eigen G (-r) (fun y => s y*v y) := by
  intro x
  have a : add (G.near x) (fun y => s y*v y)=
      add (G.near x) (fun y => -s x*v y) :=
    same fun y h => congrArg (fun t => t*v y) (sign.neg x y h)
  rw [a,scale,e x]
  grind

theorem mirror {r : R} {K : G.V → G.V → R} {s : G.V → R}
    (sign : Coloring G s) (pr : Projection G r K) :
    Projection G (-r) (fun x y => s x * (s y*K x y)) := by
  constructor
  · intro x y;rw [pr.sym x y];grind
  · intro x z
    rw [scale (G.near z) (s x) (fun y => s y*K x y),twist sign (pr.row x) z]
    grind
  · intro w h x
    have u:=twist sign h
    rw [show - -r=r by grind] at u
    calc
      _ = add G.vertices (fun y => s x*(K x y*(s y*w y))) := by
        apply same;intro y _;grind
      _ = _ := by
        rw [scale,pr.act _ u,←Semiring.mul_assoc,sign.unit,Semiring.one_mul]

theorem paired {r : R} {K L : G.V → G.V → R} {s : G.V → R}
    (sign : Coloring G s) (p : Projection G r K) (q : Projection G (-r) L)
    (x : G.V) : K x x=L x x := by
  have eq:=unique (mirror sign p) q x x
  rw [←Semiring.mul_assoc,sign.unit,Semiring.one_mul] at eq
  exact eq

/-- All linear bins of degree- or environment-typed (d,q) are invariant
under relabeling. The common scalar c may be 1 divided by the rank. -/
theorem invariant (m : Rename G H f) {r : R} {K : G.V → G.V → R}
    {L : H.V → H.V → R} (p : Projection G r K) (q : Projection H r L)
    (c : R) (readout : Bin → R) :
    obs G (environment G) (fun x => c*K x x) readout =
    obs H (environment H) (fun x => c*L x x) readout ∧
    obs G (fun x => (G.near x).length) (fun x => c*K x x) readout =
    obs H (fun x => (H.near x).length) (fun x => c*L x x) readout := by
  have e (x : G.V) : c*K x x=c*L (f x) (f x) :=
    congrArg (fun a => c*a) (unique p (conjugate m r L q) x x)
  exact ⟨natural m _ _ _ _ _ m.env e,natural m _ _ _ _ _ m.degree e⟩
end Geodesics.Spectral
