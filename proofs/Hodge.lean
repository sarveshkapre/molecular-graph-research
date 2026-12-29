import Bars
/-! Complete-graph part of the Hodge projection. Finite ordered sums.
The all-ordered triple sum is six times the unordered triangle sum when
the underlying array is skew with zero diagonal. The ordered pair sum
counts each off-diagonal square twice. -/
namespace Geodesics.Hodge
open Lean.Grind Geodesics.Spectral
set_option autoImplicit false
variable {A R : Type} [CommRing R]

def mass (l : List A) (z : A → A → R) :=
  add l (fun i => add l (fun j => z i j*z i j))

def circuit (z : A → A → R) (i j k : A) := z i j+z j k+z k i

def triple (l : List A) (f : A → A → A → R) :=
  add l (fun i => add l (fun j => add l (f i j)))

def residual (z : A → A → R) (p : A → R) (i j : A) := z i j-p i+p j

def mean (l : List A) (z : A → A → R) (b : R) (i : A) := b*add l (z i)

theorem constant (l : List A) (c : R) :
    add l (fun _ => c)=c*add l (fun _ => (1:R)) := by
  simpa only [Semiring.mul_one] using Spectral.scale l c (fun _ => (1:R))

theorem zero (l : List A) : add l (fun _ => (0:R))=0 := by
  rw [constant];grind

theorem neg (l : List A) (f : A → R) :
    add l (fun i => -f i)= -add l f := by
  rw [show (fun i => -f i)=(fun i => -1*f i) by funext i;grind,Spectral.scale]
  grind

theorem balanced {l : List A} {z : A → A → R} (sk : ∀ i j, z i j= -z j i)
    (diag : ∀ i, z i i=0) {b : R} (inv : b*add l (fun _ => (1:R))=1) (i : A) :
    add l (residual z (mean l z b) i)=0 := by
  have sum : ∀ ls : List A, add ls (fun x => add ls (z x))=0 := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x m h =>
      have a : add m (fun y => z y x)= -add m (z x) := by
        rw [←neg];apply same;intro y _;exact sk y x
      simp only [cons,both,a,h,diag];grind
  have e : add l (mean l z b)=0 := by
    unfold mean
    rw [Spectral.scale,sum];grind
  rw [show residual z (mean l z b) i =
        (fun j => z i j+ -mean l z b i+mean l z b j) by funext j;unfold residual;grind,
       both,both,constant,e]
  unfold mean
  grind

theorem column {l : List A} {z : A → A → R}
    (sk : ∀ i j, z i j= -z j i) (bal : ∀ i, add l (z i)=0) (j : A) :
    add l (fun i => z i j)=0 := by
  have e : add l (fun i => z i j)=add l (fun i => -z j i) := same fun i _ => sk i j
  rw [e,neg,bal];grind

theorem shift (l : List A) (f : A → A → A → R) :
    triple l f=triple l (fun i j k => f j k i) := by
  unfold triple
  rw [swap l l (fun i j => add l (fun k => f j k i))]
  apply same
  intro i _
  exact swap l l (fun j k => f i j k)

theorem distribute (l : List A) (f g : A → A → A → R) :
    triple l (fun i j k => f i j k+g i j k)=triple l f+triple l g := by
  simp only [triple,both]

theorem work {l : List A} {z : A → A → R}
    (sk : ∀ i j, z i j= -z j i) (bal : ∀ i, add l (z i)=0) :
    triple l (fun i j k => circuit z i j k*z i j) =
      add l (fun _ => (1:R))*mass l z := by
  unfold triple mass
  rw [←Spectral.scale]
  apply same;intro i _
  rw [←Spectral.scale]
  apply same;intro j _
  calc
    _ = add l (fun k => z i j*circuit z i j k) := same fun _ _ => CommSemiring.mul_comm _ _
    _ = _ := by
      rw [Spectral.scale]
      unfold circuit
      rw [both,both,constant,bal,column sk bal]
      grind

theorem triangle {l : List A} {z : A → A → R}
    (sk : ∀ i j, z i j= -z j i) (bal : ∀ i, add l (z i)=0) :
    triple l (fun i j k => circuit z i j k*circuit z i j k)=
      3*add l (fun _ => (1:R))*mass l z := by
  let f:=fun i j k => circuit z i j k*z i j
  have e : (fun i j k => circuit z i j k*circuit z i j k)=
      (fun i j k => f i j k+f j k i+f k i j) := by
    funext i j k;unfold f circuit;grind
  rw [e,distribute,distribute,←shift l (fun i j k => f j k i),←shift l f]
  have h : triple l f=_:=work sk bal
  rw [h];grind

theorem orthogonal {l : List A} {z : A → A → R} (p : A → R)
    (sk : ∀ i j, z i j= -z j i) (bal : ∀ i, add l (z i)=0) :
    add l (fun i => add l (fun j => (p i-p j)*z i j))=0 := by
  have first : add l (fun i => add l (fun j => p i*z i j))=0 := by
    simp only [Spectral.scale,bal,Semiring.mul_zero,zero]
  have second : add l (fun i => add l (fun j => -p j*z i j))=0 := by
    rw [swap l l (fun i j => -p j*z i j)]
    simp only [Spectral.scale,column sk bal,Semiring.mul_zero,zero]
  rw [←show add l (fun i => add l (fun j => p i*z i j))+
             add l (fun i => add l (fun j => -p j*z i j))=0 by rw [first,second];grind,
       ←both]
  apply same;intro i _
  rw [←both]
  apply same;intro j _;grind

/-- Exact least-squares identity. In an ordered ring the second term is
a sum of squares, so no additional site scores can improve the fit. -/
theorem pythagoras {l : List A} {z : A → A → R} (p : A → R)
    (sk : ∀ i j, z i j= -z j i) (bal : ∀ i, add l (z i)=0) :
    mass l (residual z p)=mass l z+mass l (fun i j => p i-p j) := by
  have h:=orthogonal p sk bal
  unfold mass residual
  have d : add l (fun i => add l (fun j => (-2)*((p i-p j)*z i j)))=0 := by
    simp only [Spectral.scale,h,Semiring.mul_zero]
  rw [←Semiring.add_zero (_+_),←d,←both,←both]
  apply same;intro i _
  rw [←both,←both]
  apply same;intro j _;grind

/-- Complete-graph formula, with the row mean explicitly constructed. -/
theorem complete {l : List A} {z : A → A → R} (sk : ∀ i j, z i j= -z j i)
    (diag : ∀ i, z i i=0) {b : R} (inv : b*add l (fun _ => (1:R))=1) :
    triple l (fun i j k => circuit z i j k*circuit z i j k)=
      3*add l (fun _ => (1:R))*mass l (residual z (mean l z b)) := by
  have h : ∀ i j, residual z (mean l z b) i j= -residual z (mean l z b) j i := by
    intro i j;unfold residual;have :=sk i j;grind
  have e : circuit z=circuit (residual z (mean l z b)) := by
    funext i j k;unfold circuit residual;grind
  rw [e]
  exact triangle h (balanced sk diag inv)
end Geodesics.Hodge
