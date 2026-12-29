import Bars
/-! Symmetric kernel restricted to paired, oppositely labelled structures.
The result is a linear identity for the contrasts of two fitted functions,
conditional on their stated equations. It does not certify invertibility. -/
namespace Geodesics.Sectors
open Lean.Grind Geodesics.Spectral
set_option autoImplicit false
variable {A R : Type} [CommRing R]

def response (l : List A) (k m a b : A → R) (bias : R) :=
  bias + add l (fun j => k j*a j+m j*b j)

theorem contrast (l : List A) (k m a b : A → R) (bias : R) :
    response l k m a b bias-response l m k a b bias =
    add l (fun j => (k j-m j)*(a j-b j)) := by
  unfold response
  have q : add l (fun j => (k j-m j)*(a j-b j))+
        add l (fun j => m j*a j+k j*b j)= add l (fun j => k j*a j+m j*b j) := by
    rw [←both];apply same;intro j _;grind
  grind

/-- Kernel and nuisance blocks unchanged by reversing *one* orientation,
including the carbon-only spectrum, cancel from this equation. -/
theorem equations (l : List A) (k m w : A → A → R)
    (a b f y y' : A → R) (lam : R)
    (pos : ∀ i, response l (fun j => w i j+k i j) (fun j => w i j+m i j) a b (f i)
          +lam*a i=y i)
    (rev : ∀ i, response l (fun j => w i j+m i j) (fun j => w i j+k i j) a b (f i)
          +lam*b i=y' i) (i : A) :
    add l (fun j => (k i j-m i j)*(a j-b j))+lam*(a i-b i)=y i-y' i := by
  have q:=contrast l (fun j => w i j+k i j) (fun j => w i j+m i j) a b (f i)
  have t : (fun j => (w i j+k i j-(w i j+m i j))*(a j-b j))=
      (fun j => (k i j-m i j)*(a j-b j)) := by
    funext j;grind
  rw [t] at q
  have u:=pos i
  have v:=rev i
  grind
end Geodesics.Sectors
