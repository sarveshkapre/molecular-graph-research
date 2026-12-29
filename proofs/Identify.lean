import Tile
namespace Geodesics.LocalRoutes
open Lean.Grind
set_option autoImplicit false

variable {G : Net} {R : Type} [CommRing R]

/-- Two independent fields of site scores. Which field is used depends
on a binary feature of the pair. No chemical model is assumed. -/
def predict (G : Net) (mask : G.V → G.V → Bool) (a b : G.V → R) (i j : G.V) : R :=
  if mask i j then b i-b j else a i-a j

def bit (G : Net) (r : Nat) (i j : G.V) : Bool :=
  decide (G.D i j≤r ∧ 2≤G.W i j)

/-- Uniqueness up to a separate constant for each field. Only ordinary
edges and pairs with multiple geodesics through radius four need
observations. Larger radii or the unrestricted flag work as well. -/
theorem identify (t : Thin G) (p : Covered G) (mask : G.V → G.V → Bool)
    (off : ∀ x y, x∈G.near y → mask x y=false)
    (on : ∀ x y, Link G 4 x y → mask x y=true) (a b c d : G.V → R) :
    (∀ x y, x∈G.near y ∨ Link G 4 x y →
        predict G mask a b x y=predict G mask c d x y) ↔
      (∀ x y, a x-c x=a y-c y) ∧ (∀ x y, b x-d x=b y-d y) := by
  constructor
  · intro h
    constructor
    · apply ordinary (fun i => a i-c i)
      intro x y z
      have q:=h x y (.inl z)
      simp only [predict,off x y z] at q
      grind
    · apply reach t p (fun i => b i-d i)
      intro x y z
      have q:=h x y (.inr z)
      simp only [predict,on x y z] at q
      grind
  · rintro ⟨h,k⟩ x y _
    have u:=h x y
    have v:=k x y
    unfold predict;split <;> grind

theorem four (t : Thin G) (p : Covered G) (r : Nat) (hr : 4≤r)
    (a b c d : G.V → R)
    (same : ∀ x y, x∈G.near y ∨ Link G 4 x y →
       predict G (bit G r) a b x y=predict G (bit G r) c d x y) :
    (∀ x y, a x-c x=a y-c y) ∧ (∀ x y, b x-d x=b y-d y) := by
  apply (identify t p (bit G r) ?_ ?_ a b c d).mp same
  · intro x y h
    simp [bit,(unit h).2]
  · intro x y h
    exact decide_eq_true ⟨Nat.le_trans h.1 hr,h.2⟩

theorem any (t : Thin G) (p : Covered G) (a b c d : G.V → R)
    (same : ∀ x y, x∈G.near y ∨ Link G 4 x y →
       predict G (fun i j => decide (2≤G.W i j)) a b x y =
       predict G (fun i j => decide (2≤G.W i j)) c d x y) :
    (∀ x y, a x-c x=a y-c y) ∧ (∀ x y, b x-d x=b y-d y) := by
  apply (identify t p _ ?_ ?_ a b c d).mp same
  · intro x y h;simp [(unit h).2]
  · exact fun x y h => decide_eq_true h.2

namespace Example
abbrev T := Naph.G
set_option maxHeartbeats 4000000
theorem thin : Thin T := by
  constructor
  · unfold Net.Alternating;decide +kernel
  · decide +kernel
  · decide +kernel

theorem covered : Covered T := by
  exact fun x y _ => ⟨⟨id,fun i j e => e,fun _ _ h => h⟩,x,y,rfl,rfl⟩

def f (x : T.V) : Int := if x=0 ∨ x=3 ∨ x=6 then 1 else 0
def z (_ : T.V) : Int := 0

/-- A nonconstant field is invisible at every radius below four, even
with the complete table available. -/
theorem sharp (r : Nat) (small : r<4) :
    Thin T ∧ Covered T ∧ f 0≠f 1 ∧
    ∀ i j, predict T (bit T r) z f i j=predict T (bit T r) z z i j := by
  refine ⟨thin,covered,by decide,?_⟩
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
end Example
end Geodesics.LocalRoutes
