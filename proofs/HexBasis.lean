import HexMinimum
import Lattice
/-! Every allowable integer vector of moment changes is attained by the
hexagon gluings at every large enough distance. A single cutoff works for
ALL vectors of given length. -/
namespace Geodesics.Hex
open FiniteDiff Lattice
set_option autoImplicit false
noncomputable section

theorem Single.flat (d : Nat) : Single d (fun _ => 0) :=
  ⟨Possible.none,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem Single.combine {d : Nat} {g h : Test → Int} (s : Single d g) (p : Single d h) (z : Int) :
    Single d (fun f => g f+z*h f) := by
  refine ⟨s.possible.plus (p.possible.times z),?_,?_⟩
  · intro i q u;rw [s.cells _ _ u,p.cells _ _ u];simp
  · intro i e u;rw [s.moments _ _ u,p.moments _ _ u];simp

theorem Single.compatible {d : Nat} {g : Test → Int} (p : Single d g) (k : Nat)
    (h : g (shell d 0)=0) : Lattice.compatible k (fun e => g (shell d e)) := by
  obtain ⟨G,H,_,_,_,m,_⟩:=p.witness
  have t:=m d 0
  rw [h] at t
  exact necessity G H d _ _ (by omega) (fun e _ => m d e)

theorem joint (k : Nat) :
    ∃ cutoff, ∀ d : Nat, cutoff≤d → ∀ u : Nat → Int, compatible k u →
      ∃ g, Single d g ∧ ∀ e, e≤k → g (shell d e)=u e := by
  induction k with
  | zero =>
    refine ⟨0,fun d _ u a => ⟨_,Single.flat d,?_⟩⟩
    intro e le
    rw [show e=0 by omega,a.1]
  | succ k ih =>
    obtain ⟨t,p⟩:=ih
    obtain ⟨r,b⟩:=arithmeticBasis (k+1) (by omega)
    refine ⟨t+r,?_⟩
    intro d l u a
    obtain ⟨g,s,x⟩:=p d (by omega) u ⟨a.1,fun j hj => a.2 j (by omega)⟩
    obtain ⟨h,q,y⟩:=b d (by omega)
    have m:=s.compatible (k+1) (by rw [x _ (by omega),a.1])
    have w:=Int.dvd_sub (a.2 (k+1) (by omega)) (m.2 (k+1) (by omega))
    rw [← Lattice.subtract,Lattice.leading _ _ (by
      intro i hi; rw [x i (by omega)];omega)] at w
    obtain ⟨z,hz⟩:=w
    refine ⟨_,s.combine q z,?_⟩
    intro e he
    rw [y e he]
    by_cases last : e=k+1
    · subst e
      rw [if_pos rfl,Int.mul_comm z]
      omega
    · rw [if_neg last,x e (by omega)]
      simp

def At (d k : Nat) (u : Nat → Int) :=
  ∃ G H : Net, RegularPatch G ∧ RegularPatch H ∧
    G.vertices.length=H.vertices.length ∧
    (∀ i, G.atDistance i 0=H.atDistance i 0) ∧
    (∀ e, e≤k → G.atDistance d e-H.atDistance d e=u e) ∧
    (∀ i q, i≠d → G.cell i q=H.cell i q)

theorem classification (k : Nat) :
    ∃ cutoff, ∀ d : Nat, cutoff≤d → ∀ u : Nat → Int, compatible k u ↔ At d k u := by
  obtain ⟨c,h⟩:=joint k
  refine ⟨c,?_⟩
  intro d l u
  constructor
  · intro t
    obtain ⟨g,w,a⟩:=h d l u t
    obtain ⟨G,H,x,y,j,r,s⟩:=w.witness
    refine ⟨G,H,x,y,j,?_,fun e he => (r d e).trans (a e he),s⟩
    intro i
    have z:=r i 0
    by_cases h : i=d
    · subst i;rw [a _ (by omega),t.1] at z;omega
    · rw [w.moments _ _ h] at z;omega
  · rintro ⟨G,H,_,_,_,m,a,_⟩
    exact necessity G H d k u (m d) a

#check minimumGap
#check classification
#print axioms classification
end
end Geodesics.Hex
