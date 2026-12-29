import LocalRoutes
namespace Geodesics.LocalRoutes
set_option autoImplicit false
noncomputable section
open Net

structure Tile (G : Net) where
  atV : Fin 10 → G.V
  inj : Census.injective atV
  adj : ∀ i j, i∈Naph.G.near j → atV i∈G.near (atV j)

/-- Each ordinary edge is covered by some (not necessarily induced)
edge-preserving copy of two edge-fused hexagons. -/
def Covered (G : Net) : Prop :=
  ∀ x y, x∈G.near y → ∃ (p : Tile G) (i j : Fin 10), p.atV i=x ∧ p.atV j=y

def Link (G : Net) (r : Nat) (x y : G.V) := G.D x y≤r ∧ 2≤G.W x y
variable {G : Net} {B : Type}

def cycle (G : Net) (v : Fin 10 → G.V) : Prop :=
  Link G 4 (v 0) (v 3) ∧
  Link G 4 (v 0) (v 4) ∧
  Link G 4 (v 1) (v 8) ∧
  Link G 4 (v 1) (v 7) ∧
  Link G 4 (v 2) (v 9) ∧
  Link G 4 (v 6) (v 3) ∧
  Link G 4 (v 6) (v 2) ∧
  Link G 4 (v 4) (v 7) ∧
  Link G 4 (v 5) (v 8) ∧
  Link G 4 (v 5) (v 9)

/-- Every such patch, even with all the shortcuts of the ambient graph
available, contains the cycle 0,3,6,2,9,5,8,1,7,4,0 in the auxiliary relation. -/
theorem ten (t : Thin G) (p : Tile G) : cycle G p.atV := by
  have adj:=p.adj
  have ne (i j : Fin 10) (h : i≠j) : p.atV i≠p.atV j := fun e => h (p.inj i j e)
  have h0:=fork t (adj 0 1 (by decide)) (adj 1 2 (by decide)) (adj 2 3 (by decide))
      (adj 0 9 (by decide)) (adj 9 8 (by decide)) (adj 8 3 (by decide))
      (ne 0 2 (by decide)) (ne 1 3 (by decide)) (ne 0 8 (by decide)) (ne 2 8 (by decide))
  have e0:=h0.2 _ (adj 4 3 (by decide)) (ne 2 4 (by decide)) (ne 8 4 (by decide))
  have h1:=fork t (adj 1 0 (by decide)) (adj 0 9 (by decide)) (adj 9 8 (by decide))
      (adj 1 2 (by decide)) (adj 2 3 (by decide)) (adj 3 8 (by decide))
      (ne 1 9 (by decide)) (ne 0 8 (by decide)) (ne 1 3 (by decide)) (ne 9 3 (by decide))
  have e1:=h1.2 _ (adj 7 8 (by decide)) (ne 9 7 (by decide)) (ne 3 7 (by decide))
  have h2:=fork t (adj 2 1 (by decide)) (adj 1 0 (by decide)) (adj 0 9 (by decide))
      (adj 2 3 (by decide)) (adj 3 8 (by decide)) (adj 8 9 (by decide))
      (ne 2 0 (by decide)) (ne 1 9 (by decide)) (ne 2 8 (by decide)) (ne 0 8 (by decide))
  have h6:=fork t (adj 6 5 (by decide)) (adj 5 4 (by decide)) (adj 4 3 (by decide))
      (adj 6 7 (by decide)) (adj 7 8 (by decide)) (adj 8 3 (by decide))
      (ne 6 4 (by decide)) (ne 5 3 (by decide)) (ne 6 8 (by decide)) (ne 4 8 (by decide))
  have e6:=h6.2 _ (adj 2 3 (by decide)) (ne 4 2 (by decide)) (ne 8 2 (by decide))
  have h4:=fork t (adj 4 5 (by decide)) (adj 5 6 (by decide)) (adj 6 7 (by decide))
      (adj 4 3 (by decide)) (adj 3 8 (by decide)) (adj 8 7 (by decide))
      (ne 4 6 (by decide)) (ne 5 7 (by decide)) (ne 4 8 (by decide)) (ne 6 8 (by decide))
  have h5:=fork t (adj 5 4 (by decide)) (adj 4 3 (by decide)) (adj 3 8 (by decide))
      (adj 5 6 (by decide)) (adj 6 7 (by decide)) (adj 7 8 (by decide))
      (ne 5 3 (by decide)) (ne 4 8 (by decide)) (ne 5 7 (by decide)) (ne 3 7 (by decide))
  have e5:=h5.2 _ (adj 9 8 (by decide)) (ne 3 9 (by decide)) (ne 7 9 (by decide))
  have a (x y : G.V) (h : G.D x y=3 ∧ G.W x y=2) : Link G 4 x y := by unfold Link;omega
  have b (x y : G.V) (h : G.D x y=4 ∧ 2≤G.W x y) : Link G 4 x y := by unfold Link;omega
  exact ⟨a _ _ h0.1,
         b _ _ e0,
         a _ _ h1.1,
         b _ _ e1,
         a _ _ h2.1,
         a _ _ h6.1,
         b _ _ e6,
         a _ _ h4.1,
         a _ _ h5.1,
         b _ _ e5⟩

theorem tile_constant (t : Thin G) (p : Tile G) (f : G.V → B)
    (h : ∀ x y, Link G 4 x y → f x=f y) (i j : Fin 10) : f (p.atV i)=f (p.atV j) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩:=ten t p
  have w0:=h _ _ a0
  have w1:=h _ _ a1
  have w2:=h _ _ a2
  have w3:=h _ _ a3
  have w4:=h _ _ a4
  have w5:=h _ _ a5
  have w6:=h _ _ a6
  have w7:=h _ _ a7
  have w8:=h _ _ a8
  have w9:=h _ _ a9
  have z (k : Fin 10) : f (p.atV k)=f (p.atV 0) := by
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
    rcases cases with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> rw [h0] <;> grind
  exact (z i).trans (z j).symm

theorem ordinary (f : G.V → B) (h : ∀ i j, i∈G.near j → f i=f j)
    (s v : G.V) : f s=f v := by
  generalize hz : G.D s v=n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    by_cases e : s=v
    · rw [e]
    obtain ⟨u,uv,hu⟩:=Census.precursor G s v e
    exact (ih (G.D s u) (by omega) u rfl).trans (h u v uv)

/-- Connectivity is expressed by constancy of every vertex coloring
that is constant on the chosen pairs. -/
theorem reach (t : Thin G) (p : Covered G) (f : G.V → B)
    (h : ∀ x y, Link G 4 x y → f x=f y) (x y : G.V) : f x=f y := by
  apply ordinary f _ x y
  intro u v uv
  obtain ⟨a,i,j,rfl,rfl⟩:=p u v uv
  exact tile_constant t a f h i j

end
end Geodesics.LocalRoutes
