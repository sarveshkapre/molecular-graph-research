import Four
namespace Geodesics.LocalRoutes
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
variable {G : Net} {s a b c : G.V} {m n : Nat}

/-- At most n edges of the radius-four auxiliary graph. -/
inductive Travel (G : Net) (s : G.V) : G.V → Nat → Prop
  | refl : Travel G s s 0
  | extend {x y : G.V} {k : Nat} : Travel G s x k → Link G 4 x y → Travel G s y (k+1)
  | wait {x : G.V} {k : Nat} : Travel G s x k → Travel G s x (k+1)

theorem back (h : Link G 4 a b) : Link G 4 b a := by
  unfold Link;rw [G.ok.symD b a,G.ok.symW b a];exact h

theorem concat (l : Travel G a b m) (r : Travel G b c n) : Travel G a c (m+n) := by
  induction r with
  | refl => exact l
  | extend _ e h => exact h.extend e
  | wait _ h => exact h.wait

theorem reverse (l : Travel G a b n) : Travel G b a n := by
  induction l with
  | refl => exact .refl
  | extend _ e h =>
    rw [Nat.add_comm]
    exact concat (Travel.refl.extend (back e)) h
  | wait _ h => exact h.wait

theorem pad (l : Travel G a b m) (h : m≤n) : Travel G a b n := by
  induction h with
  | refl => exact l
  | step _ h => exact h.wait

def next (k : Fin 10) : Fin 10 := ([3,7,9,6,0,8,2,4,1,5] : List (Fin 10))[k.val]!
def advance (k : Fin 10) : Nat → Fin 10
  | 0 => k
  | n+1 => next (advance k n)

theorem tile_bound (t : Thin G) (p : Tile G) (i j : Fin 10) :
    Travel G (p.atV i) (p.atV j) 5 := by
  have one (k : Fin 10) : Link G 4 (p.atV k) (p.atV (next k)) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩:=ten t p
    have cases : k=0 ∨ k=3 ∨ k=6 ∨ k=2 ∨ k=9 ∨ k=5 ∨ k=8 ∨ k=1 ∨ k=7 ∨ k=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a0
    · exact back a5
    · exact a6
    · exact a4
    · exact back a9
    · exact a8
    · exact back a2
    · exact a3
    · exact back a7
    · exact back a1
  have many (k : Fin 10) (n : Nat) : Travel G (p.atV k) (p.atV (advance k n)) n := by
    induction n with
    | zero => exact .refl
    | succ n h => exact h.extend (one _)
  have half : ∀ x y : Fin 10, ∃ m : Fin 6, advance x m.val=y ∨ advance y m.val=x := by decide +kernel
  obtain ⟨m,h|h⟩:=half i j
  · have q:=many i m.val;rw [h] at q;exact pad q (by omega)
  · have q:=many j m.val;rw [h] at q;exact pad (reverse q) (by omega)

theorem stretch (t : Thin G) (p : Covered G) (x y : G.V) :
    Travel G x y (5*G.D x y) := by
  generalize e : G.D x y=n
  induction n generalizing y with
  | zero =>
    rw [←(G.ok.zero _ _).mp e,Nat.mul_zero];exact .refl
  | succ n ih =>
    obtain ⟨u,h,d⟩:=down e
    obtain ⟨patch,i,j,ei,ej⟩:=p u y h
    have q:=tile_bound t patch i j
    rw [ei,ej] at q
    rw [Nat.mul_succ]
    exact concat (ih u d) q

/-- Converse distance bound, using the one-edge Lipschitz inequality
of the original shortest-path table. -/
theorem tri (s a b : G.V) : G.D s b≤G.D s a+G.D a b := by
  generalize e : G.D a b=n
  induction n generalizing b with
  | zero => rw [←(G.ok.zero _ _).mp e];omega
  | succ n ih =>
    obtain ⟨v,k,d⟩:=down e
    have q:=ih v d
    have u:=G.ok.lip s b v k
    omega

theorem converse {x y : G.V} (p : Travel G x y n) : G.D x y≤4*n := by
  induction p with
  | refl => rw [G.selfD];omega
  | @extend a b k _ h ih =>
    have q:=tri (G:=G) x a b
    have u:=h.1
    omega
  | wait _ ih => omega

def witness (k : Naph.G.V) : Nat := ([1,4,2,0,2,4,1,3,5,3] : List Nat)[k.val]!

theorem sharp_stretch : Naph.G.D 3 8=1 ∧ Travel Naph.G 3 8 5 ∧
    ∀ m, Travel Naph.G 3 8 m → 5≤m := by
  have q : ∀ i j, Naph.G.D i j≤4 ∧ 2≤Naph.G.W i j → witness j≤witness i+1 := by decide +kernel
  have d (v : Naph.G.V) (m : Nat) (h : Travel Naph.G 3 v m) : witness v≤m := by
    induction h with
    | refl => decide +kernel
    | extend _ h ih => exact Nat.le_trans (q _ _ h) (Nat.add_le_add_right ih 1)
    | wait _ ih => omega
  refine ⟨by decide,stretch Example.thin Example.covered 3 8,fun m p => ?_⟩
  exact d 8 m p

end
end Geodesics.LocalRoutes
