import Honey
namespace Geodesics.Honey
open Geodesics.LocalRoutes
set_option autoImplicit false
noncomputable section

variable {G : Net}
def color (p : Chart G) (s t : Ax) (x : G.V) : Int :=
  (p.u x s+p.u x t)%2

theorem unchanged (p : Chart G) (s t : Ax) (x y : G.V) (h : Link G 3 x y) :
    color p s t x=color p s t y := by
  obtain ⟨d,w⟩:=h
  have e : G.D x y=3 := by
    have z : G.D x y≠0:=by
      intro u;have a:=(G.ok.zero _ _).mp u
      subst y;rw [G.selfW] at w;omega
    have one : G.D x y≠1:=fun v => by have := first_unit v;omega
    have two : G.D x y≠2:=fun v => by have := unique p v;omega
    omega
  obtain ⟨a,b,m,n,i,j,f⟩:=pair_pred (n:=2) e (fun _ e => unique p e) w
  obtain ⟨_,_,_,q⟩:=route p e m i
  obtain ⟨_,_,_,r⟩:=route p e n j
  have z:=(forked q r f m n).2.2
  have step' (k : Ax) : p.u y k=p.u x k+1 ∨ p.u y k=p.u x k-1 := by
    rw [q.2.2.2 k]
    rcases z k with b|b <;> rw [b] <;> unfold sign <;> split <;> omega
  have j1:=step' s
  have j2:=step' t
  unfold color;omega

/-- Every original edge is cut by one of the three parity colorings. -/
theorem separates (p : Chart G) (x y : G.V) (u : x∈G.near y) :
    ∃ s t, color p s t x≠color p s t y := by
  obtain ⟨_,s,h⟩:=p.edge x y u
  have : ∀ i : Ax, ∃ j : Ax, j≠i:=by decide
  obtain ⟨t,a⟩:=this s
  refine ⟨s,t,?_⟩
  unfold color
  rw [h s,h t]
  rw [show step s s=1 by simp [step],show step s t=0 by simp [step,a]]
  cases b:p.side x <;> simp [sign] <;> omega

/-- The four-hop cutoff is necessary AND sufficient on every
edge-covered graph locally immersed in the honeycomb with a nonempty edge set. No
assumptions on the shape of the finite region or holes. -/
theorem threshold (p : Chart G) (cover : Covered G)
    (nonempty : ∃ x y, x∈G.near y) (r : Nat) :
    (∀ f : G.V → Int, (∀ x y, Link G r x y → f x=f y) → ∀ x y, f x=f y) ↔ 4≤r := by
  constructor
  · intro h
    obtain ⟨x,y,e⟩:=nonempty
    obtain ⟨s,t,q⟩:=separates p x y e
    apply Classical.byContradiction; intro small
    exact q (h (color p s t) (fun a b k =>
        unchanged p s t a b ⟨Nat.le_trans k.1 (by omega),k.2⟩) x y)
  · intro h f k
    exact reach (thin p) cover f (fun a b m => k a b ⟨Nat.le_trans m.1 h,m.2⟩)

theorem identifiability (p : Chart G) (cover : Covered G)
    (nonempty : ∃ x y, x∈G.near y) (r : Nat) :
    (∀ a b c d : G.V → Int,
      (∀ x y, predict G (bit G r) a b x y=predict G (bit G r) c d x y) →
      (∀ x y, a x-c x=a y-c y) ∧ (∀ x y, b x-d x=b y-d y)) ↔ 4≤r := by
  constructor
  · intro h
    apply (threshold p cover nonempty r).mp
    intro f eq x y
    let z : G.V → Int := fun _ => 0
    have k : ∀ i j, predict G (bit G r) z f i j=predict G (bit G r) z z i j := by
      intro i j
      unfold predict z bit
      split
      · next a => rw [eq i j (show G.D i j≤r ∧ 2≤G.W i j from of_decide_eq_true a)];omega
      · rfl
    have e:=(h _ _ _ _ k).2 x y
    simp [z] at e
    exact e
  · intro t a b c d same
    exact four (thin p) cover r t a b c d (fun x y _ => same x y)
end
end Geodesics.Honey
