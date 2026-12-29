import Twigs

namespace Geodesics
namespace Device
open Net Sum
set_option autoImplicit false

/-- Attach rooted subgraphs at sites 7 and 9 of the same core. -/
abbrev first (U : Twig) := bridge core U.g 7 U.v
abbrev right (U V : Twig) := bridge (first U) V.g (inl 9) V.v
abbrev three (U V A : Twig) := bridge (right U V) A.g (inl (inl 0)) A.v
abbrev four (U V A B : Twig) := bridge (three U V A) B.g (inl (inl (inl 2))) B.v

theorem right_degree_ok (U V : Twig) : (right U V).Subcubic := by
  apply subcubic_bridge
  · exact subcubic_bridge _ _ _ _ core_deg U.ok (by unfold Net.Free; decide +kernel) U.slot
  · exact V.ok
  · unfold Net.Free
    rw [left_degree]
    decide +kernel
  · exact V.slot

theorem three_degree_ok (U V A : Twig) : (three U V A).Subcubic := by
  apply subcubic_bridge
  · exact right_degree_ok U V
  · exact A.ok
  · unfold Net.Free
    rw [left_degree,left_degree]
    change (core.near 0).length + (if core.D 7 0 = 0 then 1 else 0) +
      (if core.D 9 0 = 0 then 1 else 0) ≤ 2
    decide +kernel
  · exact A.slot

theorem four_degree_ok (U V A B : Twig) : (four U V A B).Subcubic := by
  apply subcubic_bridge
  · exact three_degree_ok U V A
  · exact B.ok
  · unfold Net.Free
    rw [left_degree,left_degree,left_degree]
    change (core.near 2).length + (if core.D 7 2 = 0 then 1 else 0) +
      (if core.D 9 2 = 0 then 1 else 0) + (if core.D 0 2 = 0 then 1 else 0) ≤ 2
    decide +kernel
  · exact B.slot

theorem three_alt (U V A : Twig) (h : U.g.Alternating) (j : V.g.Alternating)
    (k : A.g.Alternating) : (three U V A).Alternating :=
  alternating_bridge _ _ _ _ (alternating_bridge _ _ _ _
    (alternating_bridge _ _ _ _ core_alt h) j) k


theorem first_row (U : Twig) (s : Fin 16) (e : Nat) (x : Int) :
    (first U).row (inl s) e x =
    core.row s e x + core.weight 7 s e x * (x * U.row e x) :=
  row_left core U.g 7 U.v s e x

theorem right_row (U V : Twig) (s : Fin 16) (e : Nat) (x : Int) :
    (right U V).row (inl (inl s)) e x =
    core.row s e x + core.weight 7 s e x * (x * U.row e x) +
                      core.weight 9 s e x * (x * V.row e x) := by
  refine (row_left (first U) V.g (inl 9) V.v (inl s) e x).trans ?_
  rw [first_row U s]
  rfl

theorem three_row (U V A : Twig) (s : Fin 16) (e : Nat) (x : Int) :
    (three U V A).row (inl (inl (inl s))) e x =
    (right U V).row (inl (inl s)) e x + core.weight 0 s e x * (x * A.row e x) :=
  row_left (right U V) A.g (inl (inl 0)) A.v (inl (inl s)) e x

theorem right_total (U V : Twig) (e : Nat) (x : Int) :
    (right U V).total e x = core.total e x + U.g.total e x +
    2*x*core.row 7 e x*U.row e x + V.g.total e x +
    2*x*(core.row 9 e x + core.weight 7 9 e x * (x * U.row e x))*V.row e x := by
  rw [right,total_bridge (first U) V.g,first_row U 9,first,total_bridge core U.g]
  rfl

theorem same_right (U V : Twig) (e : Nat) (x : Int) :
    (right V U).total e x = (right U V).total e x := by
  have algebra (c a b r u v w : Int) :
      c + b + 2*x*r*v + a + 2*x*(r+w*(x*v))*u =
      c + a + 2*x*r*u + b + 2*x*(r+w*(x*u))*v := by grind
  rw [right_total,right_total,core_sym]
  exact algebra ..

theorem delta_zero (U V : Twig) (e : Nat) (x : Int) :
    (right V U).row (inl (inl 0)) e x - (right U V).row (inl (inl 0)) e x =
    x^6 * (2^e - 1) * (U.row e x - V.row e x) := by
  have algebra (a u v t q : Int) :
      a + t*(x*v) + t*q*(x*u) - (a+t*(x*u)+t*q*(x*v)) =
      t*x*(q-1)*(u-v) := by grind
  rw [right_row V U 0,right_row U V 0,core_07,core_09,Int.pow_succ x 5]
  exact algebra ..

theorem delta_two (U V : Twig) (e : Nat) (x : Int) :
    (right V U).row (inl (inl 2)) e x - (right U V).row (inl (inl 2)) e x =
    -(x^6 * (2^e - 1) * (U.row e x - V.row e x)) := by
  have algebra (a u v t q : Int) :
      a + t*q*(x*v) + t*(x*u) - (a+t*q*(x*u)+t*(x*v)) =
      -(t*x*(q-1)*(u-v)) := by grind
  rw [right_row V U 2,right_row U V 2,core_27,core_29,Int.pow_succ x 5]
  exact algebra ..

theorem three_total (U V A : Twig) (e : Nat) (x : Int) :
    (three U V A).total e x = (right U V).total e x + A.g.total e x +
      2*x*(right U V).row (inl (inl 0)) e x*A.row e x :=
  total_bridge (right U V) A.g (inl (inl 0)) A.v e x

theorem three_change (U V A : Twig) (e : Nat) (x : Int) :
    (three V U A).total e x - (three U V A).total e x =
    2 * x^7 * (2^e - 1) * (U.row e x - V.row e x) * A.row e x := by
  have algebra (t q a y z c d b u : Int) (h : y-z=t*(q-1)*(b-u)) :
      c + d + 2*x*y*a - (c + d + 2*x*z*a) = 2*(t*x)*(q-1)*(b-u)*a := by grind
  rw [three_total,three_total,same_right,Int.pow_succ x 6]
  exact algebra _ _ _ _ _ _ _ _ _ (delta_zero U V e x)

theorem four_total (U V A B : Twig) (e : Nat) (x : Int) :
    (four U V A B).total e x = (three U V A).total e x + B.g.total e x +
      2*x*(three U V A).row (inl (inl (inl 2))) e x*B.row e x :=
  total_bridge (three U V A) B.g (inl (inl (inl 2))) B.v e x

theorem four_change (U V A B : Twig) (e : Nat) (x : Int) :
    (four V U A B).total e x - (four U V A B).total e x =
    2 * x^7 * (2^e - 1) * (U.row e x - V.row e x) * (A.row e x - B.row e x) := by
  have algebra (p q c y z w r t u v a b : Int)
      (h1 : p-q=2*(t*x)*(r-1)*(u-v)*a)
      (h2 : y-z = -(t*(r-1)*(u-v))) :
      p+c+2*x*(y+w*(x*a))*b - (q+c+2*x*(z+w*(x*a))*b) =
      2*(t*x)*(r-1)*(u-v)*(a-b) := by grind
  have h := three_change U V A e x
  rw [Int.pow_succ x 6] at h
  rw [four_total,four_total,three_row V U A 2,three_row U V A 2,Int.pow_succ x 6]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ _ h (delta_two U V e x)

def high (n : Nat) : Net := three (Twig.arms n).2 (Twig.arms n).1 Twig.bud
def low (n : Nat) : Net := three (Twig.arms n).1 (Twig.arms n).2 Twig.bud
def length (n : Nat) := 7 + Twig.depth n

theorem regular (n : Nat) : (high n).Subcubic ∧ (low n).Subcubic ∧
    (high n).Alternating ∧ (low n).Alternating := by
  obtain ⟨a,b⟩ := Twig.alt_arms n
  exact ⟨three_degree_ok _ _ _,three_degree_ok _ _ _,
    three_alt _ _ Twig.bud b a dot_alt,three_alt _ _ Twig.bud a b dot_alt⟩

theorem switch_formula (n e : Nat) (x : Int) :
    (high n).total e x - (low n).total e x =
    2 * x^(length n) * Pyrene.gap e (n+1) := by
  rw [high,low,three_change,Twig.bud_row,Int.mul_one,length,Int.pow_add x 7]
  have h := Twig.arms_delta n e x
  have algebra (a b z y c d : Int) (h : z*(a-b)=c*d) :
      2*y*z*(a-b) = 2*(y*d)*c := by grind
  exact algebra _ _ _ _ _ _ h

theorem strict (n : Nat) :
    (∀ e, e < n+1 → ∀ x, (high n).total e x = (low n).total e x) ∧
    (∀ e, n+1 ≤ e → (low n).total e 1 < (high n).total e 1) := by
  constructor
  · intro e he x
    have h := switch_formula n e x
    rw [Pyrene.below _ _ he,Int.mul_zero] at h
    omega
  · intro e he
    have h := switch_formula n e 1
    rw [Int.one_pow,Int.mul_one] at h
    have := Pyrene.positive_gap e (n+1) he
    omega

end Device

def Net.Bipartite (A : Net) := ∃ color : A.V → Bool,
  ∀ t u, u ∈ A.near t → color u ≠ color t

theorem Net.bipartite (G : Net) (h : G.Alternating) (v : G.V) : G.Bipartite := by
  refine ⟨fun u => decide (G.D v u % 2 = 0), ?_⟩
  intro t u e
  have := h v t u e
  simp; omega

theorem Device.bipartite (n : Nat) :
    (Device.high n).Bipartite ∧ (Device.low n).Bipartite := by
  obtain ⟨_,_,a,b⟩ := Device.regular n
  exact ⟨Net.bipartite _ a (Sum.inr (0 : Fin 1)),Net.bipartite _ b (Sum.inr (0 : Fin 1))⟩

end Geodesics
