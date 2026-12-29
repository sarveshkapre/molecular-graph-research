import Ports

namespace Geodesics
open Net Sum
set_option autoImplicit false

theorem Net.free_next (G H : Net) (u v : G.V) (w : H.V)
    (h : G.Free v) (ne : u ≠ v) : (bridge G H u w).Free (inl v) := by
  have nz : G.D u v ≠ 0 := fun h => ne ((G.ok.zero _ _).1 h)
  unfold Net.Free
  rw [left_degree,if_neg nz,Nat.add_zero]
  exact h

theorem Twig.size_stem (T : Twig) : T.stem.g.vertices.length = 1 + T.g.vertices.length := by
  change (bridge dot T.g 0 T.v).vertices.length = _
  rw [vertex_count]; rfl

theorem Twig.size_pad (T : Twig) (n : Nat) :
    (T.pad n).g.vertices.length = T.g.vertices.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Twig.pad,Twig.size_stem,ih]; omega

theorem Twig.size_fork (U V : Twig) :
    (U.fork V).g.vertices.length = 1 + U.g.vertices.length + V.g.vertices.length := by
  change (bridge U.stem.g V.g U.stem.v V.v).vertices.length = _
  rw [vertex_count,Twig.size_stem]

theorem Twig.bud_size : Twig.bud.g.vertices.length = 1 := rfl

namespace Ladder
variable {q : Nat} (h : 0 < q)

/-- Two chains will attach at opposite corners. A third fixed pendant marks a side. -/
abbrev one (h : 0 < q) (A : Twig) := bridge (net q h) A.g (left q) A.v
abbrev two (h : 0 < q) (A B : Twig) := bridge (one h A) B.g (inl (right q)) B.v
abbrev tile (h : 0 < q) (A B : Twig) :=
  bridge (two h A B) dot (inl (inl (marker q))) 0

theorem one_sub (A : Twig) : (one h A).Subcubic :=
  subcubic_bridge _ _ _ _ subcubic A.ok (free_left h) A.slot

theorem two_sub (A B : Twig) : (two h A B).Subcubic :=
  subcubic_bridge _ _ _ _ (one_sub h A) B.ok
    (free_next _ _ _ _ _ (free_right h) ne_lr) B.slot

theorem tile_sub (A B : Twig) : (tile h A B).Subcubic :=
  subcubic_bridge _ _ _ _ (two_sub h A B) dot_deg
    (free_next _ _ _ _ _ (free_next _ _ _ _ _ (free_marker h) ne_lm)
      (fun e => ne_rm (inl.inj e))) (by unfold Net.Free; decide +kernel)

theorem spare (A B : Twig) : (tile h A B).Free (inl (inl (inl (gate q)))) :=
  free_next _ _ _ _ _
    (free_next _ _ _ _ _ (free_next _ _ _ _ _ (free_gate h) ne_lg)
      (fun e => ne_rg (inl.inj e)))
    (fun e => ne_mg (inl.inj (inl.inj e)))

def part (h : 0 < q) (A B : Twig) : Twig :=
  ⟨tile h A B,inl (inl (inl (gate q))),tile_sub h A B,spare h A B⟩

theorem part_alt (A B : Twig) (a : A.g.Alternating) (b : B.g.Alternating) :
    (part h A B).g.Alternating :=
  alternating_bridge _ _ _ _ (alternating_bridge _ _ _ _
    (alternating_bridge _ _ _ _ (alt h) a) b) dot_alt

theorem part_len (A B : Twig) :
    (part h A B).g.vertices.length =
    6*q+7+A.g.vertices.length+B.g.vertices.length+1 := by
  change (tile h A B).vertices.length = _
  rw [tile,vertex_count,two,vertex_count,one,vertex_count]
  exact congrArg (fun n => n + A.g.vertices.length + B.g.vertices.length + 1) (order q)

theorem one_row (A : Twig) (s : P q) (e : Nat) (x : Int) :
    (one h A).row (inl s) e x = (net q h).row s e x +
      (net q h).weight (left q) s e x * (x * A.row e x) :=
  row_left _ _ _ _ _ e x

theorem two_row (A B : Twig) (s : P q) (e : Nat) (x : Int) :
    (two h A B).row (inl (inl s)) e x =
       (net q h).row s e x +
       (net q h).weight (left q) s e x * (x * A.row e x) +
       (net q h).weight (right q) s e x * (x * B.row e x) := by
  refine (row_left (one h A) B.g (inl (right q)) B.v (inl s) e x).trans ?_
  rw [one_row h A s]
  rfl

theorem gate_row (A B : Twig) (e : Nat) (x : Int) :
    (part h A B).row e x =
       (two h A B).row (inl (inl (gate q))) e x +
       (net q h).weight (marker q) (gate q) e x * (x * dot.row 0 e x) :=
  row_left (two h A B) dot (inl (inl (marker q))) 0 (inl (inl (gate q))) e x

theorem concealed (A B : Twig) (e : Nat) (x : Int) :
    (part h A B).row e x = (part h B A).row e x := by
  rw [gate_row,gate_row,two_row h A B (gate q),two_row h B A (gate q),gate_equal]
  omega

theorem total_two (A B : Twig) (e : Nat) (x : Int) :
    (two h A B).total e x =
    (net q h).total e x + A.g.total e x + 2*x*(net q h).row (left q) e x*A.row e x +
      B.g.total e x + 2*x*((net q h).row (right q) e x +
              (net q h).weight (left q) (right q) e x * (x * A.row e x))*B.row e x := by
  rw [two,total_bridge (one h A) B.g,one_row h A (right q),one,total_bridge]
  rfl

theorem hidden (A B : Twig) (e : Nat) (x : Int) :
    (two h A B).total e x = (two h B A).total e x := by
  have algebra (c a b r u v z : Int) :
      c + a + 2*x*r*u + b + 2*x*(r+z*(x*u))*v =
      c + b + 2*x*r*v + a + 2*x*(r+z*(x*v))*u := by grind
  rw [total_two,total_two,rows_same]
  exact algebra ..

theorem transfer (A B : Twig) (e : Nat) (x : Int) :
    (part h A B).g.total e x - (part h B A).g.total e x =
    2 * x^(q+2) * x^2 * ((q:Int)^e-1) * (B.row e x - A.row e x) := by
  have expand (C D : Twig) :
      (part h C D).g.total e x =
      (two h C D).total e x + dot.total e x +
       2*x*((net q h).row (marker q) e x + x^(q+2) * (x*C.row e x) +
           x^(q+2) * (q:Int)^e * (x*D.row e x))*1 := by
    change (tile h C D).total e x = _
    rw [tile,total_bridge (two h C D) dot,two_row h C D (marker q),
      marker_left,marker_right,dot_row]
  have algebra (c f a b t r z : Int) :
      c + f + 2*x*(t + r*(x*a) + r*z*(x*b))*1 -
       (c + f + 2*x*(t + r*(x*b) + r*z*(x*a))*1) = 2*r*x^2*(z-1)*(b-a) := by grind
  rw [expand,expand,hidden h A B]
  exact algebra ..

def short (M q : Nat) := Twig.bud.pad (M-q)
def long (M q : Nat) := Twig.bud.stem.pad (M-q)
def plus (M : Nat) (h : 0 < q) := part h (short M q) (long M q)
def minus (M : Nat) (h : 0 < q) := part h (long M q) (short M q)

theorem tails (M e : Nat) (x : Int) :
    (long M q).row e x - (short M q).row e x = x^(M-q)*x := by
  rw [long,short,Twig.pad_delta,Twig.stem_row,Twig.bud_row]
  simp
  rw [show 1+x-1=x by omega]

/-- One ordered-pair difference at a chosen multiplicity, and the opposite
    at multiplicity 1. The factor 2 disappears upon passing to unordered pairs. -/
theorem unit (M : Nat) (le : q ≤ M) (e : Nat) (x : Int) :
    (plus M h).g.total e x - (minus M h).g.total e x =
    2 * x^(M+5) * ((q:Int)^e-1) := by
  rw [plus,minus,transfer,tails]
  have ar : x^(M+5) = x^(q+2) * x^2 * (x^(M-q)*x) := by
    rw [← Int.pow_succ x (M-q),← Int.pow_add,← Int.pow_add]
    congr 1; omega
  rw [ar]
  ac_rfl

theorem unit_rows (M : Nat) (e : Nat) (x : Int) :
    (plus M h).row e x = (minus M h).row e x := concealed ..

theorem unit_size (M : Nat) (le : q ≤ M) :
    (plus M h).g.vertices.length = 4*q+2*M+11 ∧
    (minus M h).g.vertices.length = 4*q+2*M+11 := by
  simp only [plus,minus,part_len,short,long,Twig.size_pad,Twig.size_stem,Twig.bud_size]
  omega

theorem unit_alt (M : Nat) :
    (plus M h).g.Alternating ∧ (minus M h).g.Alternating := by
  have a : (short M q).g.Alternating := Twig.alt_pad (A := Twig.bud) dot_alt _
  have b : (long M q).g.Alternating :=
    Twig.alt_pad (A := Twig.bud.stem) (Twig.alt_stem (A := Twig.bud) dot_alt) _
  exact ⟨part_alt _ _ _ a b,part_alt _ _ _ b a⟩

end Ladder
end Geodesics
