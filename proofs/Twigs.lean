import Blocks
import Pyrene

namespace Geodesics
open Net Sum
set_option autoImplicit false

/-- A rooted graph of maximum degree three, with space for an extra bridge. -/
structure Twig where
  g : Net
  v : g.V
  ok : g.Subcubic
  slot : g.Free v

namespace Twig
def row (T : Twig) := T.g.row T.v

def bud : Twig := ⟨dot, 0, dot_deg, by unfold Net.Free; decide +kernel⟩

def stem (T : Twig) : Twig where
  g := bridge dot T.g 0 T.v
  v := inl 0
  ok := subcubic_bridge _ _ _ _ dot_deg T.ok (by unfold Net.Free; decide +kernel) T.slot
  slot := by
    unfold Net.Free
    rw [left_degree]
    decide +kernel

def fork (U V : Twig) : Twig where
  g := bridge U.stem.g V.g U.stem.v V.v
  v := inl U.stem.v
  ok := subcubic_bridge _ _ _ _ U.stem.ok V.ok U.stem.slot V.slot
  slot := by
    unfold Net.Free
    rw [left_degree,selfD]
    change ((bridge dot U.g 0 U.v).near (inl 0)).length + 1 ≤ 2
    rw [left_degree]
    decide +kernel

/-- Opposite entry and exit vertices in a four-cycle. -/
def twice (T : Twig) : Twig where
  g := bridge diamond T.g 2 T.v
  v := inl 0
  ok := subcubic_bridge _ _ _ _ diamond_deg T.ok (by unfold Net.Free; decide +kernel) T.slot
  slot := by
    unfold Net.Free
    rw [left_degree]
    decide +kernel

theorem bud_row (e : Nat) (x : Int) : bud.row e x = 1 := dot_row e x

theorem stem_row (T : Twig) (e : Nat) (x : Int) :
    T.stem.row e x = 1 + x * T.row e x := by
  change (bridge dot T.g 0 T.v).row (inl 0) e x = _
  rw [row_left,weight_self,dot_row,Int.one_mul]
  rfl

theorem fork_row (U V : Twig) (e : Nat) (x : Int) :
    (fork U V).row e x = 1 + x * U.row e x + x * V.row e x := by
  change (bridge U.stem.g V.g U.stem.v V.v).row (inl U.stem.v) e x = _
  rw [row_left,weight_self,Int.one_mul]
  exact congrArg (fun v => v + x * V.row e x) (stem_row U e x)

theorem twice_row (T : Twig) (e : Nat) (x : Int) :
    T.twice.row e x = diamond.row 0 e x + (x^2 * 2^e) * (x * T.row e x) := by
  change (bridge diamond T.g 2 T.v).row (inl 0) e x = _
  rw [row_left,diamond_weight]
  rfl

def pad (T : Twig) : Nat → Twig
  | 0 => T
  | n+1 => (pad T n).stem

def fan (T : Twig) : Nat → Twig
  | 0 => T
  | n+1 => fork (fan T n) (fan T n)

theorem pad_delta (A B : Twig) (n e : Nat) (x : Int) :
    (A.pad n).row e x - (B.pad n).row e x = x^n * (A.row e x - B.row e x) := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    rw [pad,pad,stem_row,stem_row,Int.pow_succ,Int.mul_comm (x^n),Int.mul_assoc,← ih]
    grind

theorem fan_delta (A B : Twig) (n e : Nat) (x : Int) :
    (A.fan n).row e x - (B.fan n).row e x = (2:Int)^n * x^n * (A.row e x - B.row e x) := by
  induction n with
  | zero => simp [fan]
  | succ n ih =>
    rw [fan,fan,fork_row,fork_row,Int.pow_succ,Int.pow_succ x]
    generalize (2:Int)^n = z at *
    generalize x^n = y at *
    grind

def layer (i : Nat) (A B : Twig) : Twig :=
  fork (A.twice.pad i) ((B.fan i).pad 3)

theorem layer_delta (A B : Twig) (i e : Nat) (x : Int) :
    (layer i A B).row e x - (layer i B A).row e x =
    ((2:Int)^e - 2^i) * x^(4+i) * (A.row e x - B.row e x) := by
  rw [layer,layer,fork_row,fork_row]
  have h := pad_delta A.twice B.twice i e x
  rw [twice_row,twice_row] at h
  have f := pad_delta (B.fan i) (A.fan i) 3 e x
  rw [fan_delta] at f
  rw [Int.pow_add]
  generalize (2:Int)^e = z at *
  generalize (2:Int)^i = u at *
  generalize x^i = y at *
  grind

def arms : Nat → Twig × Twig
  | 0 => (bud.stem,bud)
  | n+1 =>
    let (a,b) := arms n
    (layer (n+1) a b, layer (n+1) b a)

def depth : Nat → Nat
  | 0 => 1
  | n+1 => 4+(n+1) + depth n

theorem arms_delta (n e : Nat) (x : Int) :
    ((2:Int)^e - 1) * ((arms n).1.row e x - (arms n).2.row e x) =
    Pyrene.gap e (n+1) * x^(depth n) := by
  induction n with
  | zero => simp [arms,stem_row,bud_row,Pyrene.gap,depth]; grind
  | succ n ih =>
    simp only [arms,layer_delta,depth]
    rw [Int.pow_add x _ (depth n),Pyrene.gap]
    generalize (2:Int)^e = z at *
    generalize (2:Int)^(n+1) = u at *
    generalize x^(4+(n+1)) = y at *
    generalize x^(depth n) = v at *
    grind

theorem alt_stem {A : Twig} (h : A.g.Alternating) :
    A.stem.g.Alternating := alternating_bridge _ _ _ _ dot_alt h

theorem alt_fork {A B : Twig} (h : A.g.Alternating) (j : B.g.Alternating) :
    (fork A B).g.Alternating := alternating_bridge _ _ _ _ (alt_stem h) j

theorem alt_twice {A : Twig} (h : A.g.Alternating) :
    A.twice.g.Alternating := alternating_bridge _ _ _ _ diamond_alt h

theorem alt_pad {A : Twig} (h : A.g.Alternating) (i : Nat) :
    (A.pad i).g.Alternating := by
  induction i with
  | zero => exact h
  | succ n ih => exact alt_stem (A := A.pad n) ih

theorem alt_fan {A : Twig} (h : A.g.Alternating) (i : Nat) :
    (A.fan i).g.Alternating := by
  induction i with
  | zero => exact h
  | succ n ih => exact alt_fork (A := A.fan n) (B := A.fan n) ih ih

theorem alt_layer {A B : Twig} (h : A.g.Alternating) (j : B.g.Alternating) (i : Nat) :
    (layer i A B).g.Alternating :=
  alt_fork (alt_pad (alt_twice h) i) (alt_pad (alt_fan j i) 3)

theorem alt_arms (n : Nat) :
    (arms n).1.g.Alternating ∧ (arms n).2.g.Alternating := by
  induction n with
  | zero => exact ⟨alt_stem (A := bud) dot_alt, dot_alt⟩
  | succ n ih =>
    simp only [arms]
    exact ⟨alt_layer ih.1 ih.2 _,alt_layer ih.2 ih.1 _⟩

end Twig
end Geodesics
