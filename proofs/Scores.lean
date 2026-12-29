import Bridge
namespace Geodesics
set_option autoImplicit false

theorem scale {T : Type} (l : List T) (f : T → Int) (r : Int) :
    (l.map fun u => r * f u).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem add_scale {T : Type} (l : List T) (f g : T → Int) (r : Int) :
    (l.map fun u => f u + g u * r).sum = (l.map f).sum + (l.map g).sum * r := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind

namespace Net
variable (G : Net)

def weight (s t : G.V) (e : Nat) (x : Int) :=
  x^(G.D s t) * (G.W s t : Int)^e

def row (s : G.V) (e : Nat) (x : Int) :=
  (G.vertices.map fun t => G.weight s t e x).sum

/-- All ordered pairs including self. Off-diagonal counts are twice unordered counts. -/
def total (e : Nat) (x : Int) :=
  (G.vertices.map fun s => G.row s e x).sum

theorem weight_sym (s t : G.V) (e : Nat) (x : Int) :
    G.weight s t e x = G.weight t s e x := by
  unfold weight; rw [G.ok.symD s t,G.ok.symW s t]

@[simp] theorem weight_self (s : G.V) (e : Nat) (x : Int) :
    G.weight s s e x = 1 := by
  simp [weight,G.selfD,G.selfW,Int.one_pow]

variable (A B : Net) (a : A.V) (b : B.V)
open Sum

@[simp] theorem weight_left (s t : A.V) (e : Nat) (x : Int) :
    (bridge A B a b).weight (inl s) (inl t) e x = A.weight s t e x := rfl

@[simp] theorem weight_right (s t : B.V) (e : Nat) (x : Int) :
    (bridge A B a b).weight (inr s) (inr t) e x = B.weight s t e x := rfl

theorem weight_cross (s : A.V) (t : B.V) (e : Nat) (x : Int) :
    (bridge A B a b).weight (inl s) (inr t) e x =
       (A.weight s a e x * x) * B.weight b t e x := by
  simp only [weight,Int.pow_add,Int.pow_one,Int.natCast_mul,Int.mul_pow]
  ac_rfl

theorem weight_back (s : B.V) (t : A.V) (e : Nat) (x : Int) :
    (bridge A B a b).weight (inr s) (inl t) e x =
       (B.weight s b e x * x) * A.weight a t e x := by
  simp only [weight,Int.pow_add,Int.pow_one,Int.natCast_mul,Int.mul_pow]
  ac_rfl

theorem row_left (s : A.V) (e : Nat) (x : Int) :
    (bridge A B a b).row (inl s) e x =
       A.row s e x + A.weight a s e x * (x * B.row b e x) := by
  have h : (bridge A B a b).vertices = A.vertices.map inl ++ B.vertices.map inr := rfl
  rw [row,h,List.map_append,List.sum_append]
  simp only [List.map_map,Function.comp_def,weight_left,weight_cross]
  rw [scale _ (fun t => B.weight b t e x) _,A.weight_sym s a,Int.mul_assoc]
  rfl

theorem row_right (s : B.V) (e : Nat) (x : Int) :
    (bridge A B a b).row (inr s) e x =
       B.row s e x + B.weight b s e x * (x * A.row a e x) := by
  have h : (bridge A B a b).vertices = A.vertices.map inl ++ B.vertices.map inr := rfl
  rw [row,h,List.map_append,List.sum_append]
  simp only [List.map_map,Function.comp_def,weight_right,weight_back]
  rw [scale _ (fun t => A.weight a t e x) _,B.weight_sym s b,Int.mul_assoc,Int.add_comm]
  rfl

theorem total_bridge (e : Nat) (x : Int) :
    (bridge A B a b).total e x =
       A.total e x + B.total e x + 2*x*A.row a e x*B.row b e x := by
  have h : (bridge A B a b).vertices = A.vertices.map inl ++ B.vertices.map inr := rfl
  rw [total,h,List.map_append,List.sum_append]
  simp only [List.map_map,Function.comp_def,row_left,row_right]
  rw [add_scale _ (fun t => A.row t e x) (fun t => A.weight a t e x),
      add_scale _ (fun t => B.row t e x) (fun t => B.weight b t e x)]
  unfold total row
  grind
end Net
end Geodesics
