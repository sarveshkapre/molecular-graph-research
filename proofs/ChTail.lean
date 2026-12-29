import ChBounds
/-! Sum the inverse-square envelope by telescoping without division.
    A list below a by more than u has its mass bounded by B/u. -/
namespace Geodesics.Peak
open Pyrene Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {a C : Int} {n : Nat}
theorem cap_pos (p : 0<C) (n : Nat) : 0<cap C n :=
  Int.mul_pos (Int.pow_pos p) (Int.pow_pos (Int.pow_pos p))

theorem step (u t f s B : Int) (h : 0<u) (v : u<t) (w : 0≤B) (q : 0≤f)
    (small : t^2*f≤B) (ind : t*s≤B) : u*(f+s)≤B := by
  have pos : 0<t:=by omega
  have y:=Int.mul_le_mul_of_nonneg_right (show u≤t by omega) (Int.mul_nonneg (show 0≤t by omega) q)
  rw [show t*(t*f)=t^2*f by grind] at y
  have z:=Int.mul_le_mul_of_nonneg_left ind (show 0≤u by omega)
  have k:=Int.mul_le_mul_of_nonneg_right (show u+1≤t by omega) w
  rw [Int.add_mul,Int.one_mul] at k
  apply Int.le_of_mul_le_mul_left _ pos
  rw [show t*(u*(f+s))=u*(t*f)+u*(t*s) by grind];omega

theorem rest (l : List Nat) (p : 0<C) (b : a≤C) (ord : ordered l) (u : Int)
    (pu : 0<u) (bound : ∀ x∈l, u<a-(x:Int)) :
    u*(l.map (probe C a n)).sum ≤ cap C n := by
  induction l generalizing u with
  | nil => simp;have :=cap_pos p n;omega
  | cons x xs ih =>
    obtain ⟨ordx,ordt⟩:=List.pairwise_cons.mp ord
    have v:=bound x (by simp)
    rw [List.map_cons,List.sum_cons]
    apply step u (a-x) _ _ _ pu v (Int.le_of_lt (cap_pos p _)) (pos ..)
      (decay C a n x p b (by omega))
    apply ih ordt _ (by omega)
    intro y idx;have:=ordx y idx;omega

theorem all (l : List Nat) (p : 0<C) (b : a≤C) (ord : ordered l)
    (bound : ∀ x∈l, (x:Int)<a) :
    (l.map (probe C a n)).sum ≤ 2*cap C n := by
  cases l with
  | nil => simp;have :=cap_pos p n;omega
  | cons x xs =>
    obtain ⟨ordx,ordt⟩:=List.pairwise_cons.mp ord
    have v:=bound x (by simp)
    have q:=rest (n:=n) xs p b ordt 1 (by decide)
      (fun y i => by have:=ordx y i;omega)
    rw [Int.one_mul] at q
    have t : 1≤(a-x)^2 := by
      have w : 0<(a-x)^2 := Int.pow_pos (by omega)
      omega
    have w:=Int.mul_le_mul_of_nonneg_right t (pos C a n x)
    rw [Int.one_mul] at w
    have:=decay C a n x p b v
    rw [List.map_cons,List.sum_cons];omega

theorem nonneg (C a : Int) (n : Nat) (l : List Nat) : 0≤(l.map (probe C a n)).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (pos ..) ih

theorem distinguish (C : Int) (a n : Nat) (l r : List Nat) (p : 0<C)
    (b : (a:Int)≤C) (z : 2*C≤(n:Int)^2) (ord : ordered r)
    (small : ∀ x∈r, x<a) :
    (r.map (probe C a n)).sum < ((a::l).map (probe C a n)).sum := by
  have lower:=nonneg C a n l
  have upper:=all (n:=n) r p b ord (fun x h => by have:=small x h;omega)
  have:=high C a n p z
  rw [List.map_cons,List.sum_cons];omega
end Geodesics.Peak
