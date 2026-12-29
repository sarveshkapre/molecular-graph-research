import Scale
/-! Integer test functions for exact separation. No approximation and no real-analysis library. -/
namespace Geodesics.Peak
open Pyrene Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1200000

def mul (f g : Nat → Int) := fun x => f x * g x
def plus (f g : Nat → Int) := fun x => f x + g x
def mon (e : Nat) := fun x : Nat => (x:Int)^e
def const (c : Int) := fun _ : Nat => c
def Deg (d : Nat) (f : Nat → Int) : Prop :=
  ∀ (l r : List Nat) (w : Nat → Int),
    (∀ i, i≤d → integral l r (mul w (mon i))=0) → integral l r (mul w f)=0

variable {d e : Nat} {f g : Nat → Int}
theorem mono (h : Deg d f) (a : d≤e) : Deg e f := by
  intro l r w u
  exact h l r w (fun i z => u i (Nat.le_trans z a))

theorem comb (a : Deg d f) (b : Deg d g) : Deg d (plus f g) := by
  intro l r w z
  have y : mul w (plus f g)=plus (mul w f) (mul w g) := by
    funext n;exact Int.mul_add ..
  rw [y];unfold plus;rw [linear,a l r w z,b l r w z];rfl

theorem times (a : Deg d f) (b : Deg e g) : Deg (d+e) (mul f g) := by
  intro l r w z
  have y : mul w (mul f g)=mul (mul w f) g := by
    funext n;exact (Int.mul_assoc ..).symm
  rw [y];apply b l r
  intro j h
  have t : mul (mul w f) (mon j)=mul (mul w (mon j)) f := by
    funext n;unfold mul;ac_rfl
  rw [t];apply a l r
  intro i k
  have v : mul (mul w (mon j)) (mon i)=mul w (mon (i+j)) := by
    funext n;unfold mul mon;rw [Int.pow_add];ac_rfl
  rw [v];exact z _ (Nat.add_le_add k h)

theorem factor (c : Int) (f : Nat → Int) (l r : List Nat) :
    integral l r (mul f (const c))=integral l r f*c := by
  have s (t : List Nat) : (t.map (mul f (const c))).sum=(t.map f).sum*c := by
    induction t with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,Int.add_mul]
      rfl
  rw [integral,integral,s,s,Int.sub_mul]

theorem scalar (c : Int) : Deg 0 (const c) := by
  intro l r w z
  have u:=z 0 (Nat.le_refl _)
  have t : mul w (mon 0)=w := by funext x;simp [mul,mon]
  rw [t] at u
  rw [factor,u,Int.zero_mul]

theorem variable_deg : Deg 1 (fun n => (n:Int)) := by
  intro l r w z
  have h : (fun n : Nat => (n:Int))=mon 1 := by funext x;exact (Int.pow_one _).symm
  rw [h];exact z 1 (Nat.le_refl _)

theorem applies (a : Deg d f) (l r : List Nat)
    (h : ∀ i, i≤d → transfer l r i=0) : (l.map f).sum=(r.map f).sum := by
  have m (g : Nat → Int) : mul (const 1) g=g := by funext n;exact Int.one_mul _
  have t:=a l r (const 1) (fun i v => by rw [m];unfold mon;rw [base];exact h i v)
  rw [m,integral] at t;omega
end Geodesics.Peak
