import ChSpace
/-! Homogenized Chebyshev recurrence. If y = C cos θ, the two entries
  are C^(n+1) cos((n+1)θ) and C^n sin((n+1)θ)/sin θ.
  Only integer identities are used below. -/
namespace Geodesics.Peak
open Pyrene Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1200000

def osc (C y : Int) : Nat → Int × Int
  | 0 => (y,1)
  | n+1 => let z:=osc C y n
           (y*z.1+(y*y-C*C)*z.2,z.1+y*z.2)

theorem norm (C y : Int) (n : Nat) :
    (osc C y n).1^2+(C*C-y*y)*(osc C y n).2^2=(C^n)^2*(C*C) := by
  induction n with
  | zero => rw [osc,Int.pow_zero];dsimp;grind
  | succ n ih =>
    have aux (x z : Int) :
        (y*x+(y*y-C*C)*z)^2+(C*C-y*y)*(x+y*z)^2=
         (x^2+(C*C-y*y)*z^2)*(C*C) := by grind
    rw [osc];dsimp only
    rw [aux,ih,Int.pow_succ C n];grind

theorem top (C : Int) (n : Nat) :
    osc C C n=(C^n*C,((n:Int)+1)*C^n) := by
  induction n with
  | zero => simp [osc]
  | succ n ih =>
    rw [osc,ih];dsimp only;rw [Int.pow_succ C n,Int.natCast_succ];grind

def signal (C a : Int) (n : Nat) : Nat → Int × Int :=
  fun x => osc C (C-a+(x:Int)) n

theorem degrees (C a : Int) (n : Nat) :
    Deg (n+1) (fun x => (signal C a n x).1) ∧ Deg n (fun x => (signal C a n x).2) := by
  let y:=fun x : Nat => C-a+(x:Int)
  have h : Deg 1 y := comb (mono (scalar _) (by decide)) variable_deg
  induction n with
  | zero => exact ⟨h,scalar 1⟩
  | succ n ih =>
    have z : Deg 2 (fun x => y x*y x-C*C) := by
      have e : (fun x => y x*y x-C*C)=plus (mul y y) (const (-(C*C))) := by
        funext x;unfold plus mul const;omega
      rw [e];exact comb (times h h) (mono (scalar _) (by decide))
    constructor
    · exact comb (mono (times h ih.1) (by omega)) (mono (times z ih.2) (by omega))
    · exact comb ih.1 (mono (times h ih.2) (by omega))

def probe (C a : Int) (n : Nat) := fun x : Nat => (signal C a n x).2^4
theorem low (C a : Int) (n : Nat) : Deg (4*n) (probe C a n) := by
  let v:=fun x => (signal C a n x).2
  have d : Deg n v:=(degrees C a n).2
  have s : Deg (n+n) (mul v v):=times d d
  have e : probe C a n=mul (mul v v) (mul v v) := by
    funext x;change (v x)^4=v x*v x*(v x*v x);grind
  rw [e];exact mono (times s s) (by omega)
end Geodesics.Peak
