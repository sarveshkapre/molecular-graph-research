import Pigeon
namespace Geodesics.Tarry
open Pyrene Synthesis Packed
set_option autoImplicit false

/-!
Lowering the first distinguishing order without huge coefficients.
Suppose the first unequal sum is j. Choose j=(k-1)a+s, 0<s≤a.
Pushing both sets through X^a already works if M_(ak) differs.
Otherwise s<a, and X^a+X^s adds precisely k M_j to M_(ak);
all other terms and lower powers cancel.
-/
def phi (a s n : Nat) := n^a+n^s

def integral (l r : List Nat) (f : Nat → Int) := (l.map f).sum - (r.map f).sum

theorem linear (l r : List Nat) (f g : Nat → Int) :
    integral l r (fun x => f x+g x)=integral l r f+integral l r g := by
  have h (l : List Nat) : (l.map fun x => f x+g x).sum=(l.map f).sum+(l.map g).sum := by
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons,List.sum_cons,ih];omega
  unfold integral;rw [h,h];omega

theorem base (l r : List Nat) (e : Nat) :
    integral l r (fun x => (x:Int)^e)=transfer l r e := by
  unfold integral transfer
  simp [points,moment,Function.comp_def]

theorem transformed (l r : List Nat) (f : Nat → Nat) (e : Nat) :
    transfer (l.map f) (r.map f) e=integral l r (fun x => (f x:Int)^e) := by
  rw [←base]
  simp [integral,Function.comp_def]

variable (l r : List Nat) (a s : Nat)
def mix (m e : Nat) := integral l r fun x => (x:Int)^m*(phi a s x:Int)^e

theorem power (e : Nat) :
    transfer (l.map (fun x => x^a)) (r.map (fun x => x^a)) e=transfer l r (a*e) := by
  rw [transformed,← base]
  simp only [Int.natCast_pow,Int.pow_mul]

theorem pure (m : Nat) : mix l r a s m 0=transfer l r m := by
  rw [mix,←base];simp

theorem tilted (e : Nat) :
    transfer (l.map (phi a s)) (r.map (phi a s)) e=mix l r a s 0 e := by
  rw [transformed,mix];simp

theorem recurse (m e : Nat) :
    mix l r a s m (e+1)=mix l r a s (m+a) e+mix l r a s (m+s) e := by
  unfold mix
  rw [←linear]
  apply congrArg (integral l r)
  funext x
  rw [Int.pow_succ (phi a s x:Int) e,Int.pow_add _ m a,Int.pow_add _ m s]
  have aux (u v w z : Int) : u*(v*(w+z))=u*w*v+u*z*v := by grind
  have h : (phi a s x:Int)=(x:Int)^a+(x:Int)^s := by
    rw [phi,Int.natCast_add,Int.natCast_pow,Int.natCast_pow]
  exact (congrArg (fun t => (x:Int)^m*((phi a s x:Int)^e*t)) h).trans (aux ..)

variable (j : Nat) (lo : ∀ i, i<j → transfer l r i=0)
include lo
theorem vanishing (h : s≤a) (m e : Nat) (p : m+a*e<j) : mix l r a s m e=0 := by
  induction e generalizing m with
  | zero => rw [pure,lo m (by omega)]
  | succ e ih =>
    rw [Nat.mul_succ] at p
    rw [recurse,ih (m+a) (by omega),ih (m+s) (by omega)];rfl

theorem leading (h : s<a) (m e : Nat) (p : m+a*e=j) :
    mix l r a s m e=transfer l r j := by
  induction e generalizing m with
  | zero => rw [pure,show m=j by omega]
  | succ e ih =>
    rw [Nat.mul_succ] at p
    rw [recurse,ih (m+a) (by omega),
      vanishing l r a s j lo (by omega) (m+s) e (by omega),Int.add_zero]

theorem one_below (h : s<a) (m e : Nat) (p : m+a*e+s=j) :
    mix l r a s m (e+1) = transfer l r (m+a*(e+1))+
      ((e:Int)+1)*transfer l r j := by
  induction e generalizing m with
  | zero =>
    rw [recurse,pure,pure,show m+s=j by omega,Nat.mul_one];simp
  | succ e ih =>
    rw [Nat.mul_succ] at p
    have ident : m+a+a*(e+1)=m+a*(e+1+1) := by rw [Nat.mul_succ a (e+1)];omega
    rw [recurse,ih (m+a) (by omega),ident,
      leading l r a s j lo h (m+s) (e+1) (by rw [Nat.mul_succ];omega),
      Int.natCast_succ,Int.add_mul ((e:Int)+1) 1,Int.one_mul];omega

theorem lower_exact (k : Nat) (hk : 0<k)
    (p : a*(k-1)+s=j) (pos : 0<s) (h : s≤a) (hi : transfer l r j≠0) :
    ∃ f : Nat → Nat, (f=(fun x => x^a) ∨ f=phi a s) ∧
      (∀ i, i<k → transfer (l.map f) (r.map f) i=0) ∧
       transfer (l.map f) (r.map f) k≠0 := by
  have lim (i : Nat) (b : i<k) : a*i<j := by
    have :=Nat.mul_le_mul_left a (show i≤k-1 by omega);omega
  by_cases z : transfer l r (a*k)=0
  · have y : s<a := by
      by_cases eq : s=a
      · rw [eq,←Nat.mul_succ,show (k-1).succ=k by omega] at p
        exact False.elim (hi (p ▸ z))
      omega
    refine ⟨phi a s,.inr rfl,fun i b => ?_,?_⟩
    · rw [tilted];exact vanishing l r a s j lo h 0 i (by have:=lim i b;omega)
    · have t:=one_below l r a s j lo y 0 (k-1) (by omega)
      rw [show k-1+1=k by omega,Nat.zero_add,z,Int.zero_add] at t
      rw [tilted,t]
      exact Int.mul_ne_zero (by omega) hi
  · refine ⟨fun x => x^a,.inl rfl,?_,?_⟩
    · intro i b;rw [power,lo _ (lim _ b)]
    · rwa [power]
end Geodesics.Tarry
