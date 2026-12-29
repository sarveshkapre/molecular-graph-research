import Pulse
/-!
Finite differences modulo a prime. The derivation uses a commutator with
multiplication by the index. No binomial theorem or cyclotomic field needed.
-/
namespace Geodesics.Cyclic
open Geodesics.Dyadic
set_option autoImplicit false

def Prime (p : Nat) : Prop := 1<p ∧ ∀ z, z ∣ p → z=1 ∨ z=p

theorem cancel (p j : Nat) (pr : Prime p) (a : 0<j) (b : j<p)
    (x : Int) (e : (p:Int) ∣ j*x) : (p:Int) ∣ x := by
  have cp : p.Coprime j := by
    rcases pr.2 _ (Nat.gcd_dvd_left p j) with g|g
    · exact g
    · have w:=Nat.gcd_dvd_right p j
      rw [g] at w
      have := Nat.le_of_dvd a w
      omega
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at e ⊢
  rw [Int.natAbs_mul,Int.natAbs_natCast] at e
  exact cp.dvd_of_dvd_mul_left e

theorem commutator (k : Nat) (f : Seq) (c : Int) (i : Nat) :
    dif (k+1) (fun x => ((x:Int)-c)*f x) i =
    ((i:Int)-c)*dif (k+1) f i + ((k:Int)+1)*dif k f (i+1) := by
  induction k generalizing i with
  | zero => simp only [dif,Int.natCast_add,Int.natCast_one,Int.natCast_zero];grind
  | succ k ih =>
    rw [ds,ih,ih,ds (k+1) f i,ds k f (i+1)]
    clear ih
    simp only [Int.natCast_succ]
    grind

theorem first_only (n : Nat) (f : Seq) (i : Nat)
    (h : ∀ t, t<n → f (i+t)=0) : dif n f i=f (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have z (t : Nat) (ht : t<n) : f (i+1+t)=0 := by
      rw [show i+1+t=i+(t+1) by omega];exact h _ (by omega)
    rw [ds,ih (i+1) z,ih i (fun t ht => h _ (by omega)),h n (by omega),
      show i+1+n=i+(n+1) by omega,Int.sub_zero]

theorem at_zero (p : Nat) (pr : Prime p) (f : Seq) (i : Nat)
    (h : f i=0) : (p:Int) ∣ dif p f i - f (i+p) := by
  suffices step : ∀ (r j : Nat) (g : Seq), j+r=p → 0<j →
      (∀ t, t<j → g (i+t)=0) → (p:Int) ∣ dif p g i - g (i+p) from
    step (p-1) 1 f (by have:=pr.1;omega) (by decide)
      (by intro t ht;rw [show t=0 by omega];exact h)
  intro r
  induction r with
  | zero =>
    intro j g e _ v
    rw [Nat.add_zero] at e
    rw [←e,first_only _ _ _ v,Int.sub_self]
    exact Int.dvd_zero _
  | succ r ih =>
    intro j g e hj v
    let m : Seq := fun t => ((t:Int)-((i:Int)+(j:Int)))*g t
    have van (t : Nat) (ht : t<j+1) : m (i+t)=0 := by
      by_cases a : t<j
      · unfold m;rw [v t a,Int.mul_zero]
      · rw [show t=j by omega];simp [m]
    have u:=ih (j+1) m (by omega) (by omega) van
    have q : p-1+1=p := by omega
    have w:=commutator (p-1) g ((i:Int)+(j:Int)) i
    rw [q,show ((p-1:Nat):Int)+1=p by omega] at w
    change dif p m i = _ at w
    rw [w] at u
    obtain ⟨d,hd⟩:=u
    apply cancel p j pr hj (by omega)
    refine ⟨dif (p-1) g (i+1)-g (i+p)-d,?_⟩
    unfold m at hd
    simp only [Int.natCast_add] at hd
    grind

theorem subtract_constant (k : Nat) (hk : 0<k) (g : Seq) (c : Int) (i : Nat) :
    dif k (fun x => g x-c) i=dif k g i := by
  cases k with
  | zero => omega
  | succ k =>
    induction k generalizing i with
    | zero => simp only [dif];omega
    | succ k ih => rw [ds,ds _ g,ih (i+1) (by omega),ih i (by omega)]

theorem fermat (p : Nat) (pr : Prime p) (g : Seq) (i : Nat) :
    (p:Int) ∣ dif p g i-(g (i+p)-g i) := by
  have y:=at_zero p pr (fun t => g t-g i) i (Int.sub_self _)
  rw [subtract_constant _ (by have:=pr.1;omega)] at y
  exact y
end Geodesics.Cyclic
