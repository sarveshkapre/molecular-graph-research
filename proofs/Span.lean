import Fire
/-!
An elementary simultaneous-divisibility lemma via the successive differences
of i ↦ A/i. Neither a prime number theorem nor a binomial formula is needed.
-/
namespace Geodesics.Cyclic
set_option autoImplicit false

structure Window (f : Nat → Nat) (n m : Nat) : Prop where
  pos : ∀ i, 0<i → i+n≤m → 0<f i
  ratio : ∀ i, 0<i → i+n+1≤m → (i+n+1)*f (i+1)=i*f i

def shrink (f : Nat → Nat) (i : Nat) := f i - f (i+1)

theorem step (f : Nat → Nat) (n m : Nat) (ok : Window f n m) (i : Nat)
    (p : 0<i) (u : i+n+1≤m) : (i+n+1)*shrink f i=(n+1)*f i := by
  rw [shrink,Nat.mul_sub,ok.ratio i p u,Nat.add_assoc i,Nat.add_mul i]
  omega

theorem grow (f : Nat → Nat) (n m : Nat) (ok : Window f n m) :
    Window (shrink f) (n+1) m := by
  constructor
  · intro i h t
    have a:=step f n m ok i h (by omega)
    have b:=Nat.mul_pos (Nat.succ_pos n) (ok.pos i h (by omega))
    by_cases s : shrink f i=0
    · rw [s,Nat.mul_zero] at a
      exact False.elim (Nat.ne_of_lt b a)
    · omega
  · intro i h t
    have b:=step f n m ok (i+1) (by omega) (by omega)
    rw [show i+(n+1)+1=i+1+n+1 by omega,b,shrink,Nat.mul_sub,←ok.ratio i h (by omega),
      Nat.add_assoc i,Nat.add_mul i]
    omega

theorem span (A x : Nat) (positive : 0<A) (px : 0<x)
    (covers : ∀ i, 0<i → i≤2*x → i∣A) : 2^x ≤ A := by
  have take (n : Nat) (u : n≤x) :
      ∃ f : Nat → Nat, Window f n (2*x) ∧ 2^n*f x≤A := by
    induction n with
    | zero =>
      refine ⟨fun i => A/i,⟨?_,?_⟩,?_⟩
      · intro i h t
        exact Nat.div_pos (Nat.le_of_dvd positive (covers i h (by omega))) h
      · intro i h t
        change (i+0+1)*(A/(i+1))=i*(A/i)
        rw [Nat.add_zero,Nat.mul_div_cancel' (covers _ (by omega) t),
          Nat.mul_div_cancel' (covers _ h (by omega))]
      · rw [Nat.pow_zero,Nat.one_mul];exact Nat.div_le_self _ _
    | succ n ih =>
      obtain ⟨f,w,r⟩:=ih (by omega)
      have s:=step f n _ w x px (by omega)
      have z:=Nat.mul_le_mul_right (shrink f x) (show (n+1)*2≤x+n+1 by omega)
      rw [s,Nat.mul_assoc] at z
      have q:=Nat.le_of_mul_le_mul_left z (Nat.succ_pos _)
      refine ⟨shrink f,grow f _ _ w,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ q) r
  obtain ⟨f,w,r⟩:=take x (Nat.le_refl x)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (w.pos _ px (by omega))) r
end Geodesics.Cyclic
