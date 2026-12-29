import Span
namespace Geodesics.Cyclic
set_option autoImplicit false

def factorial : Nat → Nat
| 0 => 1
| n+1 => (n+1)*factorial n

theorem product (t : Nat) : 0<factorial t ∧ factorial t≤t^t ∧
    ∀ i, 0<i → i≤t → i∣factorial t := by
  induction t with
  | zero => simp [factorial];omega
  | succ n ih =>
    rw [factorial]
    refine ⟨Nat.mul_pos (Nat.succ_pos _) ih.1,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm ((n+1)^n)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans ih.2.1 (Nat.pow_le_pow_left (by omega) _))
    · intro i p e
      by_cases h : i=n+1
      · rw [h];exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (ih.2.2 i p (by omega)) _

theorem leastLarge (i t : Nat) (h : t<i) :
    ∃ z, t<z ∧ z∣i ∧ ∀ y, y∣z → y<z → y≤t := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases v : ∃ y, y∣i ∧ y<i ∧ t<y
    · obtain ⟨y,d,b,g⟩:=v
      obtain ⟨z,e,w,q⟩:=ih y b g
      exact ⟨z,e,Nat.dvd_trans w d,q⟩
    · exact ⟨i,h,Nat.dvd_refl _,fun y e u => Nat.le_of_not_lt (fun m => v ⟨y,e,u,m⟩)⟩

/-- If the primes in (t,t²] divide a, the missing factors for each i≤t²
are covered by only three copies of t factorial. -/
theorem cover (t a : Nat) (tp : 0<t) (assumeP : ∀ p, Prime p → t<p → p≤t*t → p∣a)
    (i : Nat) (ip : 0<i) (lim : i≤t*t) : i ∣ (factorial t)^3*a := by
  have f:=(product t).2.2
  rw [Nat.pow_succ,Nat.pow_two]
  by_cases l : i≤t
  · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (f i ip l) _) _
  obtain ⟨z,u,d,s⟩:=leastLarge i t (by omega)
  have pos : 0<z:=by omega
  have lg:=Nat.le_of_dvd ip d
  obtain ⟨b,rfl⟩:=d
  have bp : 0<b:=Nat.pos_of_mul_pos_left ip
  have small : b≤t := by
    apply Nat.le_of_mul_le_mul_left _ pos
    exact Nat.le_trans lim (Nat.mul_le_mul_right _ (by omega))
  have sub : z ∣ factorial t*factorial t*a := by
    by_cases pr : Prime z
    · exact Nat.dvd_mul_left_of_dvd (assumeP z pr u (by omega)) _
    have ng : ∃ j, j∣z ∧ j≠1 ∧ j≠z := by
      apply Classical.byContradiction
      intro h;apply pr;refine ⟨by omega,?_⟩
      intro j v;by_cases b : j=1
      · exact .inl b
      · exact .inr (Classical.byContradiction (fun w => h ⟨j,v,b,w⟩))
    obtain ⟨j,v,ne,nz⟩:=ng
    have jl:=Nat.le_of_dvd pos v
    have jp:=Nat.pos_of_dvd_of_pos v pos
    have jd:=f j jp (s j v (by omega))
    obtain ⟨k,rfl⟩:=v
    have kp : 0<k:=Nat.pos_of_mul_pos_left pos
    have kl : k < j*k := by
      have:=Nat.mul_le_mul_right k (show 2≤j by omega)
      omega
    have kd:=f k kp (s k (Nat.dvd_mul_left k j) kl)
    exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul jd kd) _
  have q:=Nat.mul_dvd_mul sub (f b bp small)
  rw [Nat.mul_right_comm _ a] at q
  exact q

theorem absorb (m : Nat) (h : 64≤m) : (2*m)^6≤2^m := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction u with
  | zero => decide
  | succ u ih =>
    have b:=Nat.pow_le_pow_left (show 9*(2*(64+(u+1)))≤10*(2*(64+u)) by omega) 6
    rw [Nat.mul_pow 9,Nat.mul_pow 10] at b
    rw [←Nat.add_assoc 64 u,Nat.pow_succ 2 (64+u)]
    have r:=Nat.mul_le_mul_left (10^6) ih
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 9^6 by decide)
    rw [←Nat.add_assoc 64 u] at b
    omega

theorem cost (m : Nat) (h : 64≤m) : (factorial (2*m))^3 ≤ 2^(m*m) := by
  have e:=Nat.pow_le_pow_left (product (2*m)).2.1 3
  have t:=Nat.pow_le_pow_left (absorb m h) m
  rw [←Nat.pow_mul,←Nat.pow_mul] at t
  rw [←Nat.pow_mul,show 2*m*3=6*m by omega] at e
  exact Nat.le_trans e t

theorem crowd (m a : Nat) (h : 64≤m) (e : 0<a)
    (assumeP : ∀ p, Prime p → 2*m<p → p≤(2*m)*(2*m) → p∣a) : 2^(m*m)≤a := by
  have pos : 0<m*m:=Nat.mul_pos (by omega) (by omega)
  have ep:=Nat.mul_pos (Nat.pow_pos (product (2*m)).1 (n:=3)) e
  have v:=span _ (2*(m*m)) ep (by omega) (fun i hi l =>
    cover (2*m) a (by omega) assumeP i hi (by rw [show 2*m*(2*m)=2*(2*(m*m)) by grind];exact l))
  rw [Nat.two_mul (m*m),Nat.pow_add] at v
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans v (Nat.mul_le_mul_right _ (cost m h))) (Nat.pow_pos (by decide))

end Geodesics.Cyclic
