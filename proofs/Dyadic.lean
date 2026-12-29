import Mass
namespace Geodesics.Dyadic
set_option autoImplicit false

/-!
A finite difference on the anti-periodic part of an integer sequence.
Every h differences buy a factor 2 when h is a power of two.
This is in the spirit of the classical Fleck-Weisman congruences.
-/
abbrev Seq := Nat → Int
def dif : Nat → Seq → Seq
  | 0,f => f
  | k+1,f => fun i => dif k f (i+1) - dif k f i

theorem ds (k : Nat) (f : Seq) (i : Nat) :
    dif (k+1) f i=dif k f (i+1)-dif k f i := rfl

theorem compose (a b : Nat) (f : Seq) : dif (a+b) f=dif a (dif b f) := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => funext i;rw [Nat.succ_add,ds,ds,ih]

theorem scaled (k : Nat) (f : Seq) (c : Int) (i : Nat) :
    dif k (fun n => c*f n) i=c*dif k f i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [ds,ds,ih,ih,Int.mul_sub]

theorem shifted (k h : Nat) (f : Seq) (i : Nat) :
    dif k (fun n => f (n+h) - f n) i=dif k f (i+h)-dif k f i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [ds,ds,ds,ih,ih,show i+1+h=i+h+1 by omega];omega

theorem doubling (r : Nat) (f : Seq) (i : Nat) :
    2 ∣ dif (2^r) f i - (f (i+2^r)-f i) := by
  induction r generalizing f i with
  | zero => simp [dif]
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_two,compose]
    have z:=ih (dif (2^r) f) i
    have a:=ih f (i+2^r)
    have b:=ih f i
    rw [←Nat.add_assoc];omega

def Anti (h : Nat) (f : Seq) := ∀ i, f (i+h) = - f i
def Period (h : Nat) (f : Seq) := ∀ i, f (i+h) = f i

theorem survives (k h : Nat) (f : Seq) (a : Anti h f) : Anti h (dif k f) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    intro i
    rw [ds,ds,show i+h+1=i+1+h by omega,ih,ih];omega

theorem nonzero (k h : Nat) (f : Seq) (a : Anti h f) (ne : ∃ i, f i≠0) :
    ∃ i, dif k f i≠0 := by
  induction k with
  | zero => exact ne
  | succ k ih =>
    apply Classical.byContradiction
    intro none
    obtain ⟨i,n⟩:=ih
    have eq (j : Nat) : dif k f (i+j)=dif k f i := by
      induction j with
      | zero => rfl
      | succ j u =>
        have y : dif (k+1) f (i+j)=0:= Classical.byContradiction fun g => none ⟨i+j,g⟩
        rw [ds] at y;rw [←Nat.add_assoc];omega
    have z:=survives k h f a i
    have :=eq h;omega

theorem divisibility (r k n : Nat) (h : n*2^r ≤ k) (f : Seq)
    (a : Anti (2^r) f) (i : Nat) : (2:Int)^n ∣ dif k f i := by
  induction n generalizing f k with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at h
    let g : Seq:= fun x => dif (2^r) f x / 2
    have twice (v : Nat) : 2*g v=dif (2^r) f v := by
      apply Int.mul_ediv_cancel'
      have t:=doubling r f v
      rw [a] at t;omega
    have ag : Anti (2^r) g := by
      intro v
      have b:=survives (2^r) (2^r) f a v
      have :=twice v;have :=twice (v+2^r);omega
    have cut : k-2^r+2^r=k:=by omega
    have u:=ih (k-2^r) (by omega) g ag
    rw [←cut,compose,←show (fun x => 2*g x)=dif (2^r) f from funext twice,scaled,Int.pow_succ,
       Int.mul_comm ((2:Int)^n)]
    exact Int.mul_dvd_mul_left _ u

/-- A nonconstant periodic sequence has a nonvanishing anti-periodic
component, at some dyadic scale no greater than the given one. -/
theorem part (r : Nat) (f : Seq) (p : Period (2^(r+1)) f)
    (q : ¬Period (2^r) f) :
    Anti (2^r) (fun i => f (i+2^r)-f i) ∧ ∃ i, f (i+2^r)-f i≠0 := by
  constructor
  · intro i
    have t:=p i
    rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc] at t
    dsimp only;omega
  · apply Classical.byContradiction
    intro e
    apply q;intro i
    have y : f (i+2^r)-f i=0:=Classical.byContradiction fun z => e ⟨i,z⟩
    omega

theorem component (r : Nat) (f : Seq) (p : Period (2^(r+1)) f)
    (n : ¬∀ i, f i=f 0) :
    ∃ s, s≤r ∧ Anti (2^s) (fun i => f (i+2^s)-f i) ∧ ∃ i, f (i+2^s)-f i≠0 := by
  induction r with
  | zero =>
    refine ⟨0,Nat.le_refl _,part 0 f p ?_⟩
    intro h; apply n;intro i
    induction i with
    | zero => rfl
    | succ i u => exact (h i).trans u
  | succ r ih =>
    by_cases q : Period (2^(r+1)) f
    · obtain ⟨s,m,g⟩:=ih q
      exact ⟨s,by omega,g⟩
    · exact ⟨r+1,Nat.le_refl _,part (r+1) f p q⟩

end Geodesics.Dyadic
