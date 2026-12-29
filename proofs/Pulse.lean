import Dyadic
namespace Geodesics.Dyadic
open Parity FiniteDiff
set_option autoImplicit false

def ramp (m n : Nat) : Int := ((n/m:Nat):Int)
def pulse (m : Nat) : Seq := fun n => ramp m (n+1)-ramp m n
def periodMass : Nat → Seq → Int
 | 0,_ => 0
 | n+1,f => periodMass n f + f n

theorem ramp_shift (m n : Nat) (p : 0<m) : ramp m (n+m)=ramp m n+1 := by
  unfold ramp;rw [Nat.add_div_right n p,Int.natCast_succ]

theorem pulse_small (m : Nat) (p : 0<m) (n : Nat) : pulse m n=0 ∨ pulse m n=1 := by
  have y:=Nat.div_le_div_right (c:=m) (show n≤n+1 by omega)
  have t:=Nat.div_le_div_right (c:=m) (show n+1≤n+m by omega)
  rw [Nat.add_div_right n p] at t
  unfold pulse ramp;omega

theorem pulse_period (m : Nat) (p : 0<m) : Period m (pulse m) := by
  intro i
  unfold pulse;rw [show i+m+1=i+1+m by omega,ramp_shift m _ p,ramp_shift m _ p];omega

theorem pulse_add (m k n : Nat) :
    periodMass k (fun i => pulse m (i+n))=ramp m (n+k)-ramp m n := by
  induction k with
  | zero => simp [periodMass]
  | succ k ih =>
    rw [periodMass,ih,Nat.add_comm k n,pulse,←Nat.add_assoc];omega

theorem mass_constant (f : Seq) (same : ∀ i, f i=f 0) (m : Nat) :
    periodMass m f=(m:Int)*f 0 := by
  induction m with
  | zero => simp [periodMass]
  | succ m ih => rw [periodMass,ih,same m,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem plus (g f : Seq) (c : Int) (m : Nat) :
    periodMass m (fun n => c*g n + f n)=c*periodMass m g + periodMass m f := by
  induction m with
  | zero => simp [periodMass]
  | succ m ih => rw [periodMass,ih,periodMass,periodMass,Int.mul_add];omega

def profile (m : Nat) (s : Series) : Seq :=
  fun i => (s.map fun z => z.2*pulse m (i+z.1)).sum

theorem prof_cons (m n : Nat) (w : Int) (s : Series) :
    profile m ((n,w)::s)=fun i => w*pulse m (i+n)+profile m s i := rfl
theorem prof_add (m : Nat) (s t : Series) (i : Nat) :
    profile m (s++t) i=profile m s i+profile m t i := by simp [profile]

theorem periodic (m : Nat) (p : 0<m) (s : Series) : Period m (profile m s) := by
  intro i
  induction s with
  | nil => rfl
  | cons z t ih =>
    rcases z with ⟨n,w⟩
    change w*pulse m (i+m+n)+profile m t (i+m)=w*pulse m (i+n)+profile m t i
    rw [show i+m+n=i+n+m by omega,pulse_period m p,ih]

theorem total (m : Nat) (p : 0<m) (s : Series) :
    periodMass m (profile m s)=ff s 0 := by
  induction s with
  | nil =>
    have z (n : Nat) : periodMass n (profile m [])=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [periodMass,ih];rfl
    exact z m
  | cons z t ih =>
    rcases z with ⟨n,w⟩
    rw [prof_cons,plus (fun i => pulse m (i+n)),pulse_add,ramp_shift m n p,ih]
    change w*(_-_)+ff t 0=w*1+ff t 0;grind

theorem pre (m : Nat) (w : Int) (n i : Nat) :
    profile m (prefixSum w n) (i+1)-profile m (prefixSum w n) i=
      w*(pulse m (i+n)-pulse m i) := by
  induction n with
  | zero => simp [prefixSum,profile]
  | succ n ih =>
    simp only [prefixSum,prof_cons,show i+1+n=i+(n+1) by omega]
    rw [Int.mul_sub] at ih ⊢;omega

theorem projected (m : Nat) (s : Series) (i : Nat) :
    profile m (reduce s) (i+1)-profile m (reduce s) i=
       profile m s i-ff s 0*pulse m i := by
  induction s with
  | nil => simp [profile,ff,reduce]
  | cons z t ih =>
    rcases z with ⟨n,w⟩
    rw [reduce,prof_add,prof_add]
    change _=w*pulse m (i+n)+profile m t i-(w*1+ff t 0)*pulse m i
    have r:=pre m w n i
    rw [Int.mul_sub] at r
    rw [Int.add_mul,Int.mul_one];omega

/-- Integer Taylor quotient at one, pushed to a cyclic grid. -/
theorem quotient (s : Series) (k : Nat) (a : Int) (m : Nat) (p : 0<m)
    (lo : ∀ j, j<k → ff s j=0) (hi : ff s k=fac k*a) :
    ∃ f : Seq, Period m f ∧ periodMass m f=a ∧ dif k f=profile m s := by
  induction k generalizing s with
  | zero =>
    refine ⟨profile m s,periodic m p _,?_,rfl⟩
    rw [total m p,hi,fac,Int.one_mul]
  | succ k ih =>
    have old (i : Nat) (h : i<k) : ff (reduce s) i=0 := by
      have e:=lo (i+1) (by omega)
      rw [lower] at e
      exact Int.eq_of_mul_eq_mul_left (a:=(i:Int)+1) (by omega) (by rw [Int.mul_zero,e])
    rw [lower,fac,Int.mul_assoc] at hi
    obtain ⟨f,t,u,y⟩:=ih (reduce s) old (Int.eq_of_mul_eq_mul_left (by omega) hi)
    refine ⟨f,t,u,?_⟩
    funext i;rw [ds,y,projected,lo 0 (by omega),Int.zero_mul,Int.sub_zero]

end Geodesics.Dyadic
