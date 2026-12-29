import Std

/-! Exact integer rounding in coefficient space. A vector can be an integer
polynomial, a row of a moment transform, or any sequence. No analytic library. -/
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Vec := Nat → Int

def tot : Nat → Vec → Int
  | 0, _ => 0
  | n+1, f => tot n f + f n

theorem ext {n : Nat} {f g : Vec} (h : ∀ i, i<n → f i=g i) : tot n f=tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tot,tot,ih (fun i p => h i (by omega)),h n (by omega)]

theorem monotone {n : Nat} {f g : Vec} (h : ∀ i, i<n → f i≤g i) : tot n f≤tot n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => rw [tot,tot];exact Int.add_le_add (ih (fun i u => h i (by omega))) (h n (by omega))

theorem nz {n : Nat} {f : Vec} (h : ∀ i, i<n → 0≤f i) : 0≤tot n f := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => rw [tot];exact Int.add_nonneg (ih (fun i u => h i (by omega))) (h n (by omega))

@[simp] theorem constant (n : Nat) (c : Int) : tot n (fun _ => c)=n*c := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem plus (n : Nat) (f g : Vec) : tot n (fun i => f i+g i)=tot n f+tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot,ih];omega

theorem scale (n : Nat) (c : Int) (f : Vec) : tot n (fun i => c*f i)=c*tot n f := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp only [tot,ih,Int.mul_add]

theorem interchange (n m : Nat) (f : Nat → Vec) :
    tot n (fun i => tot m (f i))=tot m (fun j => tot n (fun i => f i j)) := by
  induction n with
  | zero => simp only [tot,constant,Int.mul_zero]
  | succ n ih => simp only [tot,ih,plus]

theorem square (a : Int) : 0≤a*a := by
  rcases Int.le_total 0 a with h|h
  · exact Int.mul_nonneg h h
  · have b:=Int.mul_nonneg (show 0≤ -a by omega) (show 0≤ -a by omega)
    rw [Int.neg_mul_neg] at b;exact b

def energy (n : Nat) (x : Vec) : Int := tot n fun i => x i*x i
def dot (n : Nat) (x v : Vec) : Int := tot n fun i => x i*v i
def bump (x : Vec) (u : Int) (v : Vec) : Vec := fun i => x i+u*v i
def mag (a : Int) : Int := a.natAbs
def mass (n : Nat) (x : Vec) : Int := tot n fun i => mag (x i)

theorem positive (n : Nat) (x : Vec) : 0≤energy n x := nz (fun _ _ => square _)
theorem abs_nonneg (x : Int) : 0≤mag x := by unfold mag;omega
theorem mass_nonneg (n : Nat) (x : Vec) : 0≤mass n x := nz (fun _ _ => abs_nonneg _)
theorem sq_abs (x : Int) : mag x*mag x=x*x := by
  have : mag x=x ∨ mag x= -x := by unfold mag;omega
  rcases this with h|h <;> simp [h,Int.neg_mul_neg]

theorem abs_mul (a b : Int) : mag (a*b)=mag a*mag b := by
  simp [mag,Int.natAbs_mul]

theorem upper (n : Nat) (x : Vec) : energy n x ≤ mass n x*mass n x := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have u:=Int.mul_nonneg (mass_nonneg n x) (abs_nonneg (x n))
    change energy n x+x n*x n ≤ (mass n x+mag (x n))*(mass n x+mag (x n))
    rw [Int.add_mul,Int.mul_add,Int.mul_add,sq_abs,Int.mul_comm (mag _) (mass _ _)]
    omega

theorem scale_energy (n : Nat) (u : Int) (x : Vec) :
    energy n (fun i => u*x i)=u*u*energy n x := by
  unfold energy;rw [←scale];apply ext;intro i _;dsimp;ac_rfl

theorem bump_energy (n : Nat) (x : Vec) (u : Int) (v : Vec) :
    energy n (bump x u v)=energy n x+2*u*dot n x v+u*u*energy n v := by
  unfold energy dot;rw [←scale,←scale,←plus,←plus];apply ext;intro i _;unfold bump;grind

theorem cauchy (n : Nat) (x : Vec) : mass n x*mass n x ≤ n*energy n x := by
  let y : Vec := fun i => mag (x i)
  have ⟨h,e⟩ : mass n x=tot n y ∧ energy n y=energy n x := by
    refine ⟨rfl,?_⟩;unfold energy;apply ext;intro i _;exact sq_abs _
  have d (i : Nat) : 0 ≤ tot n (fun j => (y i-y j)*(y i-y j)) := nz fun _ _ => square _
  have g (i : Nat) : tot n (fun j => (y i-y j)*(y i-y j)) =
      n*(y i*y i)+(-2*y i)*tot n y+energy n y := by
    unfold energy;rw [←constant,←scale,←plus,←plus];apply ext;intro j _;grind
  have t:=nz (n:=n) (f:=fun i => n*(y i*y i)+(-2*tot n y)*y i+energy n y)
     (fun i _ => by rw [show -2*tot n y*y i= -2*y i*tot n y by ac_rfl,←g];exact d i)
  rw [plus,plus,scale,scale,constant] at t
  change 0 ≤ n*energy n y + -2*tot n y*tot n y + n*energy n y at t
  rw [h,←e];grind

end Geodesics.Trim
