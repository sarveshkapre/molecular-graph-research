import TrimRound
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1000000

def Fits (n : Nat) (x : Vec) := ∀ i, n≤i → x i=0
def nilv : Vec := fun _ => 0
def mul (a : Int) (x : Vec) : Vec := fun i => a*x i
def add (x y : Vec) : Vec := fun i => x i+y i
def sub (x y : Vec) : Vec := fun i => x i-y i
def up (x : Vec) : Vec
 | 0 => 0
 | i+1 => x i
def roll : Nat → Vec → Vec
 | 0, x => x
 | n+1, x => up (roll n x)
def der (x : Vec) := sub x (up x)
def jet : Nat → Vec → Vec
 | 0, x => x
 | n+1, x => der (jet n x)
def box : Nat → Vec → Vec
 | 0, _ => nilv
 | n+1, x => add x (up (box n x))
def rest (L : Nat) (x : Vec) := sub (mul L x) (box L x)

variable {n m : Nat} {x y : Vec}
theorem Fits.wide (h : Fits n x) (q : n≤m) : Fits m x :=
  fun i p => h i (by omega)
theorem Fits.raise (h : Fits n x) : Fits (n+1) (up x) := by
  intro i z;cases i with
  | zero => omega
  | succ i => exact h i (by omega)
theorem Fits.plus (h : Fits n x) (p : Fits n y) : Fits n (add x y) := by
  intro i z;simp [add,h i z,p i z]
theorem Fits.minus (h : Fits n x) (p : Fits n y) : Fits n (sub x y) := by
  intro i z;simp [sub,h i z,p i z]
theorem Fits.scale (h : Fits n x) (a : Int) : Fits n (mul a x) := by
  intro i z;simp [mul,h i z]
theorem Fits.step (h : Fits n x) : Fits (n+1) (der x) :=
  (h.wide (by omega)).minus h.raise
theorem Fits.diff (h : Fits n x) (k : Nat) : Fits (n+k) (jet k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.step
theorem Fits.shift (h : Fits n x) (k : Nat) : Fits (n+k) (roll k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.raise

theorem zero_mass (n : Nat) : mass n nilv=0 := by simp [mass,nilv,mag]
theorem mul_mass (n : Nat) (a : Int) (f : Vec) :
    mass n (mul a f)=mag a*mass n f := by
  unfold mass;rw [←scale];apply ext;intro i _;exact abs_mul a (f i)

theorem add_mass (n : Nat) (f g : Vec) : mass n (add f g)≤mass n f+mass n g := by
  unfold mass;rw [←plus];apply monotone;intro i _;unfold add mag;omega
theorem sub_mass (n : Nat) (f g : Vec) : mass n (sub f g)≤mass n f+mass n g := by
  unfold mass;rw [←plus];apply monotone;intro i _;unfold sub mag;omega

theorem tot_up (n : Nat) (f : Vec) : tot (n+1) (up f)=tot n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => a+f n) ih
theorem up_mass (n : Nat) (f : Vec) : mass n (up f)≤mass n f := by
  have h : (fun i => mag (up f i))=up (fun i => mag (f i)) := by funext i;cases i <;> rfl
  cases n with
  | zero => exact Int.le_refl _
  | succ n =>
    unfold mass;rw [h,tot_up]
    change mass n f ≤ mass n f+mag (f n)
    have :=abs_nonneg (f n);omega
theorem up_energy (n : Nat) (f : Vec) : energy n (up f)≤energy n f := by
  have h : (fun i => up f i*up f i)=up (fun i => f i*f i) := by funext i;cases i <;> rfl
  cases n with
  | zero => exact Int.le_refl _
  | succ n =>
    unfold energy;rw [h,tot_up]
    change energy n f ≤ energy n f+f n*f n
    have :=square (f n);omega
theorem roll_energy (n k : Nat) (f : Vec) : energy n (roll k f)≤energy n f := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih => exact Int.le_trans (up_energy _ _) ih
theorem roll_mass (n k : Nat) (f : Vec) : mass n (roll k f)≤mass n f := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih => exact Int.le_trans (up_mass _ _) ih
theorem box_mass (n L : Nat) (f : Vec) : mass n (box L f)≤L*mass n f := by
  induction L with
  | zero => rw [box,zero_mass];simp
  | succ L ih =>
    have u:=up_mass n (box L f)
    have v:=add_mass n f (up (box L f))
    rw [box,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
theorem rest_mass (n L : Nat) (f : Vec) : mass n (rest L f)≤2*L*mass n f := by
  have z:=sub_mass n (mul L f) (box L f)
  rw [mul_mass,show mag L=(L:Int) by unfold mag;omega] at z
  have :=box_mass n L f;unfold rest;rw [Int.mul_assoc];omega

theorem up_add (x y : Vec) : up (add x y)=add (up x) (up y) := by funext i;cases i<;>rfl
theorem up_sub (x y : Vec) : up (sub x y)=sub (up x) (up y) := by funext i;cases i<;>rfl
theorem up_mul (a : Int) (x : Vec) : up (mul a x)=mul a (up x) := by
  funext i;cases i with
  | zero => exact (Int.mul_zero _).symm
  | succ => rfl
theorem der_up (x : Vec) : der (up x)=up (der x) := by unfold der;rw [up_sub]
theorem der_add (x y : Vec) : der (add x y)=add (der x) (der y) := by
  unfold der;rw [up_add];funext i;simp only [sub,add];omega
theorem der_sub (x y : Vec) : der (sub x y)=sub (der x) (der y) := by
  unfold der;rw [up_sub];funext i;unfold sub;omega
theorem jet_roll (n j : Nat) (x : Vec) : jet n (roll j x)=roll j (jet n x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [roll,roll,←ih]
    generalize roll j x=y
    clear ih
    induction n with
    | zero => rfl
    | succ n t => rw [jet,jet,t,der_up]
theorem jet_join (n j : Nat) (x : Vec) : jet (j+n) x=jet n (jet j x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,jet,jet,ih]
theorem jet_der (n : Nat) (x : Vec) : jet n (der x)=der (jet n x) := by
  rw [show der x=jet 1 x from rfl,←jet_join,Nat.add_comm,jet]
theorem box_der (L : Nat) (x : Vec) : box L (der x)=sub x (roll L x) := by
  induction L with
  | zero => funext i;simp [box,roll,sub,nilv]
  | succ L ih =>
    rw [box,ih,roll,up_sub];funext i;unfold add der sub;omega
theorem der_box (L : Nat) (x : Vec) : der (box L x)=box L (der x) := by
  induction L with
  | zero => funext i;cases i <;>rfl
  | succ L ih => rw [box,box,der_add,der_up,ih]
theorem boxed (n L : Nat) (x : Vec) : mass n (box L (der x))≤2*mass n x := by
  rw [box_der];have :=sub_mass n x (roll L x);have :=roll_mass n L x;omega
end Geodesics.Trim
