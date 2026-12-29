import TrimBlocks
/-! Turning the rational approximation into an integer witness of small mass. -/
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1250000

def Flat (n : Nat) (p : Vec) := Fits n p ∧ ∀ i, mag (p i)≤1
variable {n m : Nat} {p : Vec}
theorem Flat.cost (h : Flat n p) : mass n p≤ (n:Int) := by
  have t:=monotone (n:=n) (f:=fun i => mag (p i)) (g:=fun _ => 1) (fun i _ => h.2 i)
  simpa only [constant,Int.mul_one,mass] using t

theorem Flat.squares (h : Flat n p) : energy m p≤ (m:Int) := by
  have t:=monotone (n:=m) (f:=fun i => p i*p i) (g:=fun _ => 1)
    (fun i _ => by
      rw [←sq_abs]
      have e:=h.2 i
      have d:=abs_nonneg (p i)
      have : mag (p i)=0 ∨ mag (p i)=1 := by omega
      rcases this with a|a <;> simp [a])
  simpa only [constant,Int.mul_one,energy] using t

theorem cleanup {D n x j h : Int} (q : 0<D) (v : 0≤n)
    (e : h≤n) (a : j≤D*n*(D*n))
    (b : 4*(D*D*x) ≤ 4*j+D*D*(h*n)) : x ≤ 2*n*n := by
  have u:=Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right e v) (square D)
  have f : 4*(D*D*x) ≤ 4*(D*D*(2*n*n)) := by
    have pos:=Int.mul_nonneg (square D) (square n)
    have eq : 4*(D*D*(2*n*n)) = 4*(D*n*(D*n))+D*D*(n*n)+3*(D*D*(n*n)) := by grind
    rw [eq];omega
  exact Int.le_of_mul_le_mul_left
    (Int.le_of_mul_le_mul_left f (by decide : (0:Int)<4)) (Int.mul_pos q q)

theorem round_cost (n h : Nat) (x p z : Vec) (D : Int) (Good : Vec → Prop)
    (bound : h<n) (q : 0<D) (hz : Hull p h z) (base : Good x)
    (closed : ∀ j, j<h+1 → ∀ y c, Good y → Good (bump y c (roll j p)))
    (small : mass n (add (mul D x) z)≤D*n)
    (flat : energy n p≤n) :
    ∃ y, Good y ∧ mass n y*mass n y≤2*(n:Int)^3 := by
  obtain ⟨w,rfl⟩:=hz.collect
  obtain ⟨y,ok,R⟩:=rounding n (h+1) D x w (fun i => roll i p) Good q base closed
  let a:=approx (h+1) D x w (fun i => roll i p)
  have s : mass n a≤D*n:=small
  have e : energy n a≤D*n*(D*n) := by
    apply Int.le_trans (upper _ _)
    exact Int.mul_le_mul s s (mass_nonneg _ _) (Int.mul_nonneg (by omega) (by omega))
  have u:=monotone (n:=h+1) (f:=fun i => energy n (roll i p)) (g:=fun _ => (n:Int))
     (fun i _ => Int.le_trans (roll_energy _ _ _) flat)
  rw [constant] at u
  have b:=Int.mul_le_mul_of_nonneg_left u (square D)
  have g:=cleanup (x:=energy n y) (h:=((h+1:Nat):Int)) q (show 0≤(n:Int) by omega)
    (by omega) e (Int.le_trans R (Int.add_le_add (Int.le_refl _) b))
  refine ⟨y,ok,Int.le_trans (cauchy n y) ?_⟩
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left g (show 0≤(n:Int) by omega))
  exact Int.le_of_eq (by rw [Int.pow_succ,Int.pow_succ,Int.pow_one];ac_rfl)

def Budget (K L m t : Nat) :=
  4^m*(L:Int)^t*(2^(m+m)*(K:Int)^m)≤(L:Int)^m

theorem compressed (m a t K L : Nat) (x : Vec) (Good : Vec → Prop)
    (e : a+t=m) (w : Budget K L m t) (pos : 0<L) (d : 0<m*K)
    (b : Fits (m*K) x) (h : Flat (m*K) (jet m x)) (v : Good (jet a x))
    (stable : ∀ j, j<m*L+1 → ∀ y c, Good y → Good (bump y c (roll j (jet m x)))) :
    ∃ y, Good y ∧ mass (m*K+m*L) y*mass (m*K+m*L) y≤2*(((m*K+m*L:Nat):Int)^3) := by
  let n:=m*K+m*L
  obtain ⟨z,hz,hb⟩:=smooth n L m a t x e
  rw [←jet_join,e] at hz
  have D : 0<(L:Int)^m := Int.pow_pos (by omega)
  refine round_cost n (m*L) _ _ z _ Good (by unfold n;omega) D hz v stable ?_ h.squares
  have q:=integrate x K m m
  have eq := mass_eq (m:=n) b (by unfold n;omega)
  rw [eq] at hb
  have p:=Int.mul_le_mul_of_nonneg_left q
     (show 0≤(4:Int)^m*(L:Int)^t from Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by omega)))
  apply Int.le_trans hb;apply Int.le_trans p
  rw [←Int.mul_assoc]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right w (mass_nonneg _ _))
  exact Int.mul_le_mul_of_nonneg_left (Int.le_trans h.cost (by unfold n;omega)) (by omega)

#print axioms compressed
end Geodesics.Trim
