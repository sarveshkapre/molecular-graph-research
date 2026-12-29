import TrimSmooth
/-! A bound on m-fold partial summation with no factorial estimates.
Group the coefficients into rows of width K. On a grid of r rows and m
integrations the mass obeys a Pascal inequality, of cost at most 2^(r+m). -/
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem mono_mass {n m : Nat} (x : Vec) (h : n≤m) : mass n x≤mass m x := by
  induction m with
  | zero => have a : n=0 := by omega
            subst n;exact Int.le_refl _
  | succ m ih =>
    by_cases y : n=m+1
    · rw [y];exact Int.le_refl _
    have t:=ih (by omega)
    change _ ≤ mass m x+mag (x m)
    have :=abs_nonneg (x m);omega

theorem mass_eq {n m : Nat} {x : Vec} (f : Fits n x) (h : n≤m) : mass m x=mass n x := by
  induction m with
  | zero => have z : n=0 := by omega
            subst n;rfl
  | succ m ih =>
    by_cases v : n=m+1
    · rw [v]
    change mass m x+mag (x m)=_
    rw [ih (by omega),f _ (by omega),show mag 0=0 from rfl,Int.add_zero]

theorem extract (x : Vec) (n : Nat) : mag (x n)≤mass (n+1) (der x) := by
  induction n with
  | zero =>
    change mag (x 0)≤0+mag (x 0-0)
    simp
  | succ n ih =>
    have h : mag (x (n+1))≤mag (x n)+mag (x (n+1)-x n) := by unfold mag;omega
    change _≤mass (n+1) (der x)+mag (x (n+1)-x n)
    omega

theorem block (x : Vec) (n K : Nat) :
    mass (n+K) x≤mass n x+K*mass (n+K) (der x) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e:=extract x (n+K)
    have u:=Int.mul_le_mul_of_nonneg_left (mono_mass (der x) (Nat.le_succ (n+K))) (show 0≤(K:Int) by omega)
    rw [Nat.add_succ,Int.natCast_succ,Int.add_mul,Int.one_mul]
    change mass (n+K) x+mag (x (n+K)) ≤ mass n x + ((K:Int)*mass (n+K+1) (der x)+mass (n+K+1) (der x))
    change (K:Int)*mass (n+K) (der x)≤K*mass (n+K+1) (der x) at u
    omega

theorem integrate (x : Vec) (K r m : Nat) :
    mass (r*K) x≤2^(r+m)*(K:Int)^m*mass (r*K) (jet m x) := by
  induction m generalizing x r with
  | zero =>
    have h : 1≤(2:Int)^r := Int.pow_pos (by decide)
    simpa [jet] using Int.mul_le_mul_of_nonneg_right h (mass_nonneg (r*K) x)
  | succ m ih =>
    induction r with
    | zero => simp [mass,tot]
    | succ r hr =>
      have p:=block x (r*K) K
      rw [←Nat.succ_mul] at p
      have u:=ih (der x) (r+1)
      rw [jet_der] at u
      change mass ((r+1)*K) (der x)≤2^((r+1)+m)*(K:Int)^m*mass ((r+1)*K) (jet (m+1) x) at u
      let b:=(2:Int)^(r+(m+1))*(K:Int)^(m+1)
      let y:= jet (m+1) x
      have v:=Int.mul_le_mul_of_nonneg_left (mono_mass y (Nat.mul_le_mul_right K (Nat.le_succ r)))
                (show 0≤b by unfold b;exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by omega)))
      have first : mass (r*K) x ≤ b*mass ((r+1)*K) y := Int.le_trans hr v
      have second : (K:Int)*mass ((r+1)*K) (der x)≤ b*mass ((r+1)*K) y := by
        have c:=Int.mul_le_mul_of_nonneg_left u (show 0≤(K:Int) by omega)
        unfold b y
        rw [show r+(m+1)=(r+1)+m by omega,Int.pow_succ (K:Int)]
        apply Int.le_trans c;exact Int.le_of_eq (by ac_rfl)
      rw [show r+1+(m+1)=(r+(m+1))+1 by omega,Int.pow_succ (2:Int)]
      have eq : (2:Int)^(r+(m+1))*2*(K:Int)^(m+1)*mass ((r+1)*K) (jet (m+1) x) =
          2*(b*mass ((r+1)*K) y) := by unfold b y;ac_rfl
      rw [eq];apply Int.le_trans p;rw [show ∀ x : Int, 2*x=x+x by intro x;omega];exact Int.add_le_add first second

#print axioms integrate
end Geodesics.Trim
