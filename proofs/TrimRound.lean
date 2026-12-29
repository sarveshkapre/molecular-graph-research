import TrimEnergy
/-! Rounding a rational linear combination in an affine lattice.
All comparisons are integral. The theorem preserves arbitrary invariants that
are stable under adding integer multiples of the allowed directions. -/
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem adjacent (a b D r : Int) (p : 0<D) (q : 0≤r) (s : r<D) (e : 0≤b) :
    4*(2*(-r)*a+(-r)*(-r)*b)≤D*D*b ∨ 4*(2*(D-r)*a+(D-r)*(D-r)*b)≤D*D*b := by
  by_cases u : r=0
  · subst r
    left
    have h:=Int.mul_nonneg (square D) e
    simp only [Int.neg_zero,Int.mul_zero,Int.zero_mul,Int.zero_add];exact h
  by_cases v : 4*(2*(-r)*a+(-r)*(-r)*b)≤D*D*b
  · exact Or.inl v
  right
  apply Int.le_of_not_gt
  intro bad
  have j:=Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge v) (show 0<D-r by omega)
  have k:=Int.mul_lt_mul_of_pos_left bad (show 0<r by omega)
  have h:=Int.mul_nonneg (Int.mul_nonneg (show 0≤D by omega) e) (square (D-2*r))
  have neg : 0 < (D-r)*(4*(2*(-r)*a+(-r)*(-r)*b)-D*D*b)+
      r*(4*(2*(D-r)*a+(D-r)*(D-r)*b)-D*D*b) := by
    rw [Int.mul_sub,Int.mul_sub];omega
  have eq : (D-r)*(4*(2*(-r)*a+(-r)*(-r)*b)-D*D*b)+
      r*(4*(2*(D-r)*a+(D-r)*(D-r)*b)-D*D*b) = -(D*b*((D-2*r)*(D-2*r))) := by grind
  rw [eq] at neg;omega

theorem choose_step (n : Nat) (D c : Int) (x v : Vec) (p : 0<D) :
    ∃ q : Int, 4*energy n (bump x (D*q-c) v)≤4*energy n x+D*D*energy n v := by
  let r:=c%D
  have h : D*(c/D)-c= -r := by
    have := Int.emod_add_mul_ediv c D;unfold r;omega
  rcases adjacent (dot n x v) (energy n v) D r p (Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ p) (positive n v) with a|a
  · refine ⟨c/D, ?_⟩
    rw [h,bump_energy];omega
  · refine ⟨c/D+1, ?_⟩
    rw [show D*(c/D+1)-c=D-r by rw [Int.mul_add,Int.mul_one];omega,bump_energy];omega

def approx (h : Nat) (D : Int) (x w : Vec) (v : Nat → Vec) : Vec :=
  fun i => D*x i+tot h (fun j => w j*v j i)

/-- A deterministic integral vector in the same affine lattice, with the
sum of squares increase bounded by a quarter of the total directional energy. -/
theorem rounding (n h : Nat) (D : Int) (x w : Vec) (v : Nat → Vec)
    (P : Vec → Prop) (p : 0<D) (good : P x)
    (closed : ∀ j, j<h → ∀ z u, P z → P (bump z u (v j))) :
    ∃ y, P y ∧ 4*(D*D*energy n y) ≤
      4*energy n (approx h D x w v)+ D*D*tot h (fun j => energy n (v j)) := by
  induction h generalizing x with
  | zero =>
    refine ⟨x,good,?_⟩
    have z : approx 0 D x w v=(fun i => D*x i) := by funext i;simp [approx,tot]
    rw [z,scale_energy,tot,Int.mul_zero,Int.add_zero];exact Int.le_refl _
  | succ h ih =>
    let a:=approx (h+1) D x w v
    obtain ⟨q,b⟩:=choose_step n D (w h) a (v h) p
    obtain ⟨y,ok,u⟩:=ih (bump x q (v h)) (closed h (by omega) x q good)
       (fun i s => closed i (by omega))
    have eq : approx h D (bump x q (v h)) w v=bump a (D*q-w h) (v h) := by
      funext i;simp only [a,approx,bump,tot];grind
    rw [eq] at u
    refine ⟨y,ok,?_⟩
    rw [tot,Int.mul_add]
    unfold a at b u
    omega

#print axioms rounding
end Geodesics.Trim
