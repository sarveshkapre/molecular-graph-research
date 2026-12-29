import TrimHull
/-! The two branches stand for a box average and its complement, without
denominators. The size bound is integral and uniform over all input vectors. -/
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem jet_box (L k : Nat) (x : Vec) : jet k (box L x)=box L (jet k x) := by
  induction k with
  | zero => rfl
  | succ k t => rw [jet,t,der_box,jet]
theorem jet_rest (L k : Nat) (x : Vec) : jet k (rest L x)=rest L (jet k x) := by
  induction k with
  | zero => rfl
  | succ k t =>
    rw [jet,t,jet]
    unfold rest
    rw [der_sub,der_box,show der (mul (L:Int) (jet k x))=mul L (der (jet k x)) by
       unfold der;rw [up_mul];funext i;simp only [mul,sub,Int.mul_sub]]
theorem first (L k : Nat) (x : Vec) :
    jet k (sub x (roll L x))=box L (jet (k+1) x) := by
  rw [←box_der,jet_box,jet_der,jet]
theorem bound_split (a b c p L : Int)
    (h : a≤2*c) (u : b≤2*L*c) (v : 0≤p) (w : 0≤L) :
    p*L*a+p*b≤p*4*L*c := by
  have s:=Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg v w)
  have t:=Int.mul_le_mul_of_nonneg_left u v
  have e : p*L*(2*c)+p*(2*L*c)=p*4*L*c := by grind
  omega

theorem smooth (n L m a t : Nat) (x : Vec) (h : a+t=m) :
    ∃ y, Hull (jet t (jet a x)) (m*L) y ∧
      mass n (add (mul ((L:Int)^m) (jet a x)) y)≤4^m*(L:Int)^t*mass n x := by
  induction m generalizing a t x with
  | zero =>
    have z : a=0 := by omega
    have z' : t=0 := by omega
    subst a;subst t
    refine ⟨nilv,Hull.none _ _,?_⟩
    simp [jet,show add (mul 1 x) nilv=x by funext i;simp [mul,add,nilv]]
  | succ m ih =>
    cases t with
    | zero =>
      refine ⟨mul (-((L:Int)^(m+1))) (jet a x),(Hull.any _ _).times _,?_⟩
      rw [show add (mul ((L:Int)^(m+1)) (jet a x)) (mul (-((L:Int)^(m+1))) (jet a x))=nilv
           by funext i;simp [add,mul,nilv,Int.neg_mul];omega,zero_mass]
      exact Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by omega))) (mass_nonneg _ _)
    | succ t =>
      cases a with
      | zero =>
        refine ⟨nilv,Hull.none _ _,?_⟩
        have z : t=m := by omega
        subst t
        rw [jet,show ∀ f, add f nilv=f by intro f;funext i;simp [add,nilv],mul_mass]
        have u : 0≤(L:Int)^(m+1) := Int.pow_nonneg (by omega)
        rw [show mag ((L:Int)^(m+1))=(L:Int)^(m+1) by unfold mag;omega]
        have v : 1≤(4:Int)^(m+1) := Int.pow_pos (by decide)
        exact Int.mul_le_mul_of_nonneg_right
          (by simpa using Int.mul_le_mul_of_nonneg_right v u) (mass_nonneg _ _)
      | succ a =>
        let f:=jet (a+1) x
        let g:=jet (t+1) f
        obtain ⟨y,hy,p⟩:=ih a (t+1) (sub x (roll L x)) (by omega)
        obtain ⟨z,hz,q⟩:=ih (a+1) t (rest L x) (by omega)
        rw [first,jet_box] at hy
        rw [jet_rest,jet_rest] at hz
        obtain ⟨v,hv,ve⟩:=Hull.res (jet t f) L
        have r : Hull g L (rest L (jet t f)) := by
          rw [ve];exact hv.deriv
        have s:= (Hull.sumBox g L).comp hy
        have b:=r.comp hz
        rw [first] at p
        rw [jet_rest] at q
        refine ⟨add y z,?_,?_⟩
        · rw [Nat.succ_mul,Nat.add_comm (m*L) L];exact s.plus b
        have eq : add (mul ((L:Int)^(m+1)) f) (add y z)=
            add (add (mul ((L:Int)^m) (box L f)) y) (add (mul ((L:Int)^m) (rest L f)) z) := by
          funext i;simp only [mul,add,rest,sub,Int.pow_succ];grind
        change mass n (add (mul ((L:Int)^(m+1)) f) (add y z))≤_
        rw [eq];apply Int.le_trans (add_mass ..)
        apply Int.le_trans (Int.add_le_add p q)
        rw [Int.pow_succ (L:Int) t,Int.pow_succ (4:Int)]
        have hm:=Int.le_trans (sub_mass n x (roll L x)) (Int.add_le_add (Int.le_refl _) (roll_mass n L x))
        have S:=bound_split _ _ _ ((4:Int)^m*(L:Int)^t) L (show mass n (sub x (roll L x))≤2*mass n x by omega)
           (rest_mass n L x) (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by omega))) (by omega)
        rw [←Int.mul_assoc,show (4:Int)^m*4*((L:Int)^t*L)*mass n x=4^m*(L:Int)^t*4*L*mass n x by ac_rfl]
        exact S

#print axioms smooth
end Geodesics.Trim
