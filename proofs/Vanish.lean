import Fire
namespace Geodesics.Cyclic
open Geodesics.Dyadic
set_option autoImplicit false

theorem plusminus (a b c : Int) : a-b+(b-c)=a-c := by omega

theorem translate (k j : Nat) (g : Seq) (i : Nat) :
    dif k (fun t => g (t+j)) i=dif k g (i+j) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [ds,ds _ g,ih,ih,show i+1+j=i+j+1 by omega]

theorem power (p : Nat) (pr : Prime p) (s : Nat) (g : Seq) (i : Nat) :
    (p:Int) ∣ dif (p^s) g i - (g (i+p^s)-g i) := by
  induction s generalizing g i with
  | zero => simp [dif]
  | succ s ih =>
    let h:=p^s
    let b : Seq := fun t => g (i+t*h)
    have many (j : Nat) (v : Nat) :
        (p:Int) ∣ dif (j*h) g (i+v*h)-dif j b v := by
      induction j generalizing v with
      | zero =>
        simp [dif,b]
      | succ j u =>
        have y:=ih (dif (j*h) g) (i+v*h)
        have t:=Int.dvd_add y (Int.dvd_sub (u (v+1)) (u v))
        rw [Nat.add_mul  v 1 h,Nat.one_mul,←Nat.add_assoc i] at t
        rw [Nat.succ_mul,Nat.add_comm _ h,compose,ds j]
        have eq (a b c d e : Int) : a-(b-c)+(b-d-(c-e))=a-(d-e):=by omega
        rw [eq] at t
        exact t
    have a:=Int.dvd_add (many p 0) (fermat p pr b 0)
    rw [plusminus] at a
    unfold b at a
    rw [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at a
    rw [Nat.pow_succ,Nat.mul_comm]
    exact a

theorem stable (k h : Nat) (f : Seq) (a : Period h f) : Period h (dif k f) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    intro i
    rw [ds,ds,show i+h+1=i+1+h by omega,ih,ih]

theorem persistent (k h m : Nat) (f : Seq) (u : 0<m) (a : Period m f)
    (no : ¬Period h f) : ¬Period h (dif k f) := by
  induction k with
  | zero => exact no
  | succ k ih =>
    intro e
    apply ih
    intro i
    let c:=dif k f (i+h)-dif k f i
    have same (j : Nat) : dif k f (i+j+h)-dif k f (i+j)=c := by
      induction j with
      | zero => rfl
      | succ j t =>
        have y:= e (i+j)
        rw [ds,ds] at y
        rw [←Nat.add_assoc]
        rw [show i+j+1+h=i+j+h+1 by omega];omega
    have walk (j : Nat) : dif k f (i+j*h)=dif k f i+(j:Int)*c := by
      induction j with
      | zero => simp
      | succ j t =>
        rw [Nat.succ_mul,←Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
        have:=same (j*h)
        omega
    have loop (j : Nat) : dif k f (i+j*m)=dif k f i := by
      induction j with
      | zero => simp
      | succ j t => rw [Nat.succ_mul,←Nat.add_assoc,stable k m f a,t]
    have z:=loop h
    rw [Nat.mul_comm,walk] at z
    have w : (m:Int)*c=0 := by omega
    have : c=0 :=Int.eq_of_mul_eq_mul_left (a:=(m:Int)) (by omega) (by rw [w,Int.mul_zero])
    unfold c at this;omega

/-- Each block of phi(p^(s+1)) differences makes the difference between
two entries a p^s step apart divisible by one more power of p. -/
theorem lift (p : Nat) (pr : Prime p) (s k n : Nat)
    (h : n*((p-1)*p^s) ≤ k) (f : Seq) (a : Period (p^(s+1)) f) (i : Nat) :
    (p:Int)^n ∣ dif k f (i+p^s) - dif k f i := by
  induction n generalizing f k with
  | zero => simp
  | succ n ih =>
    let w:=p^s
    let d:=(p-1)*w
    let F:=dif d f
    have hp:=pr.1
    have wpos : 0<w:=Nat.pow_pos (by omega)
    have q : p^(s+1)=w*p := Nat.pow_succ _ _
    have split : w+d=p^(s+1) := by
      unfold d
      rw [q,Nat.mul_comm w,Nat.add_comm,← Nat.succ_mul, show (p-1).succ=p by omega]
    have periodic:=stable d _ f a
    have step (x : Nat) : (p:Int) ∣ F (x+w)-F x := by
      have t:=power p pr (s+1) f x
      rw [a x,Int.sub_self,Int.sub_zero,←split,compose] at t
      have y:=power p pr s F x
      have e : dif w F x - (dif w F x-(F (x+w)-F x))=F (x+w)-F x := by omega
      rw [←e]
      exact Int.dvd_sub t y
    have span (x j : Nat) : (p:Int) ∣ F (x+j*w) - F x := by
      induction j with
      | zero => simp
      | succ j t =>
        rw [Nat.succ_mul,←Nat.add_assoc,←plusminus _ (F (x+j*w))]
        exact Int.dvd_add (step _) t
    let g : Seq := fun x => (F x-F (x%w))/(p:Int)
    have scale (x : Nat) : (p:Int)*g x=F x-F (x%w) := by
      apply Int.mul_ediv_cancel'
      have z:=span (x%w) (x/w)
      rw [Nat.mul_comm (x/w),Nat.mod_add_div] at z
      exact z
    have hz : Period (p^(s+1)) g := by
      intro x;unfold g
      have s0 : F (x+p^(s+1))=F x := periodic x
      rw [s0,q,Nat.add_mul_mod_self_left]
    have first (x : Nat) : (p:Int)*(g (x+w)-g x)=F (x+w)-F x := by
      rw [Int.mul_sub,scale,scale,Nat.add_mod_right];omega
    rw [Nat.succ_mul] at h
    change n*d+d ≤ k at h
    have c:=ih (k-d) (by change n*d≤k-d;omega) g hz
    have eq : dif k f (i+w)-dif k f i =
        (p:Int)*(dif (k-d) g (i+w)-dif (k-d) g i) := by
      conv => lhs;rw [←Nat.sub_add_cancel (show d≤k by omega),compose]
      change dif (k-d) F (i+w)-dif (k-d) F i = _
      rw [← shifted,← shifted (k-d) w g,← scaled]
      exact congrArg (fun v => dif (k-d) v i) (funext first).symm
    rw [Int.pow_succ,Int.mul_comm ((p:Int)^n),eq]
    exact Int.mul_dvd_mul_left _ c
end Geodesics.Cyclic
