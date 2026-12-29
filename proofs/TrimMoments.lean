import TrimLight
import Factorial

/-! Difference operators and honest first nonvanishing moments at every offset. -/
namespace Geodesics.Trim
open FiniteDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000

def fm (n : Nat) (x : Vec) (s : Int) (e : Nat) :=
   tot n (fun i => x i*fall ((i:Int)+s) e)
def pm (n : Nat) (x : Vec) (s : Int) (e : Nat) :=
   tot n (fun i => x i*((i:Int)+s)^e)
def Exact (q : Nat → Int) (m : Nat) : Prop :=
  (∀ e, e<m → q e=0) ∧ q m≠0
theorem triangular (n : Nat) (x : Vec) (s : Int) (k : Nat)
    (h : ∀ i, i<k → pm n x s i=0) : fm n x s k=pm n x s k := by
  let b : Nat → Pyrene.Bins := fun a => (List.range a).map (fun i : Nat => ((i:Int)+s,x i))
  have ev (a e : Nat) : falling (b a) e=fm a x s e ∧ Pyrene.moment (b a) e=pm a x s e := by
    induction a with
    | zero => exact ⟨rfl,rfl⟩
    | succ a ih =>
      have eq : b (a+1)=b a++[((a:Int)+s,x a)] := by simp [b,List.range_succ]
      rw [eq]
      have t : falling (b a++[((a:Int)+s,x a)]) e=falling (b a) e+x a*fall ((a:Int)+s) e := by
        simp [falling]
      rw [t,ih.1,Pyrene.mom_add,ih.2]
      constructor
      · rfl
      · simp [Pyrene.moment,pm,tot]
  rw [←(ev n k).1,←(ev n k).2]
  exact FiniteDiff.triangular _ _ fun i hi => by rw [(ev n i).2,h _ hi]

theorem match_exact (n : Nat) (x : Vec) (s : Int) (k : Nat) :
    Exact (pm n x s) k ↔ Exact (fm n x s) k := by
  constructor
  · rintro ⟨u,v⟩
    exact ⟨fun i p => by rw [triangular n x s i (fun j q => u j (by omega)),u i p],
       fun w => v (by rw [←triangular n x s k u,w])⟩
  · rintro ⟨a,b⟩
    have t (i : Nat) (p : i<k) : pm n x s i=0 := by
      induction i using Nat.strongRecOn with
      | ind i ih => rw [←triangular n x s i (fun j q => ih j q (by omega)),a i p]
    exact ⟨t,by rw [←triangular n x s k t];exact b⟩

variable {x y : Vec} {n k b : Nat}
theorem tot_end (h : Fits n x) (p : n≤b) : tot b x=tot n x := by
  induction b with
  | zero => have v : n=0:=by omega
            subst n;rfl
  | succ b ih =>
    by_cases v : n=b+1
    · rw [v]
    rw [tot,ih (by omega),h _ (by omega),Int.add_zero]

theorem fm_end (h : Fits n x) (p : n≤b) (s : Int) (e : Nat) : fm b x s e=fm n x s e := by
  apply tot_end _ p
  intro i hi;simp only [h i hi,Int.zero_mul]

theorem fm_up (x : Vec) (n e : Nat) (s : Int) :
    fm (n+1) (up x) s e=fm n x (s+1) e := by
  have q : (fun i => up x i*fall ((i:Int)+s) e) =up (fun i => x i*fall ((i:Int)+(s+1)) e) := by
    funext i
    cases i with
    | zero => simp [up]
    | succ i => simp only [up,Int.natCast_succ,show (i:Int)+1+s=i+(s+1) by omega]
  unfold fm;rw [q,tot_up]

theorem fm_sub (n e : Nat) (s : Int) (x y : Vec) :
    fm n (sub x y) s e=fm n x s e-fm n y s e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fm n (sub x y) s e+(x n-y n)*fall ((n:Int)+s) e=
      (fm n x s e+x n*fall ((n:Int)+s) e)-(fm n y s e+y n*fall ((n:Int)+s) e)
    rw [ih,Int.sub_mul];omega

theorem fm_zero (n : Nat) (x : Vec) (s : Int) : fm n x s 0=tot n x := by simp [fm,fall]
theorem der_zero (h : Fits n x) (s : Int) : fm (n+1) (der x) s 0=0 := by
  rw [der,fm_sub,fm_up,fm_end h (by omega),fm_zero,fm_zero];omega
theorem der_step (h : Fits n x) (e : Nat) (s : Int) :
    fm (n+1) (der x) s (e+1)= -((e:Int)+1)*fm n x s e := by
  rw [der,fm_sub,fm_up,fm_end h (by omega)]
  clear h
  induction n with
  | zero => simp [fm,tot]
  | succ n ih =>
    simp only [fm,tot] at ih ⊢
    have u:=delta ((n:Int)+s) e
    rw [show (n:Int)+s+1=n+(s+1) by omega] at u
    have v:=congrArg (fun a => x n*a) u
    grind

def pre (x : Vec) : Vec := fun i => tot (i+1) x
theorem recover (x : Vec) : der (pre x)=x := by
  funext i;cases i with
  | zero => simp [der,sub,pre,up,tot]
  | succ i =>
    change tot (i+1) x+x (i+1)-tot (i+1) x=x (i+1)
    omega
theorem shorter (h : Fits (n+1) x) (v : tot (n+1) x=0) : Fits n (pre x) := by
  intro i p;unfold pre;rw [tot_end h (by omega),v]

#print axioms der_step
end Geodesics.Trim
