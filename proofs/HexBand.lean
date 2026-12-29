import HexTerminal
import Stencil

/-! A finite difference supported in four successive shells. -/
namespace Geodesics.Hex
open FiniteDiff
set_option autoImplicit false
noncomputable section

def band (h t : Nat) (f : Test) := mark (h+2) t f + mark (h+3) (t+1) f
def response (k : Nat) (f : Test) := test (fun t => band (2*k+1) t f) k 1

theorem iterate (k t r : Nat) (lt : 0<t) (le : t+r≤k+1) :
    Found (2^r*(2*k+13)) (fun f => test (fun z => terminal (2*k+1) 1 z f) r t) := by
  induction r generalizing t with
  | zero =>
    have a:=trial lt (show t≤k+1 by omega)
    simpa [test,stencil] using a
  | succ r ih =>
    have a:=(ih (t+1) (by omega) (by omega)).sub (ih t lt (by omega))
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul]
    simpa only [test_step] using a

theorem testAdd (p q : Nat → Int) (k t : Nat) :
    test (fun r => p r+q r) k t=test p k t+test q k t := by
  induction k generalizing t with
  | zero => simp [test,stencil]
  | succ k ih => rw [test_step,ih,ih,test_step p,test_step q];omega

theorem shiftOne (p : Nat → Int) (k t : Nat) :
    test (fun r => p (r+1)) k t=test p k (t+1) := by
  induction k generalizing t with
  | zero => simp [test,stencil]
  | succ k ih => rw [test_step,ih,ih,test_step p]

theorem powerTest (e k t : Nat) (le : e≤k) :
    test (fun q => (q:Int)^e) k t=if e=k then fac k else 0 := by
  simpa only [Synthesis.transfer,Synthesis.points,Pyrene.moment,test,List.map_map,
    Function.comp_def,Int.one_mul] using stencil_moment k t e le

theorem synth (k : Nat) (hk : 0<k) : Found (2^k*(2*k+13)) (response k) := by
  apply (iterate k 1 k (by decide) (by omega)).congr
  intro f
  have g : (fun z => terminal (2*k+1) 1 z f) =
      fun z => mark (2*k+1+1) 1 f + mark (2*k+1+2) 1 f + band (2*k+1) z f := by
    funext z
    unfold terminal band
    rw [Nat.add_comm 1 z]
    omega
  unfold response
  rw [g,testAdd (fun _ => mark (2*k+1+1) 1 f + mark (2*k+1+2) 1 f)]
  cases k with
  | zero => omega
  | succ k => rw [constant,Int.zero_add]

def mask (i d e : Nat) : Int :=
  (if i+6=d then 2^e-1 else 0) + (if i+7=d then 2^e-1 else 0) +
  (if i+8=d then 5^e-4^e else 0)

theorem projectMark (i t d e : Nat) :
    mark i t (shell d e)=mask i d e * (t:Int)^e := by
  simp only [mark,shell,mask,Int.natCast_mul,Int.mul_pow,Int.add_mul,
    show ((2:Nat):Int)=2 from rfl,show ((4:Nat):Int)=4 from rfl,show ((5:Nat):Int)=5 from rfl]
  (repeat' split) <;> simp only [Int.zero_mul,Int.sub_mul,Int.one_mul] <;> omega

def kernel (k d e : Nat) := mask (2*k+3) d e + mask (2*k+4) d e

theorem diagonalResponse (k d e : Nat) (le : e≤k) :
    response k (shell d e) = kernel k d e * (if e=k then fac k else 0) := by
  unfold response kernel band
  simp only [projectMark]
  rw [testAdd (fun t => mask (2*k+1+2) d e*(t:Int)^e),
    multiply (fun t => (t:Int)^e),multiply (fun t => ((t+1:Nat):Int)^e),
    shiftOne (fun t => (t:Int)^e),powerTest _ _ _ le,powerTest _ _ _ le,Int.add_mul]

def dot (d : Nat) (q : Int) : Test :=
  fun p => if p.1=d ∧ (p.2:Int)=q then 1 else 0

theorem score_dot (G : Net) (d : Nat) (q : Int) : score G (dot d q)=G.cell d q := by
  rw [Net.cell_is_count]
  unfold score
  generalize G.histogram=l
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hd : p.1=d <;> by_cases hq : (p.2:Int)=q <;>
      simp [sum_cons,dot,hd,hq] at ih ⊢ <;> omega

theorem offBand (k d : Nat) (q : Int) (h : d<2*k+9 ∨ 2*k+12<d) :
    response k (dot d q)=0 := by
  have z : (fun t => band (2*k+1) t (dot d q))=fun _ => 0 := by
    funext t
    have a (u v : Nat) (lo : 2*k+9≤u) (hi : u≤2*k+12) : dot d q (u,v)=0 :=
      if_neg (fun w => by have : u=d:=w.1;omega)
    simp only [band,mark]
    rw [a _ _ (by omega) (by omega),a _ _ (by omega) (by omega),
        a _ _ (by omega) (by omega),a _ _ (by omega) (by omega),
        a _ _ (by omega) (by omega),a _ _ (by omega) (by omega),
        a _ _ (by omega) (by omega),a _ _ (by omega) (by omega),
        a _ _ (by omega) (by omega),a _ _ (by omega) (by omega),
        a _ _ (by omega) (by omega),a _ _ (by omega) (by omega)]
    decide
  unfold response
  rw [z]
  cases k with
  | zero => rfl
  | succ k => exact constant k 1 0

#print axioms synth
#print axioms diagonalResponse
end
end Geodesics.Hex
