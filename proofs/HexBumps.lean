import HexFour
/-! Arbitrary inputs and arbitrary adjacent changes from six endings. -/
namespace Geodesics.Hex
set_option autoImplicit false
noncomputable section

theorem Reach.any (a b : Nat) (pa : 0<a) (le : a≤b) : Reach a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases h : a=b
    · subst b;exact level a pa
    by_cases e : a≤b-a
    · have r:=ih (b-a) (by omega) a pa e
      simpa only [Nat.add_sub_of_le le] using r.next
    · have r:=ih a (by omega) (b-a) (by omega) (by omega)
      simpa only [Nat.sub_add_cancel le] using r.rev

theorem terminalUnit (z : Lamp) (m : Active z) (t q : Nat) (ht : 2≤t) (l : 0<q) :
    Late (fun d f => z d ((t+1)*q) f-z d (t*q) f) := by
  let r:=(t-1)*q
  let s:=t*q
  let a:=(t+1)*q
  let b:=(t+2)*q
  have pr : 0<r := Nat.mul_pos (by omega) l
  have sr : s=r+q := by
    dsimp [r,s]
    rw [←Nat.succ_mul,show (t-1).succ=t by omega]
  have as' : a=s+q := Nat.succ_mul t q
  have ba : b=a+q := Nat.succ_mul (t+1) q
  have u:=m a a (Reach.any _ _ (by omega) (by omega))
  have v:=m s b (Reach.any _ _ (by omega) (by omega))
  have w:=m r a (Reach.any _ _ (by omega) (by omega))
  have x:=m s a (Reach.any _ _ (by omega) (by omega))
  have y:=m r b (Reach.any _ _ (by omega) (by omega))
  have e:=m s s (Reach.any _ _ (by omega) (by omega))
  apply (((((u.sub v).sub w).sub x).add y).add e).congr
  intro d f
  change _=z d a f-z d s f
  simp only [packet,show a+a=s+b by omega,show r+a=s+s by omega,show s+a=r+b by omega]
  omega

def stepAt (t : Nat) : Filter := fun q d f => f (d,(t+1)*q)-f (d,t*q)

def forkShort (t r : Nat) : Filter := fun q d f =>
  bump t (stepAt r) q d f + bump t (stepAt r) q (d+1) f +
    bump (3*t+1) (stepAt r) q (d+2) f

open Frame in
def forkLong (t j r : Nat) : Filter := fun q d f =>
  bump (idx t j) (stepAt r) q d f + bump (idx t (j+1)) (stepAt r) q (d+1) f

theorem forkShort_ok (t r : Nat) (ht : 0<t) (hr : 2≤r) : Flexible (forkShort t r) := by
  intro q l
  apply Late.earlier (P:=forkShort t r q) (2*t+4)
  apply (terminalUnit _ (Frame.startFork t ht).live r q hr l).congr
  intro d f
  simp only [forkLamp,rowLamp,forkShort,bump,stepAt,Nat.mul_left_comm _ (r+1),Nat.mul_left_comm _ r,
    show t+1+(2*t+1)=3*t+1+1 by omega,show t+(2*t+1)=3*t+1 by omega,
    show 2*t+3+1+d=d+(2*t+4) by omega,show 2*t+3+2+d=d+(2*t+4)+1 by omega,
    show 2*t+3+3+d=d+(2*t+4)+2 by omega]
  omega

open Frame in
theorem forkLong_ok (t j r : Nat) (ht : 0<t) (hj : 0<j) (hr : 2≤r) :
    Flexible (forkLong t j r) := by
  cases j with
  | zero => omega
  | succ i =>
    intro q l
    apply Late.earlier (P:=forkLong t (i+1) r q) (2*t+5+2*i+2)
    apply (terminalUnit _ (Frame.longer t i ht).live r q hr l).congr
    intro d f
    have a : 2*t+1+idx t (i+1)=idx t (i+1+1) := by unfold idx;rw [Nat.succ_mul (i+1) (2*t+1)];omega
    simp only [forkLamp,rowLamp,forkLong,bump,stepAt,Nat.mul_left_comm _ (r+1),Nat.mul_left_comm _ r,
      show 2*t+1+(idx t (i+1)+1)=idx t (i+1+1)+1 by omega,a,
      show 2*t+5+2*i+2+d=d+(2*t+5+2*i+2) by omega,
      show 2*t+5+2*i+3+d=d+(2*t+5+2*i+2)+1 by omega]
    omega

#print axioms forkLong_ok
#print axioms forkShort_ok
end
end Geodesics.Hex
