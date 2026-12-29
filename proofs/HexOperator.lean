import HexResponses

/-!
Signed arrays are tested by an arbitrary integer function. A bump at m
subtracts the result of dilating the count by m from a dilation by m+1.
The identity removes all other distances before specializing to powers.
-/
namespace Geodesics.Hex
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

abbrev Filter := Nat → Nat → Test → Int

def start : Filter := fun q d f => f (d,3*q)-f (d,2*q)

def bump (m : Nat) (a : Filter) : Filter :=
  fun q d f => a ((m+1)*q) d f - a (m*q) d f

def short : Filter := fun q d f =>
  bump 1 start q d f + bump 1 start q (d+1) f + bump 4 start q (d+2) f

def tail : Filter := fun q d f =>
  bump 4 start q d f + bump 7 start q (d+1) f

def Flexible (a : Filter) := ∀ q, 0<q → Late (a q)

theorem short_ok : Flexible short := by
  intro q l
  apply Late.earlier (P:=short q) 6
  apply (sixStates mark active q l).congr
  intro d f
  simp only [short,bump,start,mark,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,
    Nat.one_mul,Nat.add_assoc]
  omega

theorem tail_ok : Flexible tail := by
  intro q l
  apply Late.earlier (P:=tail q) 9
  apply ((sixStates mark5 active5 q l).sub (sixStates mark active q l)).congr
  intro d f
  simp only [tail,bump,start,mark,mark5,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,
    Nat.add_assoc]
  omega

theorem Flexible.step {a : Filter} (g : Flexible a) (m : Nat) (hm : 0<m) :
    Flexible (bump m a) := by
  intro q l
  exact (g _ (Nat.mul_pos (Nat.succ_pos m) l)).sub (g _ (Nat.mul_pos hm l))

def isolated : Filter := fun q d f =>
  bump 1 (bump 7 (bump 7 start)) q d f -
  bump 1 (bump 4 (bump 7 start)) q d f +
  bump 4 (bump 4 (bump 4 start)) q d f

/-- J² C − (YJ z + XJ − Y²) L = XJ(J−Y) + Y³, with the common factor
[3]−[2] already included in C and L. Here z advances distance by one. -/
theorem isolation : Flexible isolated := by
  intro q l
  have a:=((short_ok.step 7 (by decide)).step 7 (by decide)) q l
  have b:=(((tail_ok.step 7 (by decide)).step 4 (by decide)) q l).shift 1
  have c:=((tail_ok.step 7 (by decide)).step 1 (by decide)) q l
  have g:=((tail_ok.step 4 (by decide)).step 4 (by decide)) q l
  apply (((a.sub b).sub c).add g).congr
  intro d f
  simp only [isolated,short,tail,bump,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,
    Nat.one_mul,Nat.add_assoc]
  omega

#print axioms isolation
end
end Geodesics.Hex
