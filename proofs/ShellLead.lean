import ShellBoard
/-! A unit coefficient at q and no larger occupied count at the designated distance. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

def Tail (d q : Nat) (f : Test) := ∀ h x : Nat, h≠d ∨ x<q → f (h,x)=0
def Leading (d q : Nat) := ∃ p, Effect p ∧ ∀ f, Tail d q f → p f=f (d,q)

theorem Tail.kill {d q : Nat} {f : Test} (z : Tail d q f) (h x : Nat)
    (p : h≠d ∨ x<q) : f (h,x)=0 := z h x p

namespace Board
variable {h a b c e : Nat}
theorem bottom (w : Board h a b c e) (r : a≤b) (s : c≤e) : Leading (h+1) a := by
  refine ⟨_,w.effect r s,?_⟩
  intro f p
  simp (disch:=omega) only [result,stroke,p.kill,Int.add_zero]

theorem second (w : Board h a b c e) (r : a<b) (s : c≤e) (t : c<b) :
    Leading (h+2) b := by
  refine ⟨_,w.effect (Nat.le_of_lt r) s,?_⟩
  intro f p
  simp (disch:=omega) only [result,stroke,p.kill,Int.add_zero,Int.zero_add]

theorem top (w : Board h a b c e) (r : a≤b) (s : c≤e) :
    Leading (h+5) (a+c+(b+e)) := by
  refine ⟨_,w.effect r s,?_⟩
  intro f p
  simp (disch:=omega) only [result,stroke,p.kill,Int.add_zero,Int.zero_add]

theorem extraStart (w : Board (h+2) a b (a+c) (b+e)) (r : a≤b) (s : c≤e)
    (t : b<a+c) : Leading (h+6) (a+c+(b+e)) := by
  refine ⟨_,w.effect r (Nat.add_le_add r s),?_⟩
  intro f p
  simp (disch:=omega) only [result,stroke,p.kill,Int.add_zero,Int.zero_add]

theorem extraEnd (w : Board h a b c e) (r : a≤b) (s : c≤e) (y : a≤c) (z : b≤e)
    (t : c<a+b) : Leading (h+6) (a+c+(b+e)) := by
  refine ⟨_,(w.straight r s).effect (by omega) (by omega),?_⟩
  intro f p
  simp (disch:=omega) only [result,stroke,p.kill,Int.add_zero,Int.zero_add]
  rw [show a+b+(c+e)=a+c+(b+e) by omega]

theorem both (w : Board (h+2) a b (a+c) (b+e)) (p0 : 0<a) (r : a≤b) (s : c≤e)
    (y : a≤c) (z : b≤e) : Leading (h+7) (a+c+(b+e)) := by
  refine ⟨_,(w.straight r (Nat.add_le_add r s)).effect (by omega) (by omega),?_⟩
  intro f p
  simp (disch:=omega) only [result,stroke,p.kill,Int.add_zero,Int.zero_add]
end Board
#print axioms Board.both

end
end Geodesics.Hex.Paths
