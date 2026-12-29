import Lamp
import Exchange

/-!
An arbitrary change of route count between two sets of terminals.
All other cells cancel *as a histogram*, including paths internal to
the counter. The gate has the same outgoing row in both realizations.
-/
namespace Geodesics.Lens
open Net Hub Sum Exchange
noncomputable section
set_option autoImplicit false
variable (H : Shoulders) (A B U Z : Twig)
def root (T : Twig) : Rooted := ⟨T.g,T.v⟩

theorem readyOther : (graph H).Free (east H.m) := by
  change (near H (east H.m)).length≤2
  have l:=H.slot
  unfold Free at l
  have a : H.g.D H.a H.m≠0 := fun e => H.ma ((H.g.ok.zero _ _).mp e)
  have b : H.g.D H.b H.m≠0 := fun e => H.mb ((H.g.ok.zero _ _).mp e)
  simp [near,Double.arm,link,Shoulders.flip,a,b,l]

abbrev fixed := both (graph H) (west H.m) (east H.m) (root A) (root B)
abbrev branch := both (fixed H A B) (inl (inl left)) (inl (inl right)) (root U) (root Z)

theorem fdeg : (fixed H A B).Subcubic :=
  subcubic_bridge _ _ _ _ (subcubic_bridge _ _ _ _ (degree H) A.ok
    (readyMarker H) A.slot) B.ok (free_next _ _ _ _ _ (readyOther H) (by simp)) B.slot

theorem fslot {v : V H} (h : (graph H).Free v) (a : west H.m≠v) (b : east H.m≠v) :
    (fixed H A B).Free (inl (inl v)) :=
  free_next _ _ _ _ _ (free_next _ _ _ _ _ h a) (fun e => b (inl.inj e))
theorem bdeg : (branch H A B U Z).Subcubic :=
  subcubic_bridge _ _ _ _ (subcubic_bridge _ _ _ _ (fdeg H A B) U.ok
    (fslot _ _ _ (readyLeft H) (by simp) (by simp)) U.slot) Z.ok
      (free_next _ _ _ _ _ (fslot _ _ _ (readyRight H) (by simp) (by simp)) (by simp)) Z.slot

def tile : Twig where
  g := branch H A B U Z
  v := inl (inl (inl (inl gate)))
  ok := bdeg H A B U Z
  slot := free_next _ _ _ _ _ (free_next _ _ _ _ _
      (fslot _ _ _ (readyGate H) (by simp) (by simp)) (by simp)) (by simp)

theorem tile_alt (a : A.g.Alternating) (b : B.g.Alternating)
    (u : U.g.Alternating) (z : Z.g.Alternating) : (tile H A B U Z).g.Alternating :=
  alternating_bridge _ _ _ _ (alternating_bridge _ _ _ _
    (alternating_bridge _ _ _ _ (alternating_bridge _ _ _ _ (bip H) a) b) u) z

theorem tile_size : (tile H A B U Z).g.vertices.length =
    2*H.size+5+A.g.vertices.length+B.g.vertices.length+U.g.vertices.length+Z.g.vertices.length := by
  change (branch H A B U Z).vertices.length=_
  unfold branch fixed both add
  rw [vertex_count,vertex_count,vertex_count,vertex_count]
  have h : (graph H).vertices.length=2*H.size+5:=order H
  rw [h];rfl

theorem tile_row (e : Nat) (x : Int) :
    (tile H A B U Z).row e x = (tile H A B Z U).row e x := by
  change (branch H A B U Z).row (inl (inl (inl (inl gate)))) e x =
    (branch H A B Z U).row (inl (inl (inl (inl gate)))) e x
  unfold branch both
  rw [add_row _ _ _ (root Z), add_row _ _ _ (root U),
    add_row _ _ _ (root U), add_row _ _ _ (root Z)]
  unfold fixed both add
  rw [weight_left,weight_left,weight_left,weight_left,weight_left,weight_left,weight_left,weight_left,
    (matched H e x).2]
  omega

theorem diff (e : Nat) (x : Int) :
    (fixed H A B).row (inl (inl left)) e x - (fixed H A B).row (inl (inl right)) e x =
      x^(H.height+3)*((H.hi:Int)^e-(H.lo:Int)^e)*(A.row e x-B.row e x) := by
  have key:= (action (graph H) (turn H) (twice H) (mirror H) e x).2
  have m : (graph H).weight left (east H.m) e x = (graph H).weight right (west H.m) e x :=
    key left (east H.m)
  have n : (graph H).weight right (east H.m) e x = (graph H).weight left (west H.m) e x :=
    key right (east H.m)
  have alg (t p q a b y : Int) :
      t+y*p*(x*a)+y*q*(x*b)-(t+y*q*(x*a)+y*p*(x*b))=y*x*(p-q)*(a-b) := by grind
  unfold fixed both
  rw [add_row,add_row,add_row,add_row]
  unfold add
  rw [weight_left,weight_left,weight_sym (graph H) (west H.m) left,weight_sym (graph H) (west H.m) right,
    weight_sym (graph H) (east H.m) left,weight_sym (graph H) (east H.m) right,m,n,
    upper,lower,(matched H e x).1,Int.pow_succ x (H.height+2)]
  exact alg ..

theorem amplify (e : Nat) (x : Int) :
    (tile H A B U Z).g.index e x - (tile H A B Z U).g.index e x =
    x^(H.height+4)*((H.hi:Int)^e-(H.lo:Int)^e)*(A.row e x-B.row e x)*(U.row e x-Z.row e x) := by
  change (branch H A B U Z).index e x - (branch H A B Z U).index e x = _
  rw [branch,branch,Exchange.swap,diff,Int.pow_succ x (H.height+3)]
  change x*_*(U.row e x-Z.row e x)=_
  ac_rfl
end
end Geodesics.Lens
