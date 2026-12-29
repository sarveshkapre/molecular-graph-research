import Lens
import Motion
namespace Geodesics.Lens
open Net Hub
set_option autoImplicit false
noncomputable section
variable (H : Shoulders)
def d : V H → Nat
 | west x => H.g.D H.m x
 | start | finish => H.height+1
 | left | right | east _ => H.height+2
 | gate => H.height+3

def w : V H → Nat
 | west x => H.g.W H.m x
 | start | left => H.hi
 | finish | right => H.lo
 | gate | east _ => 0

def relevant : V H → Prop
 | gate | east _ => False
 | _ => True

theorem zero (v : V H) : d H v=0 ↔ v=west H.m := by
  cases v <;> simp [d,H.g.ok.zero,eq_comm]

theorem lip (u v : V H) (h : v∈near H u) : d H u≤d H v+1 := by
  have eq:=H.equal
  have l:=H.g.ok.lip H.m
  cases u <;> cases v <;>
    simp [near,Double.arm,Shoulders.flip,H.g.ok.zero] at h <;>
    simp only [d,Shoulders.height] <;> first | exact l _ _ h | grind

theorem pred (u : V H) (p : relevant H u) (v : V H)
    (a : v∈near H u) (e : d H v+1=d H u) : relevant H v := by
  cases u <;> cases v <;> simp [relevant,near,Double.arm,d] at * <;> omega

theorem positive (u : V H) (p : relevant H u) : 0<w H u := by
  cases u <;> simp only [relevant] at p <;> first | contradiction | exact H.g.ok.pos _ _

theorem balance (u : V H) (p : relevant H u) :
    w H u=initial (d H u) + incomingAt (near H) (d H) (w H) u := by
  have e := H.equal
  cases u with
  | start | finish | left | right =>
    simp [incomingAt,near,d,w,step,initial,Shoulders.height,Shoulders.hi,Shoulders.lo,e]
  | gate | east => exact False.elim p
  | west x =>
    have l:=H.bounded x
    have cut (v : Nat) : step (H.height+1) v (H.g.D H.m x)=0 := by
      rw [step,if_neg (by unfold Shoulders.height; omega)]
    change H.g.W H.m x=initial (H.g.D H.m x)+_
    rw [H.g.ok.flow H.m x]
    simp only [incoming,incomingAt,near,Double.arm,List.map_append,List.sum_append,List.map_map,
       Function.comp_def,d,w]
    unfold link
    split <;> split <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,
      cut,Nat.add_zero]

theorem measurements (t : V H) (h : relevant H t) :
    (graph H).D (west H.m) t=d H t ∧ (graph H).W (west H.m) t=w H t :=
  localized (graph H) (west H.m) (d H) (w H) (relevant H) (zero H) (lip H) (pred H) (positive H) (balance H) t h

theorem upper (e : Nat) (x : Int) :
    (graph H).weight left (west H.m) e x = x^(H.height+2)*(H.hi:Int)^e := by
  obtain ⟨h,r⟩:=measurements H left trivial
  rw [weight_sym,weight,h,r];rfl
theorem lower (e : Nat) (x : Int) :
    (graph H).weight right (west H.m) e x = x^(H.height+2)*(H.lo:Int)^e := by
  obtain ⟨h,r⟩:=measurements H right trivial
  rw [weight_sym,weight,h,r];rfl

theorem matched (e : Nat) (x : Int) :
    (graph H).row left e x = (graph H).row right e x ∧
    (graph H).weight left gate e x = (graph H).weight right gate e x := by
  have a:=action (graph H) (turn H) (twice H) (mirror H) e x
  exact ⟨a.1 left,a.2 left gate⟩
end
end Geodesics.Lens
