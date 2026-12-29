import Packet
namespace Geodesics
open Net Port Double
set_option autoImplicit false
noncomputable section

namespace SectionPair
variable (A : SectionPair)
def span := A.g.D A.a A.b
def number := A.g.W A.a A.b
def size := A.g.vertices.length
def response (e : Nat) (x : Int) := A.g.row A.a e x-A.g.row A.b e x
def rev : SectionPair := ⟨A.g,A.b,A.a,A.diff.symm,A.small,A.back,A.front,A.alt⟩
theorem rev_span : A.rev.span=A.span := A.g.ok.symD _ _
theorem rev_num : A.rev.number=A.number := A.g.ok.symW _ _
theorem rev_resp (e : Nat) (x : Int) : A.rev.response e x = - A.response e x := by
  unfold response rev; simp; omega
end SectionPair

theorem sum_forward {X : Type} (A : SectionPair) (f : A.g.V → X) (u v : X) (d w : X → Nat)
    (ds : ∀ t, d (f t)=A.g.D A.a t+1) (ws : ∀ t, w (f t)=A.g.W A.a t)
    (du : d u=0) (wu : w u=1) (dv : d v=A.span+2) (y : A.g.V) :
    w (f y) = initial (d (f y))+
        ((arm A f u v y).map (fun t => step (d t) (w t) (d (f y)))).sum := by
  rw [ws,ds,initial,if_neg (Nat.succ_ne_zero _),Nat.zero_add,shifted A.g A.a y]
  simp only [arm,List.map_append,List.sum_append,List.map_map,Function.comp_def,ds,ws]
  have none (h : A.g.D A.b y=0) : step (d v) (w v) (A.g.D A.a y+1)=0 := by
    have eq:= (A.g.ok.zero _ _).mp h
    subst y
    rw [dv,step,if_neg (by unfold SectionPair.span;omega)]
  unfold link
  split <;> split <;> first | (rename_i b;have z:=none b;simp [du,wu,z]) | simp [du,wu]

namespace Bundle
variable (A B : SectionPair)
abbrev V := Port A.g.V B.g.V
abbrev base := Double.bare A B
def depth : V A B → Nat
 | source => 0
 | sink => A.span+2
 | west x => A.g.D A.a x+1
 | east y => B.g.D B.a y+1
def paths : V A B → Nat
 | source => 1
 | sink => A.number+B.number
 | west x => A.g.W A.a x
 | east y => B.g.W B.a y

theorem compatible (h : A.span=B.span) :
    Rapid (base A B).near (depth A B) := by
  have l : A.g.D A.a A.b=B.g.D B.a B.b := h
  have a:=A.alt A.a;have b:=B.alt B.a
  intro x y
  change y∈Double.near _ _ x → _
  cases x <;> cases y <;>
    simp [Double.near,arm,A.g.ok.zero,B.g.ok.zero,depth,SectionPair.span] <;>
    first | apply a | apply b | grind [Net.selfD,A.g.ok.zero,B.g.ok.zero]

theorem root (h : A.span=B.span) : (base A B).Root source (depth A B) (paths A B) where
  zero := by intro v;cases v <;> simp [depth]
  lip := by intro u v ne;have :=compatible A B h _ _ ne;omega
  pos := by
    intro v
    cases v with
    | source => exact Nat.zero_lt_one
    | sink => exact Nat.add_pos_left (A.g.ok.pos _ _) _
    | west x => exact A.g.ok.pos _ _
    | east x => exact B.g.ok.pos _ _
  flow := by
    intro v
    cases v with
    | source => rfl
    | sink =>
      change A.number+B.number=initial (A.span+2)+
        (step (A.span+1) A.number (A.span+2) + (step (B.span+1) B.number (A.span+2)+0))
      rw [h];simp [initial,step]
    | west x =>
      exact sum_forward A west (source : V A B) sink (depth A B) (paths A B)
        (fun _ => rfl) (fun _ => rfl) rfl rfl rfl x
    | east y =>
      exact sum_forward B east (source : V A B) sink (depth A B) (paths A B)
        (fun _ => rfl) (fun _ => rfl) rfl rfl (congrArg (·+2) h) y

def fuse (h : A.span=B.span) : SectionPair where
  g := (base A B).net (root A B h).connected
  a := source
  b := sink
  diff := by intro ne;cases ne
  small := degree _ _
  front := Nat.le_refl 2
  back := Nat.le_refl 2
  alt := coloring _ (depth A B) (compatible A B h)

theorem middle (h : A.span=B.span) : (fuse A B h).span=A.span+2 :=
  ((root A B h).correct _ sink).1
theorem count (h : A.span=B.span) : (fuse A B h).size=A.size+B.size+2 :=
  order _ _
end Bundle
end
end Geodesics
