import HexDegree
import Binwise

/-! Additive tests of the pair histogram. All pairs are unordered and off diagonal. -/
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

abbrev Cell := Nat × Nat
abbrev Test := Cell → Int

def sum {α : Type} (l : List α) (f : α → Int) : Int := (l.map f).sum
@[simp] theorem sum_nil {α : Type} (f : α → Int) : sum [] f = 0 := rfl
@[simp] theorem sum_cons {α : Type} (x : α) (l : List α) (f : α → Int) :
    sum (x::l) f = f x + sum l f := by simp [sum]
@[simp] theorem sum_append {α : Type} (l r : List α) (f : α → Int) :
    sum (l++r) f = sum l f + sum r f := by simp [sum]
@[simp] theorem sum_map {α β : Type} (l : List α) (p : α → β) (f : β → Int) :
    sum (l.map p) f = sum l (fun x => f (p x)) := by simp [sum,Function.comp_def]
theorem sum_permute {α : Type} {l r : List α} (p : l.Perm r) (f : α → Int) :
    sum l f=sum r f := sum_perm (p.map f)

theorem sum_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x∈l, f x=g x) : sum l f=sum l g := by
  unfold sum;rw [List.map_congr_left h]

theorem sum_plus {α : Type} (l : List α) (f g : α → Int) :
    sum l (fun x => f x + g x)=sum l f + sum l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [sum_cons,ih];omega

theorem sum_switch {α β : Type} (l : List α) (r : List β) (f : α → β → Int) :
    sum l (fun x => sum r (f x))=sum r (fun y => sum l (fun x => f x y)) := by
  induction l with
  | nil =>
    simp only [sum_nil]
    induction r with
    | nil => rfl
    | cons y r ih => rw [sum_cons,← ih,Int.zero_add]
  | cons x l ih =>
    simp only [sum_cons,ih,sum_plus]

def val (G : Net) (s t : G.V) : Cell := (G.D s t,G.W s t)
theorem val_comm (G : Net) (s t : G.V) : val G s t=val G t s :=
  Prod.ext (G.ok.symD s t) (G.ok.symW s t)

def score (G : Net) (f : Test) := sum G.histogram f
def shell (d e : Nat) : Test := fun p => if p.1=d then (p.2:Int)^e else 0

theorem score_shell (G : Net) (d e : Nat) : score G (shell d e) = G.atDistance d e := by
  unfold score Net.atDistance atLength Pyrene.moment sum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_def,shell]
  split <;> simp

theorem pairs_perm (G : Net) (f : Test) {l r : List G.V} (p : l.Perm r) :
    sum (G.pairs l) f = sum (G.pairs r) f := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    simp only [Net.pairs,sum_append,sum_map,ih,sum_permute p]
  | swap a b l =>
    simp only [Net.pairs,sum_append,sum_map,sum_cons]
    have : f (G.D a b,G.W a b)=f (G.D b a,G.W b a) := congrArg f (val_comm ..)
    omega
  | trans _ _ a b => exact a.trans b

theorem pairs_append (G : Net) (f : Test) (l r : List G.V) :
    sum (G.pairs (l++r)) f = sum (G.pairs l) f + sum (G.pairs r) f +
        sum l (fun x => sum r (fun y => f (val G x y))) := by
  induction l with
  | nil => simp [Net.pairs]
  | cons a l ih =>
    simp only [List.cons_append,Net.pairs,sum_append,sum_map,sum_cons,ih,val]
    omega

def Edge.readings (E : Edge) := E.inner.map E.ray

def interact (s t : List Ray) (f : Test) :=
  sum s fun x => sum t fun y => f (cross x y)

namespace Join
variable {E F : Edge} (J : Join E F)

theorem mapped (l : List E.g.V) :
    J.net.pairs (l.map J.i)=E.g.pairs l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,Net.pairs,Net.pairs,ih,List.map_map]
    apply congrArg (fun a => a ++ E.g.pairs l)
    apply List.map_congr_left
    intro y _
    exact Prod.ext (J.old x y).1 (J.old x y).2

theorem expand (f : Test) :
    score J.net f = score E.g f + score F.g f - f (1,1) +
      interact E.readings F.readings f := by
  have mapJ : J.net.pairs (F.inner.map J.j) = F.g.pairs F.inner := J.swap.mapped _
  have back : sum (F.g.pairs F.g.vertices) f =
      f (1,1) + sum F.inner (fun y => f (val F.g F.u y)) +
      sum F.inner (fun y => f (val F.g F.v y)) + sum (F.g.pairs F.inner) f := by
    rw [pairs_perm _ _ F.reorder]
    simp only [Net.pairs,sum_append,sum_map,sum_cons,F.unitD,F.unitW,val]
    omega
  have first (y : F.g.V) : val J.net (J.i E.u) (J.j y) = val F.g F.u y := by
    rw [J.fst]
    exact Prod.ext (J.swap.old F.u y).1 (J.swap.old F.u y).2
  have last (y : F.g.V) : val J.net (J.i E.v) (J.j y) = val F.g F.v y := by
    rw [J.snd]
    exact Prod.ext (J.swap.old F.v y).1 (J.swap.old F.v y).2
  have through' (x : E.g.V) (y : F.g.V) : val J.net (J.i x) (J.j y)=
      cross (E.ray x) (F.ray y) := J.through x y
  unfold score Net.histogram
  rw [pairs_perm _ _ J.listing,pairs_append,J.mapped,mapJ,back,sum_map,sum_permute E.reorder]
  simp only [sum_cons,sum_map,first,last]
  simp only [through',interact,readings,sum_map]
  omega

end Join
end
end Geodesics.Hex
