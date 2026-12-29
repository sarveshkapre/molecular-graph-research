import Sharp
/- C9H12 unweighted heavy-atom inputs, in RDKit canonical-string order.
   Chemical correspondence is separately verified by analysis/qm_special.py. -/
namespace Geodesics.Cages
open Pyrene Net
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

abbrev cage37847Data : Raw where
  V := Fin 9
  vertices := [0,1,2,3,4,5,6,7,8]
  near := fun i => ([
      [1,5],
      [0,2,6],
      [1,3,8],
      [2,4],
      [3,5,8],
      [0,4,6],
      [1,5,7],
      [6,8],
      [2,4,7]] : List (List (Fin 9)))[i.val]!
  D := fun i j => (([
      [0,1,2,3,2,1,2,3,3],
      [1,0,1,2,3,2,1,2,2],
      [2,1,0,1,2,3,2,2,1],
      [3,2,1,0,1,2,3,3,2],
      [2,3,2,1,0,1,2,2,1],
      [1,2,3,2,1,0,1,2,2],
      [2,1,2,3,2,1,0,1,2],
      [3,2,2,3,2,2,1,0,1],
      [3,2,1,2,1,2,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([
      [1,1,1,2,1,1,2,2,2],
      [1,1,1,1,4,2,1,1,1],
      [1,1,1,1,2,4,1,1,1],
      [2,1,1,1,1,1,2,2,2],
      [1,4,2,1,1,1,1,1,1],
      [1,2,4,1,1,1,1,1,1],
      [2,1,1,2,1,1,1,1,1],
      [2,1,1,2,1,1,1,1,1],
      [2,1,1,2,1,1,1,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem cage37847_ok : Valid cage37847Data := by
  constructor <;> decide +kernel
abbrev cage37847 : Net := ⟨cage37847Data, cage37847_ok⟩

abbrev cage37877Data : Raw where
  V := Fin 9
  vertices := [0,1,2,3,4,5,6,7,8]
  near := fun i => ([
      [1,4],
      [0,2,7],
      [1,3],
      [2,4,8],
      [0,3,5],
      [4,6,8],
      [5,7],
      [1,6,8],
      [3,5,7]] : List (List (Fin 9)))[i.val]!
  D := fun i j => (([
      [0,1,2,2,1,2,3,2,3],
      [1,0,1,2,2,3,2,1,2],
      [2,1,0,1,2,3,3,2,2],
      [2,2,1,0,1,2,3,2,1],
      [1,2,2,1,0,1,2,3,2],
      [2,3,3,2,1,0,1,2,1],
      [3,2,3,3,2,1,0,1,2],
      [2,1,2,2,3,2,1,0,1],
      [3,2,2,1,2,1,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([
      [1,1,1,1,1,1,2,1,3],
      [1,1,1,1,1,3,1,1,1],
      [1,1,1,1,1,2,1,1,1],
      [1,1,1,1,1,2,3,1,1],
      [1,1,1,1,1,1,1,4,2],
      [1,3,2,2,1,1,1,2,1],
      [2,1,1,3,1,1,1,1,2],
      [1,1,1,1,4,2,1,1,1],
      [3,1,1,1,2,1,2,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem cage37877_ok : Valid cage37877Data := by
  constructor <;> decide +kernel
abbrev cage37877 : Net := ⟨cage37877Data, cage37877_ok⟩


abbrev A := cage37847
abbrev B := cage37877

theorem sizes : A.Subcubic ∧ B.Subcubic ∧ A.vertices.length=9 ∧ B.vertices.length=9 := by
  unfold Net.Subcubic
  exact ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

def plus : Arm := [(3,2),(3,2),(3,2),(3,4)]
def minus : Arm := [(3,1),(3,3),(3,3),(3,3)]

theorem cancel : (A.histogram ++ minus).Perm (B.histogram ++ plus) := by
  decide +kernel

theorem distribution (e d : Nat) :
    A.atDistance d e - B.atDistance d e =
    if d=3 then 3*(2:Int)^e+4^e-1-3*3^e else 0 := by
  have perm : (atLength (A.histogram ++ minus) d).Perm
      (atLength (B.histogram ++ plus) d) := List.Perm.map _ cancel
  have z : moment (atLength (A.histogram ++ minus) d) e =
      moment (atLength (B.histogram ++ plus) d) e := sum_perm (perm.map _)
  have add (s t : Arm) : atLength (s++t) d = atLength s d ++ atLength t d := List.map_append
  rw [add,add,mom_add,mom_add] at z
  have eq : A.atDistance d e - B.atDistance d e =
      moment (atLength plus d) e - moment (atLength minus d) e := by
    unfold Net.atDistance;omega
  rw [eq]
  by_cases h : d=3
  · subst d
    simp [plus,minus,atLength,moment,Int.one_pow]
    omega
  simp [plus,minus,atLength,moment,h,Ne.symm h]

theorem separation (d : Nat) :
    A.atDistance d 0 = B.atDistance d 0 ∧ A.atDistance d 1 = B.atDistance d 1 ∧
    A.atDistance d 2 = B.atDistance d 2 ∧
    A.atDistance d 3 - B.atDistance d 3 = if d=3 then 6 else 0 := by
  have u := distribution 0 d
  have v := distribution 1 d
  have w := distribution 2 d
  have a : 3*(2:Int)^0+4^0-1-3*3^0 = 0 := by decide
  have b : 3*(2:Int)^1+4^1-1-3*3^1 = 0 := by decide
  have c : 3*(2:Int)^2+4^2-1-3*3^2 = 0 := by decide
  rw [a,ite_self] at u
  rw [b,ite_self] at v
  rw [c,ite_self] at w
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [distribution];rfl

theorem distinct : ¬ A.Iso B := by
  intro eq
  have t := (separation 3).2.2.2
  rw [if_pos rfl] at t
  have s := invariant_at_distance eq rfl 3 3
  omega

/-- On the full heavy-atom graphs the simple degree pattern at one vertex
    suffices to distinguish the pair. This controls an expressiveness claim. -/
def nearTwo (G : Net) (v : G.V) :=
    ((G.near v).filter (fun u => (G.near u).length == 2)).length

theorem local_information : (∀ v, nearTwo A v ≤ 1) ∧ (∃ v, 2 ≤ nearTwo B v) := by
  constructor <;> decide +kernel
end Geodesics.Cages
