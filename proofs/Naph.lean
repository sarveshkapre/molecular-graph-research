import Restricted
namespace Geodesics.Naph
open Kekule
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
abbrev GData : Raw where
  V := Fin 10
  vertices := [0,1,2,3,4,5,6,7,8,9]
  near := fun i => ([[1,9],
      [0,2],
      [1,3],
      [2,4,8],
      [3,5],
      [4,6],
      [5,7],
      [6,8],
      [7,9,3],
      [8,0]] : List (List (Fin 10)))[i.val]!
  D := fun i j => (([[0,1,2,3,4,5,4,3,2,1],
      [1,0,1,2,3,4,5,4,3,2],
      [2,1,0,1,2,3,4,3,2,3],
      [3,2,1,0,1,2,3,2,1,2],
      [4,3,2,1,0,1,2,3,2,3],
      [5,4,3,2,1,0,1,2,3,4],
      [4,5,4,3,2,1,0,1,2,3],
      [3,4,3,2,3,2,1,0,1,2],
      [2,3,2,1,2,3,2,1,0,1],
      [1,2,3,2,3,4,3,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([[1,1,1,2,2,3,1,1,1,1],
      [1,1,1,1,1,1,3,2,2,1],
      [1,1,1,1,1,1,2,1,1,2],
      [2,1,1,1,1,1,2,1,1,1],
      [2,1,1,1,1,1,1,2,1,1],
      [3,1,1,1,1,1,1,1,2,2],
      [1,3,2,2,1,1,1,1,1,1],
      [1,2,1,1,2,1,1,1,1,1],
      [1,2,1,1,1,2,1,1,1,1],
      [1,1,2,1,1,2,1,1,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem G_ok : Valid GData := by
  constructor <;> decide +kernel
abbrev G : Net := ⟨GData,G_ok⟩


theorem matched : count G G.vertices=3 := by decide +kernel
theorem distinction :
    (G.near 1).length=2 ∧ (G.near 4).length=2 ∧
    (G.near 2).length=2 ∧ (G.near 7).length=2 ∧
    G.D 1 4=3 ∧ G.D 2 7=3 ∧ G.W 1 4=1 ∧ G.W 2 7=1 ∧
    count G ((G.vertices.erase 1).erase 4)=1 ∧
    count G ((G.vertices.erase 2).erase 7)=1 ∧
    restricted G 10 G.vertices 1 4=[1] ∧
    restricted G 10 G.vertices 2 7=[0] := by decide +kernel
end Geodesics.Naph
