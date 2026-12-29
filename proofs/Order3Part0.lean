import Forest

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def v3_0S : Shape 3 := fun i => ([[1,2],[0,2],[0,1]] : List (List (Fin 3))).getD i.val []
def v3_0D (i j : Fin 3) : Nat := (([[0,1,1],[1,0,1],[1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v3_0W (i j : Fin 3) : Nat := (([[1,1,1],[1,1,1],[1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v3_0V : Valid (raw v3_0S v3_0D v3_0W) := by constructor <;> decide +kernel
def v3_0A : Pyrene.Arm := [(1,1),(1,1),(1,1)]
theorem v3_0U : (Net.mk _ v3_0V).histogram.Perm v3_0A := by decide +kernel
def v3_0 : Card 3 := ⟨v3_0S,⟨1122433257470133441180430879981134823130962367349504,some v3_0A⟩,ready v3_0V v3_0U (by decide +kernel)⟩

def v3_1S : Shape 3 := fun i => ([[1,2],[0],[0]] : List (List (Fin 3))).getD i.val []
def v3_1D (i j : Fin 3) : Nat := (([[0,1,1],[1,0,2],[1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v3_1W (i j : Fin 3) : Nat := (([[1,1,1],[1,1,1],[1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v3_1V : Valid (raw v3_1S v3_1D v3_1W) := by constructor <;> decide +kernel
def v3_1A : Pyrene.Arm := [(1,1),(1,1),(2,1)]
theorem v3_1U : (Net.mk _ v3_1V).histogram.Perm v3_1A := by decide +kernel
def v3_1 : Card 3 := ⟨v3_1S,⟨96529260142431475941517055678377594789262763592057344,some v3_1A⟩,ready v3_1V v3_1U (by decide +kernel)⟩

end Geodesics.Census
