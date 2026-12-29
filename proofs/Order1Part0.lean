import Forest

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def v1_0S : Shape 1 := fun i => ([[]] : List (List (Fin 1))).getD i.val []
def v1_0D (i j : Fin 1) : Nat := (([[0]] : List (List Nat)).getD i.val []).getD j.val 0
def v1_0W (i j : Fin 1) : Nat := (([[1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v1_0V : Valid (raw v1_0S v1_0D v1_0W) := by constructor <;> decide +kernel
def v1_0A : Pyrene.Arm := []
theorem v1_0U : (Net.mk _ v1_0V).histogram.Perm v1_0A := by decide +kernel
def v1_0 : Card 1 := ⟨v1_0S,⟨0,some v1_0A⟩,ready v1_0V v1_0U (by decide +kernel)⟩

end Geodesics.Census
