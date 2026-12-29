import Forest

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def v2_0S : Shape 2 := fun i => ([[1],[0]] : List (List (Fin 2))).getD i.val []
def v2_0D (i j : Fin 2) : Nat := (([[0,1],[1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v2_0W (i j : Fin 2) : Nat := (([[1,1],[1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v2_0V : Valid (raw v2_0S v2_0D v2_0W) := by constructor <;> decide +kernel
def v2_0A : Pyrene.Arm := [(1,1)]
theorem v2_0U : (Net.mk _ v2_0V).histogram.Perm v2_0A := by decide +kernel
def v2_0 : Card 2 := ⟨v2_0S,⟨374144419156711147060143626660378274376987455783168,some v2_0A⟩,ready v2_0V v2_0U (by decide +kernel)⟩

end Geodesics.Census
