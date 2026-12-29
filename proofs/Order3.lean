import Order3Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
def t3_0_2 : Tree 3 := join (one v3_0) (one v3_1)
theorem t3_0_2K : Sorted t3_0_2 := merge (single v3_0) (single v3_1) (by decide +kernel)
def level3 : Tree 3 := t3_0_2
theorem sort3 : Sorted level3 := t3_0_2K

end Geodesics.Census
