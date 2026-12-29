import Order4Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
def t4_1_3 : Tree 4 := join (one v4_1) (one v4_2)
theorem t4_1_3K : Sorted t4_1_3 := merge (single v4_1) (single v4_2) (by decide +kernel)
def t4_0_3 : Tree 4 := join (one v4_0) t4_1_3
theorem t4_0_3K : Sorted t4_0_3 := merge (single v4_0) t4_1_3K (by decide +kernel)
def t4_4_6 : Tree 4 := join (one v4_4) (one v4_5)
theorem t4_4_6K : Sorted t4_4_6 := merge (single v4_4) (single v4_5) (by decide +kernel)
def t4_3_6 : Tree 4 := join (one v4_3) t4_4_6
theorem t4_3_6K : Sorted t4_3_6 := merge (single v4_3) t4_4_6K (by decide +kernel)
def t4_0_6 : Tree 4 := join t4_0_3 t4_3_6
theorem t4_0_6K : Sorted t4_0_6 := merge t4_0_3K t4_3_6K (by decide +kernel)
def level4 : Tree 4 := t4_0_6
theorem sort4 : Sorted level4 := t4_0_6K

end Geodesics.Census
