import Order5Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
def t5_0_2 : Tree 5 := join (one v5_0) (one v5_1)
theorem t5_0_2K : Sorted t5_0_2 := merge (single v5_0) (single v5_1) (by decide +kernel)
def t5_3_5 : Tree 5 := join (one v5_3) (one v5_4)
theorem t5_3_5K : Sorted t5_3_5 := merge (single v5_3) (single v5_4) (by decide +kernel)
def t5_2_5 : Tree 5 := join (one v5_2) t5_3_5
theorem t5_2_5K : Sorted t5_2_5 := merge (single v5_2) t5_3_5K (by decide +kernel)
def t5_0_5 : Tree 5 := join t5_0_2 t5_2_5
theorem t5_0_5K : Sorted t5_0_5 := merge t5_0_2K t5_2_5K (by decide +kernel)
def t5_5_7 : Tree 5 := join (one v5_5) (one v5_6)
theorem t5_5_7K : Sorted t5_5_7 := merge (single v5_5) (single v5_6) (by decide +kernel)
def t5_8_10 : Tree 5 := join (one v5_8) (one v5_9)
theorem t5_8_10K : Sorted t5_8_10 := merge (single v5_8) (single v5_9) (by decide +kernel)
def t5_7_10 : Tree 5 := join (one v5_7) t5_8_10
theorem t5_7_10K : Sorted t5_7_10 := merge (single v5_7) t5_8_10K (by decide +kernel)
def t5_5_10 : Tree 5 := join t5_5_7 t5_7_10
theorem t5_5_10K : Sorted t5_5_10 := merge t5_5_7K t5_7_10K (by decide +kernel)
def t5_0_10 : Tree 5 := join t5_0_5 t5_5_10
theorem t5_0_10K : Sorted t5_0_10 := merge t5_0_5K t5_5_10K (by decide +kernel)
def level5 : Tree 5 := t5_0_10
theorem sort5 : Sorted level5 := t5_0_10K

end Geodesics.Census
