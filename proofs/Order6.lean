import Order6Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
def t6_1_3 : Tree 6 := join (one v6_1) (one v6_2)
theorem t6_1_3K : Sorted t6_1_3 := merge (single v6_1) (single v6_2) (by decide +kernel)
def t6_0_3 : Tree 6 := join (one v6_0) t6_1_3
theorem t6_0_3K : Sorted t6_0_3 := merge (single v6_0) t6_1_3K (by decide +kernel)
def t6_3_5 : Tree 6 := join (one v6_3) (one v6_4)
theorem t6_3_5K : Sorted t6_3_5 := merge (single v6_3) (single v6_4) (by decide +kernel)
def t6_5_7 : Tree 6 := join (one v6_5) (one v6_6)
theorem t6_5_7K : Sorted t6_5_7 := merge (single v6_5) (single v6_6) (by decide +kernel)
def t6_3_7 : Tree 6 := join t6_3_5 t6_5_7
theorem t6_3_7K : Sorted t6_3_7 := merge t6_3_5K t6_5_7K (by decide +kernel)
def t6_0_7 : Tree 6 := join t6_0_3 t6_3_7
theorem t6_0_7K : Sorted t6_0_7 := merge t6_0_3K t6_3_7K (by decide +kernel)
def t6_8_10 : Tree 6 := join (one v6_8) (one v6_9)
theorem t6_8_10K : Sorted t6_8_10 := merge (single v6_8) (single v6_9) (by decide +kernel)
def t6_7_10 : Tree 6 := join (one v6_7) t6_8_10
theorem t6_7_10K : Sorted t6_7_10 := merge (single v6_7) t6_8_10K (by decide +kernel)
def t6_10_12 : Tree 6 := join (one v6_10) (one v6_11)
theorem t6_10_12K : Sorted t6_10_12 := merge (single v6_10) (single v6_11) (by decide +kernel)
def t6_12_14 : Tree 6 := join (one v6_12) (one v6_13)
theorem t6_12_14K : Sorted t6_12_14 := merge (single v6_12) (single v6_13) (by decide +kernel)
def t6_10_14 : Tree 6 := join t6_10_12 t6_12_14
theorem t6_10_14K : Sorted t6_10_14 := merge t6_10_12K t6_12_14K (by decide +kernel)
def t6_7_14 : Tree 6 := join t6_7_10 t6_10_14
theorem t6_7_14K : Sorted t6_7_14 := merge t6_7_10K t6_10_14K (by decide +kernel)
def t6_0_14 : Tree 6 := join t6_0_7 t6_7_14
theorem t6_0_14K : Sorted t6_0_14 := merge t6_0_7K t6_7_14K (by decide +kernel)
def t6_15_17 : Tree 6 := join (one v6_15) (one v6_16)
theorem t6_15_17K : Sorted t6_15_17 := merge (single v6_15) (single v6_16) (by decide +kernel)
def t6_14_17 : Tree 6 := join (one v6_14) t6_15_17
theorem t6_14_17K : Sorted t6_14_17 := merge (single v6_14) t6_15_17K (by decide +kernel)
def t6_17_19 : Tree 6 := join (one v6_17) (one v6_18)
theorem t6_17_19K : Sorted t6_17_19 := merge (single v6_17) (single v6_18) (by decide +kernel)
def t6_19_21 : Tree 6 := join (one v6_19) (one v6_20)
theorem t6_19_21K : Sorted t6_19_21 := merge (single v6_19) (single v6_20) (by decide +kernel)
def t6_17_21 : Tree 6 := join t6_17_19 t6_19_21
theorem t6_17_21K : Sorted t6_17_21 := merge t6_17_19K t6_19_21K (by decide +kernel)
def t6_14_21 : Tree 6 := join t6_14_17 t6_17_21
theorem t6_14_21K : Sorted t6_14_21 := merge t6_14_17K t6_17_21K (by decide +kernel)
def t6_21_23 : Tree 6 := join (one v6_21) (one v6_22)
theorem t6_21_23K : Sorted t6_21_23 := merge (single v6_21) (single v6_22) (by decide +kernel)
def t6_23_25 : Tree 6 := join (one v6_23) (one v6_24)
theorem t6_23_25K : Sorted t6_23_25 := merge (single v6_23) (single v6_24) (by decide +kernel)
def t6_21_25 : Tree 6 := join t6_21_23 t6_23_25
theorem t6_21_25K : Sorted t6_21_25 := merge t6_21_23K t6_23_25K (by decide +kernel)
def t6_25_27 : Tree 6 := join (one v6_25) (one v6_26)
theorem t6_25_27K : Sorted t6_25_27 := merge (single v6_25) (single v6_26) (by decide +kernel)
def t6_27_29 : Tree 6 := join (one v6_27) (one v6_28)
theorem t6_27_29K : Sorted t6_27_29 := merge (single v6_27) (single v6_28) (by decide +kernel)
def t6_25_29 : Tree 6 := join t6_25_27 t6_27_29
theorem t6_25_29K : Sorted t6_25_29 := merge t6_25_27K t6_27_29K (by decide +kernel)
def t6_21_29 : Tree 6 := join t6_21_25 t6_25_29
theorem t6_21_29K : Sorted t6_21_29 := merge t6_21_25K t6_25_29K (by decide +kernel)
def t6_14_29 : Tree 6 := join t6_14_21 t6_21_29
theorem t6_14_29K : Sorted t6_14_29 := merge t6_14_21K t6_21_29K (by decide +kernel)
def t6_0_29 : Tree 6 := join t6_0_14 t6_14_29
theorem t6_0_29K : Sorted t6_0_29 := merge t6_0_14K t6_14_29K (by decide +kernel)
def level6 : Tree 6 := t6_0_29
theorem sort6 : Sorted level6 := t6_0_29K

end Geodesics.Census
