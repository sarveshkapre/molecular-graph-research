import Closed6
import Extend7Part0
import Extend7Part1

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward7 : advances level6 level7 := (stepJoin (stepJoin (stepJoin (stepJoin to7_0 (stepJoin to7_1 to7_2)) (stepJoin (stepJoin to7_3 to7_4) (stepJoin to7_5 to7_6))) (stepJoin (stepJoin to7_7 (stepJoin to7_8 to7_9)) (stepJoin (stepJoin to7_10 to7_11) (stepJoin to7_12 to7_13)))) (stepJoin (stepJoin (stepJoin to7_14 (stepJoin to7_15 to7_16)) (stepJoin (stepJoin to7_17 to7_18) (stepJoin to7_19 to7_20))) (stepJoin (stepJoin (stepJoin to7_21 to7_22) (stepJoin to7_23 to7_24)) (stepJoin (stepJoin to7_25 to7_26) (stepJoin to7_27 to7_28)))))
theorem full7 : full level7 := advance full6 forward7
theorem checked7 : checked 7 := check sort7 full7

end Geodesics.Census
