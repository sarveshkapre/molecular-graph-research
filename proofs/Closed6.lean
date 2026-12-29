import Closed5
import Extend6Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward6 : advances level5 level6 := (stepJoin (stepJoin (stepJoin to6_0 to6_1) (stepJoin to6_2 (stepJoin to6_3 to6_4))) (stepJoin (stepJoin to6_5 to6_6) (stepJoin to6_7 (stepJoin to6_8 to6_9))))
theorem full6 : full level6 := advance full5 forward6
theorem checked6 : checked 6 := check sort6 full6

end Geodesics.Census
