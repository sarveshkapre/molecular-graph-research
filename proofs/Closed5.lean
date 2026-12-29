import Closed4
import Extend5Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward5 : advances level4 level5 := (stepJoin (stepJoin to5_0 (stepJoin to5_1 to5_2)) (stepJoin to5_3 (stepJoin to5_4 to5_5)))
theorem full5 : full level5 := advance full4 forward5
theorem checked5 : checked 5 := check sort5 full5

end Geodesics.Census
