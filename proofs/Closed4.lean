import Closed3
import Extend4Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward4 : advances level3 level4 := (stepJoin to4_0 to4_1)
theorem full4 : full level4 := advance full3 forward4
theorem checked4 : checked 4 := check sort4 full4

end Geodesics.Census
