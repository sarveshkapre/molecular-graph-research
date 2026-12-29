import Closed2
import Extend3Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward3 : advances level2 level3 := to3_0
theorem full3 : full level3 := advance full2 forward3
theorem checked3 : checked 3 := check sort3 full3

end Geodesics.Census
