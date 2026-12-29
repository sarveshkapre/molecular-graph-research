import Closed1
import Extend2Part0

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward2 : advances level1 level2 := to2_0
theorem full2 : full level2 := advance full1 forward2
theorem checked2 : checked 2 := check sort2 full2

end Geodesics.Census
