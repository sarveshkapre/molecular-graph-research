import Forest
import Order1

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem full1 : full level1 := root v1_0 rfl
theorem checked1 : checked 1 := check sort1 full1

end Geodesics.Census
