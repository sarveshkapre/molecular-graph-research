import Order1
import Order2

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem to2_0 : advances (one v1_0) level2 :=
  stepOne v1_0 level2 [(0,[0,1])]
    (by decide) (by decide +kernel) (by decide +kernel)

end Geodesics.Census
