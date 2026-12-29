import Order2
import Order3

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem to3_0 : advances (one v2_0) level3 :=
  stepOne v2_0 level3 [(1,[2,0,1]),(1,[1,0,2]),(0,[0,1,2])]
    (by decide) (by decide +kernel) (by decide +kernel)

end Geodesics.Census
