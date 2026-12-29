import Order3
import Order4

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem to4_0 : advances (one v3_0) level4 :=
  stepOne v3_0 level4 [(2,[3,1,0,2]),(2,[2,1,0,3]),(1,[2,0,1,3]),(2,[1,2,0,3]),(1,[1,0,2,3]),(1,[1,0,3,2]),(0,[0,1,2,3])]
    (by decide) (by decide +kernel) (by decide +kernel)
theorem to4_1 : advances (one v3_1) level4 :=
  stepOne v3_1 level4 [(7,[1,3,2,0]),(7,[1,2,3,0]),(3,[0,2,3,1]),(6,[1,0,2,3]),(2,[1,0,2,3]),(2,[1,0,3,2]),(1,[0,2,3,1])]
    (by decide) (by decide +kernel) (by decide +kernel)

end Geodesics.Census
