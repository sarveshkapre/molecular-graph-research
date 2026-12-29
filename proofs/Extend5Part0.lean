import Order4
import Order5

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem to5_0 : advances (one v4_0) level5 :=
  stepOne v4_0 level5 []
    (by decide) (by decide +kernel) (by decide +kernel)
theorem to5_1 : advances (one v4_1) level5 :=
  stepOne v4_1 level5 [(14,[1,4,3,0,2]),(1,[1,3,2,0,4]),(4,[1,3,2,0,4]),(14,[1,2,3,0,4]),(3,[2,1,0,3,4]),(4,[1,3,4,0,2]),(2,[0,2,3,4,1])]
    (by decide) (by decide +kernel) (by decide +kernel)
theorem to5_2 : advances (one v4_2) level5 :=
  stepOne v4_2 level5 [(5,[1,4,2,3,0]),(5,[1,3,2,4,0]),(7,[1,3,4,2,0]),(5,[1,2,3,4,0]),(7,[1,2,4,3,0]),(7,[1,2,3,4,0]),(6,[0,2,3,4,1])]
    (by decide) (by decide +kernel) (by decide +kernel)
theorem to5_3 : advances (one v4_3) level5 :=
  stepOne v4_3 level5 [(3,[1,3,2,0,4]),(3,[1,2,3,0,4]),(2,[2,1,0,4,3])]
    (by decide) (by decide +kernel) (by decide +kernel)
theorem to5_4 : advances (one v4_4) level5 :=
  stepOne v4_4 level5 [(7,[4,2,3,0,1]),(7,[3,1,4,0,2]),(4,[3,1,0,2,4]),(7,[2,1,4,0,3]),(4,[2,1,0,3,4]),(6,[2,0,1,4,3]),(2,[2,0,1,4,3]),(7,[1,2,3,0,4]),(6,[1,0,2,3,4]),(4,[1,2,0,4,3]),(2,[1,0,2,3,4]),(4,[1,3,0,4,2]),(2,[1,0,3,2,4]),(2,[2,0,4,1,3])]
    (by decide) (by decide +kernel) (by decide +kernel)
theorem to5_5 : advances (one v4_5) level5 :=
  stepOne v4_5 level5 [(15,[2,1,4,3,0]),(15,[1,2,3,4,0]),(0,[0,3,4,1,2]),(5,[2,1,0,4,3]),(1,[2,1,0,3,4]),(7,[2,0,1,4,3]),(4,[0,3,4,1,2]),(5,[1,2,0,3,4]),(7,[1,0,2,3,4]),(1,[1,2,0,4,3]),(4,[0,4,3,2,1]),(14,[1,2,3,4,0]),(3,[0,1,4,3,2]),(3,[0,2,3,4,1])]
    (by decide) (by decide +kernel) (by decide +kernel)

end Geodesics.Census
