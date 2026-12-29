import Closed7
import Extend8Part0
import Extend8Part1
import Extend8Part2

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward8 : advances level7 level8 := (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin to8_0 to8_1) (stepJoin to8_2 to8_3)) (stepJoin (stepJoin to8_4 to8_5) (stepJoin to8_6 to8_7))) (stepJoin (stepJoin (stepJoin to8_8 to8_9) (stepJoin to8_10 to8_11)) (stepJoin (stepJoin to8_12 to8_13) (stepJoin to8_14 to8_15)))) (stepJoin (stepJoin (stepJoin (stepJoin to8_16 to8_17) (stepJoin to8_18 to8_19)) (stepJoin (stepJoin to8_20 to8_21) (stepJoin to8_22 to8_23))) (stepJoin (stepJoin (stepJoin to8_24 to8_25) (stepJoin to8_26 to8_27)) (stepJoin (stepJoin to8_28 to8_29) (stepJoin to8_30 to8_31))))) (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin to8_32 to8_33) (stepJoin to8_34 to8_35)) (stepJoin (stepJoin to8_36 to8_37) (stepJoin to8_38 to8_39))) (stepJoin (stepJoin (stepJoin to8_40 to8_41) (stepJoin to8_42 to8_43)) (stepJoin (stepJoin to8_44 to8_45) (stepJoin to8_46 to8_47)))) (stepJoin (stepJoin (stepJoin (stepJoin to8_48 to8_49) (stepJoin to8_50 to8_51)) (stepJoin (stepJoin to8_52 to8_53) (stepJoin to8_54 to8_55))) (stepJoin (stepJoin (stepJoin to8_56 to8_57) (stepJoin to8_58 to8_59)) (stepJoin (stepJoin to8_60 to8_61) (stepJoin to8_62 to8_63))))))
theorem full8 : full level8 := advance full7 forward8
theorem checked8 : checked 8 := check sort8 full8

end Geodesics.Census
