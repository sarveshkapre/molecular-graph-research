import Closed8
import Extend9Part0
import Extend9Part1
import Extend9Part2
import Extend9Part3
import Extend9Part4
import Extend9Part5
import Extend9Part6
import Extend9Part7
import Extend9Part8

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
theorem forward9 : advances level8 level9 := (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin to9_0 (stepJoin to9_1 to9_2)) (stepJoin to9_3 (stepJoin to9_4 to9_5))) (stepJoin (stepJoin to9_6 (stepJoin to9_7 to9_8)) (stepJoin to9_9 (stepJoin to9_10 to9_11)))) (stepJoin (stepJoin (stepJoin to9_12 (stepJoin to9_13 to9_14)) (stepJoin to9_15 (stepJoin to9_16 to9_17))) (stepJoin (stepJoin to9_18 (stepJoin to9_19 to9_20)) (stepJoin to9_21 (stepJoin to9_22 to9_23))))) (stepJoin (stepJoin (stepJoin (stepJoin to9_24 (stepJoin to9_25 to9_26)) (stepJoin to9_27 (stepJoin to9_28 to9_29))) (stepJoin (stepJoin to9_30 (stepJoin to9_31 to9_32)) (stepJoin to9_33 (stepJoin to9_34 to9_35)))) (stepJoin (stepJoin (stepJoin to9_36 (stepJoin to9_37 to9_38)) (stepJoin to9_39 (stepJoin to9_40 to9_41))) (stepJoin (stepJoin to9_42 (stepJoin to9_43 to9_44)) (stepJoin to9_45 (stepJoin to9_46 to9_47)))))) (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin to9_48 (stepJoin to9_49 to9_50)) (stepJoin to9_51 (stepJoin to9_52 to9_53))) (stepJoin (stepJoin to9_54 (stepJoin to9_55 to9_56)) (stepJoin to9_57 (stepJoin to9_58 to9_59)))) (stepJoin (stepJoin (stepJoin to9_60 (stepJoin to9_61 to9_62)) (stepJoin to9_63 (stepJoin to9_64 to9_65))) (stepJoin (stepJoin to9_66 (stepJoin to9_67 to9_68)) (stepJoin to9_69 (stepJoin to9_70 to9_71))))) (stepJoin (stepJoin (stepJoin (stepJoin to9_72 (stepJoin to9_73 to9_74)) (stepJoin to9_75 (stepJoin to9_76 to9_77))) (stepJoin (stepJoin to9_78 (stepJoin to9_79 to9_80)) (stepJoin to9_81 (stepJoin to9_82 to9_83)))) (stepJoin (stepJoin (stepJoin to9_84 (stepJoin to9_85 to9_86)) (stepJoin to9_87 (stepJoin to9_88 to9_89))) (stepJoin (stepJoin to9_90 (stepJoin to9_91 to9_92)) (stepJoin (stepJoin to9_93 to9_94) (stepJoin to9_95 to9_96))))))) (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin to9_97 (stepJoin to9_98 to9_99)) (stepJoin to9_100 (stepJoin to9_101 to9_102))) (stepJoin (stepJoin to9_103 (stepJoin to9_104 to9_105)) (stepJoin to9_106 (stepJoin to9_107 to9_108)))) (stepJoin (stepJoin (stepJoin to9_109 (stepJoin to9_110 to9_111)) (stepJoin to9_112 (stepJoin to9_113 to9_114))) (stepJoin (stepJoin to9_115 (stepJoin to9_116 to9_117)) (stepJoin to9_118 (stepJoin to9_119 to9_120))))) (stepJoin (stepJoin (stepJoin (stepJoin to9_121 (stepJoin to9_122 to9_123)) (stepJoin to9_124 (stepJoin to9_125 to9_126))) (stepJoin (stepJoin to9_127 (stepJoin to9_128 to9_129)) (stepJoin to9_130 (stepJoin to9_131 to9_132)))) (stepJoin (stepJoin (stepJoin to9_133 (stepJoin to9_134 to9_135)) (stepJoin to9_136 (stepJoin to9_137 to9_138))) (stepJoin (stepJoin to9_139 (stepJoin to9_140 to9_141)) (stepJoin to9_142 (stepJoin to9_143 to9_144)))))) (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin to9_145 (stepJoin to9_146 to9_147)) (stepJoin to9_148 (stepJoin to9_149 to9_150))) (stepJoin (stepJoin to9_151 (stepJoin to9_152 to9_153)) (stepJoin to9_154 (stepJoin to9_155 to9_156)))) (stepJoin (stepJoin (stepJoin to9_157 (stepJoin to9_158 to9_159)) (stepJoin to9_160 (stepJoin to9_161 to9_162))) (stepJoin (stepJoin to9_163 (stepJoin to9_164 to9_165)) (stepJoin to9_166 (stepJoin to9_167 to9_168))))) (stepJoin (stepJoin (stepJoin (stepJoin to9_169 (stepJoin to9_170 to9_171)) (stepJoin to9_172 (stepJoin to9_173 to9_174))) (stepJoin (stepJoin to9_175 (stepJoin to9_176 to9_177)) (stepJoin to9_178 (stepJoin to9_179 to9_180)))) (stepJoin (stepJoin (stepJoin to9_181 (stepJoin to9_182 to9_183)) (stepJoin to9_184 (stepJoin to9_185 to9_186))) (stepJoin (stepJoin to9_187 (stepJoin to9_188 to9_189)) (stepJoin (stepJoin to9_190 to9_191) (stepJoin to9_192 to9_193))))))))
theorem full9 : full level9 := advance full8 forward9
theorem checked9 : checked 9 := check sort9 full9

end Geodesics.Census
