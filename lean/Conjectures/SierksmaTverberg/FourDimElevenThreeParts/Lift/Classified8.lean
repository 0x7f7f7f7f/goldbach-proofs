import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Lift.Rows44
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Lift.Rows53
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Lift.Rows62

namespace ElevenGeom.Recovery.Seven

lemma covered44_0 : ¬ reached 4 4 (reg44.item 0) :=
  Segment.complete part44_0_0
lemma covered44_1 : ¬ reached 4 4 (reg44.item 1) :=
  Segment.complete part44_1_0
lemma covered44_2 : ¬ reached 4 4 (reg44.item 2) :=
  Segment.complete part44_2_0
lemma covered44_3 : ¬ reached 4 4 (reg44.item 3) :=
  Segment.complete part44_3_0
lemma covered44_4 : ¬ reached 4 4 (reg44.item 4) :=
  Segment.complete part44_4_0
lemma covered44_5 : ¬ reached 4 4 (reg44.item 5) :=
  Segment.complete part44_5_0
lemma covered44_6 : ¬ reached 4 4 (reg44.item 6) :=
  Segment.complete (Segment.attach
  part44_6_0 (Segment.attach
  part44_6_1 part44_6_2))
lemma covered44_7 : ¬ reached 4 4 (reg44.item 7) :=
  Segment.complete part44_7_0
lemma covered44_8 : ¬ reached 4 4 (reg44.item 8) :=
  Segment.complete part44_8_0
lemma covered44_9 : ¬ reached 4 4 (reg44.item 9) :=
  Segment.complete part44_9_0
lemma covered44_10 : ¬ reached 4 4 (reg44.item 10) :=
  Segment.complete part44_10_0
lemma covered44_11 : ¬ reached 4 4 (reg44.item 11) :=
  Segment.complete part44_11_0
lemma covered44_12 : ¬ reached 4 4 (reg44.item 12) :=
  Segment.complete (Segment.attach
  (Segment.attach
  part44_12_0 part44_12_1) (Segment.attach
  part44_12_2 part44_12_3))
lemma covered44_13 : ¬ reached 4 4 (reg44.item 13) :=
  Segment.complete (Segment.attach
  (Segment.attach
  part44_13_0 part44_13_1) (Segment.attach
  part44_13_2 part44_13_3))
lemma covered44_14 : ¬ reached 4 4 (reg44.item 14) :=
  Segment.complete part44_14_0
lemma covered44_15 : ¬ reached 4 4 (reg44.item 15) :=
  Segment.complete part44_15_0
lemma covered44_16 : ¬ reached 4 4 (reg44.item 16) :=
  Segment.complete part44_16_0
lemma covered44_17 : ¬ reached 4 4 (reg44.item 17) :=
  Segment.complete part44_17_0
lemma covered44_18 : ¬ reached 4 4 (reg44.item 18) :=
  Segment.complete (Segment.attach
  part44_18_0 part44_18_1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem closed44 : ∀ code ∈ shapes4, ¬ pending (decode 4 code) 4 :=
  recovering44 (Covered.finish (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered44_0) (Covered.one covered44_1)) (Covered.pair
  (Covered.one covered44_2) (Covered.one covered44_3))) (Covered.pair
  (Covered.pair
  (Covered.one covered44_4) (Covered.one covered44_5)) (Covered.pair
  (Covered.one covered44_6) (Covered.pair
  (Covered.one covered44_7) (Covered.one covered44_8))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered44_9) (Covered.one covered44_10)) (Covered.pair
  (Covered.one covered44_11) (Covered.pair
  (Covered.one covered44_12) (Covered.one covered44_13)))) (Covered.pair
  (Covered.pair
  (Covered.one covered44_14) (Covered.one covered44_15)) (Covered.pair
  (Covered.one covered44_16) (Covered.pair
  (Covered.one covered44_17) (Covered.one covered44_18)))))))


lemma covered53_0 : ¬ reached 5 3 (reg53.item 0) :=
  Segment.complete part53_0_0
lemma covered53_1 : ¬ reached 5 3 (reg53.item 1) :=
  Segment.complete part53_1_0
lemma covered53_2 : ¬ reached 5 3 (reg53.item 2) :=
  Segment.complete part53_2_0
lemma covered53_3 : ¬ reached 5 3 (reg53.item 3) :=
  Segment.complete part53_3_0
lemma covered53_4 : ¬ reached 5 3 (reg53.item 4) :=
  Segment.complete part53_4_0
lemma covered53_5 : ¬ reached 5 3 (reg53.item 5) :=
  Segment.complete part53_5_0
lemma covered53_6 : ¬ reached 5 3 (reg53.item 6) :=
  Segment.complete part53_6_0
lemma covered53_7 : ¬ reached 5 3 (reg53.item 7) :=
  Segment.complete part53_7_0
lemma covered53_8 : ¬ reached 5 3 (reg53.item 8) :=
  Segment.complete part53_8_0
lemma covered53_9 : ¬ reached 5 3 (reg53.item 9) :=
  Segment.complete part53_9_0
lemma covered53_10 : ¬ reached 5 3 (reg53.item 10) :=
  Segment.complete part53_10_0
lemma covered53_11 : ¬ reached 5 3 (reg53.item 11) :=
  Segment.complete part53_11_0
lemma covered53_12 : ¬ reached 5 3 (reg53.item 12) :=
  Segment.complete part53_12_0
lemma covered53_13 : ¬ reached 5 3 (reg53.item 13) :=
  Segment.complete part53_13_0
lemma covered53_14 : ¬ reached 5 3 (reg53.item 14) :=
  Segment.complete part53_14_0
lemma covered53_15 : ¬ reached 5 3 (reg53.item 15) :=
  Segment.complete part53_15_0
lemma covered53_16 : ¬ reached 5 3 (reg53.item 16) :=
  Segment.complete part53_16_0
lemma covered53_17 : ¬ reached 5 3 (reg53.item 17) :=
  Segment.complete part53_17_0
lemma covered53_18 : ¬ reached 5 3 (reg53.item 18) :=
  Segment.complete part53_18_0
lemma covered53_19 : ¬ reached 5 3 (reg53.item 19) :=
  Segment.complete part53_19_0
lemma covered53_20 : ¬ reached 5 3 (reg53.item 20) :=
  Segment.complete part53_20_0
lemma covered53_21 : ¬ reached 5 3 (reg53.item 21) :=
  Segment.complete part53_21_0
lemma covered53_22 : ¬ reached 5 3 (reg53.item 22) :=
  Segment.complete part53_22_0
lemma covered53_23 : ¬ reached 5 3 (reg53.item 23) :=
  Segment.complete part53_23_0
lemma covered53_24 : ¬ reached 5 3 (reg53.item 24) :=
  Segment.complete part53_24_0
lemma covered53_25 : ¬ reached 5 3 (reg53.item 25) :=
  Segment.complete part53_25_0
lemma covered53_26 : ¬ reached 5 3 (reg53.item 26) :=
  Segment.complete part53_26_0
lemma covered53_27 : ¬ reached 5 3 (reg53.item 27) :=
  Segment.complete part53_27_0
lemma covered53_28 : ¬ reached 5 3 (reg53.item 28) :=
  Segment.complete part53_28_0
lemma covered53_29 : ¬ reached 5 3 (reg53.item 29) :=
  Segment.complete part53_29_0
lemma covered53_30 : ¬ reached 5 3 (reg53.item 30) :=
  Segment.complete part53_30_0
lemma covered53_31 : ¬ reached 5 3 (reg53.item 31) :=
  Segment.complete part53_31_0
lemma covered53_32 : ¬ reached 5 3 (reg53.item 32) :=
  Segment.complete part53_32_0
lemma covered53_33 : ¬ reached 5 3 (reg53.item 33) :=
  Segment.complete part53_33_0
lemma covered53_34 : ¬ reached 5 3 (reg53.item 34) :=
  Segment.complete part53_34_0
lemma covered53_35 : ¬ reached 5 3 (reg53.item 35) :=
  Segment.complete part53_35_0
lemma covered53_36 : ¬ reached 5 3 (reg53.item 36) :=
  Segment.complete part53_36_0
lemma covered53_37 : ¬ reached 5 3 (reg53.item 37) :=
  Segment.complete part53_37_0
lemma covered53_38 : ¬ reached 5 3 (reg53.item 38) :=
  Segment.complete part53_38_0
lemma covered53_39 : ¬ reached 5 3 (reg53.item 39) :=
  Segment.complete part53_39_0
lemma covered53_40 : ¬ reached 5 3 (reg53.item 40) :=
  Segment.complete part53_40_0
lemma covered53_41 : ¬ reached 5 3 (reg53.item 41) :=
  Segment.complete part53_41_0
lemma covered53_42 : ¬ reached 5 3 (reg53.item 42) :=
  Segment.complete part53_42_0
lemma covered53_43 : ¬ reached 5 3 (reg53.item 43) :=
  Segment.complete part53_43_0
lemma covered53_44 : ¬ reached 5 3 (reg53.item 44) :=
  Segment.complete part53_44_0
lemma covered53_45 : ¬ reached 5 3 (reg53.item 45) :=
  Segment.complete part53_45_0
lemma covered53_46 : ¬ reached 5 3 (reg53.item 46) :=
  Segment.complete part53_46_0
lemma covered53_47 : ¬ reached 5 3 (reg53.item 47) :=
  Segment.complete part53_47_0
lemma covered53_48 : ¬ reached 5 3 (reg53.item 48) :=
  Segment.complete part53_48_0
lemma covered53_49 : ¬ reached 5 3 (reg53.item 49) :=
  Segment.complete part53_49_0
lemma covered53_50 : ¬ reached 5 3 (reg53.item 50) :=
  Segment.complete part53_50_0
lemma covered53_51 : ¬ reached 5 3 (reg53.item 51) :=
  Segment.complete part53_51_0
lemma covered53_52 : ¬ reached 5 3 (reg53.item 52) :=
  Segment.complete part53_52_0
lemma covered53_53 : ¬ reached 5 3 (reg53.item 53) :=
  Segment.complete part53_53_0
lemma covered53_54 : ¬ reached 5 3 (reg53.item 54) :=
  Segment.complete part53_54_0
lemma covered53_55 : ¬ reached 5 3 (reg53.item 55) :=
  Segment.complete part53_55_0
lemma covered53_56 : ¬ reached 5 3 (reg53.item 56) :=
  Segment.complete part53_56_0
lemma covered53_57 : ¬ reached 5 3 (reg53.item 57) :=
  Segment.complete part53_57_0
lemma covered53_58 : ¬ reached 5 3 (reg53.item 58) :=
  Segment.complete part53_58_0
lemma covered53_59 : ¬ reached 5 3 (reg53.item 59) :=
  Segment.complete part53_59_0
lemma covered53_60 : ¬ reached 5 3 (reg53.item 60) :=
  Segment.complete part53_60_0
lemma covered53_61 : ¬ reached 5 3 (reg53.item 61) :=
  Segment.complete part53_61_0
lemma covered53_62 : ¬ reached 5 3 (reg53.item 62) :=
  Segment.complete part53_62_0
lemma covered53_63 : ¬ reached 5 3 (reg53.item 63) :=
  Segment.complete part53_63_0
lemma covered53_64 : ¬ reached 5 3 (reg53.item 64) :=
  Segment.complete part53_64_0
lemma covered53_65 : ¬ reached 5 3 (reg53.item 65) :=
  Segment.complete part53_65_0
lemma covered53_66 : ¬ reached 5 3 (reg53.item 66) :=
  Segment.complete part53_66_0
lemma covered53_67 : ¬ reached 5 3 (reg53.item 67) :=
  Segment.complete part53_67_0
lemma covered53_68 : ¬ reached 5 3 (reg53.item 68) :=
  Segment.complete part53_68_0
lemma covered53_69 : ¬ reached 5 3 (reg53.item 69) :=
  Segment.complete part53_69_0
lemma covered53_70 : ¬ reached 5 3 (reg53.item 70) :=
  Segment.complete part53_70_0
lemma covered53_71 : ¬ reached 5 3 (reg53.item 71) :=
  Segment.complete part53_71_0
lemma covered53_72 : ¬ reached 5 3 (reg53.item 72) :=
  Segment.complete part53_72_0
lemma covered53_73 : ¬ reached 5 3 (reg53.item 73) :=
  Segment.complete part53_73_0
lemma covered53_74 : ¬ reached 5 3 (reg53.item 74) :=
  Segment.complete part53_74_0
lemma covered53_75 : ¬ reached 5 3 (reg53.item 75) :=
  Segment.complete part53_75_0
lemma covered53_76 : ¬ reached 5 3 (reg53.item 76) :=
  Segment.complete part53_76_0
lemma covered53_77 : ¬ reached 5 3 (reg53.item 77) :=
  Segment.complete part53_77_0
lemma covered53_78 : ¬ reached 5 3 (reg53.item 78) :=
  Segment.complete part53_78_0
lemma covered53_79 : ¬ reached 5 3 (reg53.item 79) :=
  Segment.complete part53_79_0
lemma covered53_80 : ¬ reached 5 3 (reg53.item 80) :=
  Segment.complete part53_80_0
lemma covered53_81 : ¬ reached 5 3 (reg53.item 81) :=
  Segment.complete part53_81_0
lemma covered53_82 : ¬ reached 5 3 (reg53.item 82) :=
  Segment.complete part53_82_0
lemma covered53_83 : ¬ reached 5 3 (reg53.item 83) :=
  Segment.complete part53_83_0
lemma covered53_84 : ¬ reached 5 3 (reg53.item 84) :=
  Segment.complete part53_84_0
lemma covered53_85 : ¬ reached 5 3 (reg53.item 85) :=
  Segment.complete part53_85_0
lemma covered53_86 : ¬ reached 5 3 (reg53.item 86) :=
  Segment.complete part53_86_0
lemma covered53_87 : ¬ reached 5 3 (reg53.item 87) :=
  Segment.complete part53_87_0
lemma covered53_88 : ¬ reached 5 3 (reg53.item 88) :=
  Segment.complete part53_88_0
lemma covered53_89 : ¬ reached 5 3 (reg53.item 89) :=
  Segment.complete part53_89_0
lemma covered53_90 : ¬ reached 5 3 (reg53.item 90) :=
  Segment.complete part53_90_0
lemma covered53_91 : ¬ reached 5 3 (reg53.item 91) :=
  Segment.complete part53_91_0
lemma covered53_92 : ¬ reached 5 3 (reg53.item 92) :=
  Segment.complete part53_92_0
lemma covered53_93 : ¬ reached 5 3 (reg53.item 93) :=
  Segment.complete part53_93_0
lemma covered53_94 : ¬ reached 5 3 (reg53.item 94) :=
  Segment.complete part53_94_0
lemma covered53_95 : ¬ reached 5 3 (reg53.item 95) :=
  Segment.complete part53_95_0
lemma covered53_96 : ¬ reached 5 3 (reg53.item 96) :=
  Segment.complete part53_96_0
lemma covered53_97 : ¬ reached 5 3 (reg53.item 97) :=
  Segment.complete part53_97_0
lemma covered53_98 : ¬ reached 5 3 (reg53.item 98) :=
  Segment.complete part53_98_0
lemma covered53_99 : ¬ reached 5 3 (reg53.item 99) :=
  Segment.complete part53_99_0
lemma covered53_100 : ¬ reached 5 3 (reg53.item 100) :=
  Segment.complete part53_100_0
lemma covered53_101 : ¬ reached 5 3 (reg53.item 101) :=
  Segment.complete part53_101_0
lemma covered53_102 : ¬ reached 5 3 (reg53.item 102) :=
  Segment.complete part53_102_0
lemma covered53_103 : ¬ reached 5 3 (reg53.item 103) :=
  Segment.complete part53_103_0
lemma covered53_104 : ¬ reached 5 3 (reg53.item 104) :=
  Segment.complete part53_104_0
lemma covered53_105 : ¬ reached 5 3 (reg53.item 105) :=
  Segment.complete part53_105_0
lemma covered53_106 : ¬ reached 5 3 (reg53.item 106) :=
  Segment.complete part53_106_0
lemma covered53_107 : ¬ reached 5 3 (reg53.item 107) :=
  Segment.complete part53_107_0
lemma covered53_108 : ¬ reached 5 3 (reg53.item 108) :=
  Segment.complete part53_108_0
lemma covered53_109 : ¬ reached 5 3 (reg53.item 109) :=
  Segment.complete part53_109_0
lemma covered53_110 : ¬ reached 5 3 (reg53.item 110) :=
  Segment.complete part53_110_0
lemma covered53_111 : ¬ reached 5 3 (reg53.item 111) :=
  Segment.complete part53_111_0
lemma covered53_112 : ¬ reached 5 3 (reg53.item 112) :=
  Segment.complete part53_112_0
lemma covered53_113 : ¬ reached 5 3 (reg53.item 113) :=
  Segment.complete part53_113_0
lemma covered53_114 : ¬ reached 5 3 (reg53.item 114) :=
  Segment.complete part53_114_0
lemma covered53_115 : ¬ reached 5 3 (reg53.item 115) :=
  Segment.complete part53_115_0
lemma covered53_116 : ¬ reached 5 3 (reg53.item 116) :=
  Segment.complete part53_116_0
lemma covered53_117 : ¬ reached 5 3 (reg53.item 117) :=
  Segment.complete part53_117_0
lemma covered53_118 : ¬ reached 5 3 (reg53.item 118) :=
  Segment.complete part53_118_0
lemma covered53_119 : ¬ reached 5 3 (reg53.item 119) :=
  Segment.complete part53_119_0
lemma covered53_120 : ¬ reached 5 3 (reg53.item 120) :=
  Segment.complete part53_120_0
lemma covered53_121 : ¬ reached 5 3 (reg53.item 121) :=
  Segment.complete part53_121_0
lemma covered53_122 : ¬ reached 5 3 (reg53.item 122) :=
  Segment.complete part53_122_0
lemma covered53_123 : ¬ reached 5 3 (reg53.item 123) :=
  Segment.complete part53_123_0
lemma covered53_124 : ¬ reached 5 3 (reg53.item 124) :=
  Segment.complete part53_124_0
lemma covered53_125 : ¬ reached 5 3 (reg53.item 125) :=
  Segment.complete part53_125_0
lemma covered53_126 : ¬ reached 5 3 (reg53.item 126) :=
  Segment.complete part53_126_0
lemma covered53_127 : ¬ reached 5 3 (reg53.item 127) :=
  Segment.complete part53_127_0
lemma covered53_128 : ¬ reached 5 3 (reg53.item 128) :=
  Segment.complete part53_128_0
lemma covered53_129 : ¬ reached 5 3 (reg53.item 129) :=
  Segment.complete part53_129_0
lemma covered53_130 : ¬ reached 5 3 (reg53.item 130) :=
  Segment.complete part53_130_0
lemma covered53_131 : ¬ reached 5 3 (reg53.item 131) :=
  Segment.complete part53_131_0
lemma covered53_132 : ¬ reached 5 3 (reg53.item 132) :=
  Segment.complete part53_132_0
lemma covered53_133 : ¬ reached 5 3 (reg53.item 133) :=
  Segment.complete part53_133_0
lemma covered53_134 : ¬ reached 5 3 (reg53.item 134) :=
  Segment.complete part53_134_0
lemma covered53_135 : ¬ reached 5 3 (reg53.item 135) :=
  Segment.complete part53_135_0
lemma covered53_136 : ¬ reached 5 3 (reg53.item 136) :=
  Segment.complete part53_136_0
lemma covered53_137 : ¬ reached 5 3 (reg53.item 137) :=
  Segment.complete part53_137_0
lemma covered53_138 : ¬ reached 5 3 (reg53.item 138) :=
  Segment.complete part53_138_0
lemma covered53_139 : ¬ reached 5 3 (reg53.item 139) :=
  Segment.complete part53_139_0
lemma covered53_140 : ¬ reached 5 3 (reg53.item 140) :=
  Segment.complete part53_140_0
lemma covered53_141 : ¬ reached 5 3 (reg53.item 141) :=
  Segment.complete part53_141_0
lemma covered53_142 : ¬ reached 5 3 (reg53.item 142) :=
  Segment.complete part53_142_0
lemma covered53_143 : ¬ reached 5 3 (reg53.item 143) :=
  Segment.complete part53_143_0
lemma covered53_144 : ¬ reached 5 3 (reg53.item 144) :=
  Segment.complete part53_144_0
lemma covered53_145 : ¬ reached 5 3 (reg53.item 145) :=
  Segment.complete part53_145_0
lemma covered53_146 : ¬ reached 5 3 (reg53.item 146) :=
  Segment.complete part53_146_0
lemma covered53_147 : ¬ reached 5 3 (reg53.item 147) :=
  Segment.complete part53_147_0
lemma covered53_148 : ¬ reached 5 3 (reg53.item 148) :=
  Segment.complete part53_148_0
lemma covered53_149 : ¬ reached 5 3 (reg53.item 149) :=
  Segment.complete part53_149_0
lemma covered53_150 : ¬ reached 5 3 (reg53.item 150) :=
  Segment.complete part53_150_0
lemma covered53_151 : ¬ reached 5 3 (reg53.item 151) :=
  Segment.complete part53_151_0
lemma covered53_152 : ¬ reached 5 3 (reg53.item 152) :=
  Segment.complete part53_152_0
lemma covered53_153 : ¬ reached 5 3 (reg53.item 153) :=
  Segment.complete part53_153_0
lemma covered53_154 : ¬ reached 5 3 (reg53.item 154) :=
  Segment.complete part53_154_0
lemma covered53_155 : ¬ reached 5 3 (reg53.item 155) :=
  Segment.complete part53_155_0
lemma covered53_156 : ¬ reached 5 3 (reg53.item 156) :=
  Segment.complete part53_156_0
lemma covered53_157 : ¬ reached 5 3 (reg53.item 157) :=
  Segment.complete part53_157_0
lemma covered53_158 : ¬ reached 5 3 (reg53.item 158) :=
  Segment.complete part53_158_0
lemma covered53_159 : ¬ reached 5 3 (reg53.item 159) :=
  Segment.complete part53_159_0
lemma covered53_160 : ¬ reached 5 3 (reg53.item 160) :=
  Segment.complete part53_160_0
lemma covered53_161 : ¬ reached 5 3 (reg53.item 161) :=
  Segment.complete part53_161_0
lemma covered53_162 : ¬ reached 5 3 (reg53.item 162) :=
  Segment.complete part53_162_0
lemma covered53_163 : ¬ reached 5 3 (reg53.item 163) :=
  Segment.complete part53_163_0
lemma covered53_164 : ¬ reached 5 3 (reg53.item 164) :=
  Segment.complete part53_164_0
lemma covered53_165 : ¬ reached 5 3 (reg53.item 165) :=
  Segment.complete part53_165_0
lemma covered53_166 : ¬ reached 5 3 (reg53.item 166) :=
  Segment.complete part53_166_0
lemma covered53_167 : ¬ reached 5 3 (reg53.item 167) :=
  Segment.complete part53_167_0
lemma covered53_168 : ¬ reached 5 3 (reg53.item 168) :=
  Segment.complete part53_168_0
lemma covered53_169 : ¬ reached 5 3 (reg53.item 169) :=
  Segment.complete part53_169_0
lemma covered53_170 : ¬ reached 5 3 (reg53.item 170) :=
  Segment.complete part53_170_0
lemma covered53_171 : ¬ reached 5 3 (reg53.item 171) :=
  Segment.complete part53_171_0
lemma covered53_172 : ¬ reached 5 3 (reg53.item 172) :=
  Segment.complete part53_172_0
lemma covered53_173 : ¬ reached 5 3 (reg53.item 173) :=
  Segment.complete part53_173_0
lemma covered53_174 : ¬ reached 5 3 (reg53.item 174) :=
  Segment.complete part53_174_0
lemma covered53_175 : ¬ reached 5 3 (reg53.item 175) :=
  Segment.complete part53_175_0
lemma covered53_176 : ¬ reached 5 3 (reg53.item 176) :=
  Segment.complete part53_176_0
lemma covered53_177 : ¬ reached 5 3 (reg53.item 177) :=
  Segment.complete part53_177_0
lemma covered53_178 : ¬ reached 5 3 (reg53.item 178) :=
  Segment.complete part53_178_0
lemma covered53_179 : ¬ reached 5 3 (reg53.item 179) :=
  Segment.complete part53_179_0
lemma covered53_180 : ¬ reached 5 3 (reg53.item 180) :=
  Segment.complete part53_180_0
lemma covered53_181 : ¬ reached 5 3 (reg53.item 181) :=
  Segment.complete part53_181_0
lemma covered53_182 : ¬ reached 5 3 (reg53.item 182) :=
  Segment.complete part53_182_0
lemma covered53_183 : ¬ reached 5 3 (reg53.item 183) :=
  Segment.complete part53_183_0
lemma covered53_184 : ¬ reached 5 3 (reg53.item 184) :=
  Segment.complete part53_184_0
lemma covered53_185 : ¬ reached 5 3 (reg53.item 185) :=
  Segment.complete part53_185_0
lemma covered53_186 : ¬ reached 5 3 (reg53.item 186) :=
  Segment.complete part53_186_0
lemma covered53_187 : ¬ reached 5 3 (reg53.item 187) :=
  Segment.complete part53_187_0
lemma covered53_188 : ¬ reached 5 3 (reg53.item 188) :=
  Segment.complete part53_188_0
lemma covered53_189 : ¬ reached 5 3 (reg53.item 189) :=
  Segment.complete part53_189_0
lemma covered53_190 : ¬ reached 5 3 (reg53.item 190) :=
  Segment.complete part53_190_0
lemma covered53_191 : ¬ reached 5 3 (reg53.item 191) :=
  Segment.complete part53_191_0
lemma covered53_192 : ¬ reached 5 3 (reg53.item 192) :=
  Segment.complete part53_192_0
lemma covered53_193 : ¬ reached 5 3 (reg53.item 193) :=
  Segment.complete part53_193_0
lemma covered53_194 : ¬ reached 5 3 (reg53.item 194) :=
  Segment.complete part53_194_0
lemma covered53_195 : ¬ reached 5 3 (reg53.item 195) :=
  Segment.complete part53_195_0
lemma covered53_196 : ¬ reached 5 3 (reg53.item 196) :=
  Segment.complete part53_196_0
lemma covered53_197 : ¬ reached 5 3 (reg53.item 197) :=
  Segment.complete part53_197_0
lemma covered53_198 : ¬ reached 5 3 (reg53.item 198) :=
  Segment.complete part53_198_0
lemma covered53_199 : ¬ reached 5 3 (reg53.item 199) :=
  Segment.complete part53_199_0
lemma covered53_200 : ¬ reached 5 3 (reg53.item 200) :=
  Segment.complete part53_200_0
lemma covered53_201 : ¬ reached 5 3 (reg53.item 201) :=
  Segment.complete part53_201_0
lemma covered53_202 : ¬ reached 5 3 (reg53.item 202) :=
  Segment.complete part53_202_0
lemma covered53_203 : ¬ reached 5 3 (reg53.item 203) :=
  Segment.complete part53_203_0
lemma covered53_204 : ¬ reached 5 3 (reg53.item 204) :=
  Segment.complete part53_204_0
lemma covered53_205 : ¬ reached 5 3 (reg53.item 205) :=
  Segment.complete part53_205_0
lemma covered53_206 : ¬ reached 5 3 (reg53.item 206) :=
  Segment.complete part53_206_0
lemma covered53_207 : ¬ reached 5 3 (reg53.item 207) :=
  Segment.complete part53_207_0
lemma covered53_208 : ¬ reached 5 3 (reg53.item 208) :=
  Segment.complete part53_208_0
lemma covered53_209 : ¬ reached 5 3 (reg53.item 209) :=
  Segment.complete part53_209_0
lemma covered53_210 : ¬ reached 5 3 (reg53.item 210) :=
  Segment.complete part53_210_0
lemma covered53_211 : ¬ reached 5 3 (reg53.item 211) :=
  Segment.complete part53_211_0
lemma covered53_212 : ¬ reached 5 3 (reg53.item 212) :=
  Segment.complete part53_212_0
lemma covered53_213 : ¬ reached 5 3 (reg53.item 213) :=
  Segment.complete part53_213_0
lemma covered53_214 : ¬ reached 5 3 (reg53.item 214) :=
  Segment.complete part53_214_0
lemma covered53_215 : ¬ reached 5 3 (reg53.item 215) :=
  Segment.complete part53_215_0
lemma covered53_216 : ¬ reached 5 3 (reg53.item 216) :=
  Segment.complete part53_216_0
lemma covered53_217 : ¬ reached 5 3 (reg53.item 217) :=
  Segment.complete part53_217_0
lemma covered53_218 : ¬ reached 5 3 (reg53.item 218) :=
  Segment.complete part53_218_0
lemma covered53_219 : ¬ reached 5 3 (reg53.item 219) :=
  Segment.complete part53_219_0
lemma covered53_220 : ¬ reached 5 3 (reg53.item 220) :=
  Segment.complete part53_220_0
lemma covered53_221 : ¬ reached 5 3 (reg53.item 221) :=
  Segment.complete part53_221_0
lemma covered53_222 : ¬ reached 5 3 (reg53.item 222) :=
  Segment.complete part53_222_0
lemma covered53_223 : ¬ reached 5 3 (reg53.item 223) :=
  Segment.complete part53_223_0
lemma covered53_224 : ¬ reached 5 3 (reg53.item 224) :=
  Segment.complete part53_224_0
lemma covered53_225 : ¬ reached 5 3 (reg53.item 225) :=
  Segment.complete part53_225_0
lemma covered53_226 : ¬ reached 5 3 (reg53.item 226) :=
  Segment.complete part53_226_0
lemma covered53_227 : ¬ reached 5 3 (reg53.item 227) :=
  Segment.complete part53_227_0
lemma covered53_228 : ¬ reached 5 3 (reg53.item 228) :=
  Segment.complete part53_228_0
lemma covered53_229 : ¬ reached 5 3 (reg53.item 229) :=
  Segment.complete part53_229_0
lemma covered53_230 : ¬ reached 5 3 (reg53.item 230) :=
  Segment.complete part53_230_0
lemma covered53_231 : ¬ reached 5 3 (reg53.item 231) :=
  Segment.complete part53_231_0
lemma covered53_232 : ¬ reached 5 3 (reg53.item 232) :=
  Segment.complete part53_232_0
lemma covered53_233 : ¬ reached 5 3 (reg53.item 233) :=
  Segment.complete part53_233_0
lemma covered53_234 : ¬ reached 5 3 (reg53.item 234) :=
  Segment.complete part53_234_0
lemma covered53_235 : ¬ reached 5 3 (reg53.item 235) :=
  Segment.complete part53_235_0
lemma covered53_236 : ¬ reached 5 3 (reg53.item 236) :=
  Segment.complete part53_236_0
lemma covered53_237 : ¬ reached 5 3 (reg53.item 237) :=
  Segment.complete part53_237_0
lemma covered53_238 : ¬ reached 5 3 (reg53.item 238) :=
  Segment.complete part53_238_0
lemma covered53_239 : ¬ reached 5 3 (reg53.item 239) :=
  Segment.complete part53_239_0
lemma covered53_240 : ¬ reached 5 3 (reg53.item 240) :=
  Segment.complete part53_240_0
lemma covered53_241 : ¬ reached 5 3 (reg53.item 241) :=
  Segment.complete part53_241_0
lemma covered53_242 : ¬ reached 5 3 (reg53.item 242) :=
  Segment.complete part53_242_0
lemma covered53_243 : ¬ reached 5 3 (reg53.item 243) :=
  Segment.complete part53_243_0
lemma covered53_244 : ¬ reached 5 3 (reg53.item 244) :=
  Segment.complete part53_244_0
lemma covered53_245 : ¬ reached 5 3 (reg53.item 245) :=
  Segment.complete part53_245_0
lemma covered53_246 : ¬ reached 5 3 (reg53.item 246) :=
  Segment.complete part53_246_0
lemma covered53_247 : ¬ reached 5 3 (reg53.item 247) :=
  Segment.complete part53_247_0
lemma covered53_248 : ¬ reached 5 3 (reg53.item 248) :=
  Segment.complete part53_248_0
lemma covered53_249 : ¬ reached 5 3 (reg53.item 249) :=
  Segment.complete part53_249_0
lemma covered53_250 : ¬ reached 5 3 (reg53.item 250) :=
  Segment.complete part53_250_0
lemma covered53_251 : ¬ reached 5 3 (reg53.item 251) :=
  Segment.complete part53_251_0
lemma covered53_252 : ¬ reached 5 3 (reg53.item 252) :=
  Segment.complete part53_252_0
lemma covered53_253 : ¬ reached 5 3 (reg53.item 253) :=
  Segment.complete part53_253_0
lemma covered53_254 : ¬ reached 5 3 (reg53.item 254) :=
  Segment.complete part53_254_0
lemma covered53_255 : ¬ reached 5 3 (reg53.item 255) :=
  Segment.complete part53_255_0
lemma covered53_256 : ¬ reached 5 3 (reg53.item 256) :=
  Segment.complete part53_256_0
lemma covered53_257 : ¬ reached 5 3 (reg53.item 257) :=
  Segment.complete part53_257_0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem closed53 : ∀ code ∈ shapes5, ¬ pending (decode 5 code) 3 :=
  recovering53 (Covered.finish (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_0) (Covered.one covered53_1)) (Covered.pair
  (Covered.one covered53_2) (Covered.one covered53_3))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_4) (Covered.one covered53_5)) (Covered.pair
  (Covered.one covered53_6) (Covered.one covered53_7)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_8) (Covered.one covered53_9)) (Covered.pair
  (Covered.one covered53_10) (Covered.one covered53_11))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_12) (Covered.one covered53_13)) (Covered.pair
  (Covered.one covered53_14) (Covered.one covered53_15))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_16) (Covered.one covered53_17)) (Covered.pair
  (Covered.one covered53_18) (Covered.one covered53_19))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_20) (Covered.one covered53_21)) (Covered.pair
  (Covered.one covered53_22) (Covered.one covered53_23)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_24) (Covered.one covered53_25)) (Covered.pair
  (Covered.one covered53_26) (Covered.one covered53_27))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_28) (Covered.one covered53_29)) (Covered.pair
  (Covered.one covered53_30) (Covered.one covered53_31)))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_32) (Covered.one covered53_33)) (Covered.pair
  (Covered.one covered53_34) (Covered.one covered53_35))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_36) (Covered.one covered53_37)) (Covered.pair
  (Covered.one covered53_38) (Covered.one covered53_39)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_40) (Covered.one covered53_41)) (Covered.pair
  (Covered.one covered53_42) (Covered.one covered53_43))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_44) (Covered.one covered53_45)) (Covered.pair
  (Covered.one covered53_46) (Covered.one covered53_47))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_48) (Covered.one covered53_49)) (Covered.pair
  (Covered.one covered53_50) (Covered.one covered53_51))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_52) (Covered.one covered53_53)) (Covered.pair
  (Covered.one covered53_54) (Covered.one covered53_55)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_56) (Covered.one covered53_57)) (Covered.pair
  (Covered.one covered53_58) (Covered.one covered53_59))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_60) (Covered.one covered53_61)) (Covered.pair
  (Covered.one covered53_62) (Covered.one covered53_63))))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_64) (Covered.one covered53_65)) (Covered.pair
  (Covered.one covered53_66) (Covered.one covered53_67))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_68) (Covered.one covered53_69)) (Covered.pair
  (Covered.one covered53_70) (Covered.one covered53_71)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_72) (Covered.one covered53_73)) (Covered.pair
  (Covered.one covered53_74) (Covered.one covered53_75))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_76) (Covered.one covered53_77)) (Covered.pair
  (Covered.one covered53_78) (Covered.one covered53_79))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_80) (Covered.one covered53_81)) (Covered.pair
  (Covered.one covered53_82) (Covered.one covered53_83))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_84) (Covered.one covered53_85)) (Covered.pair
  (Covered.one covered53_86) (Covered.one covered53_87)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_88) (Covered.one covered53_89)) (Covered.pair
  (Covered.one covered53_90) (Covered.one covered53_91))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_92) (Covered.one covered53_93)) (Covered.pair
  (Covered.one covered53_94) (Covered.one covered53_95)))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_96) (Covered.one covered53_97)) (Covered.pair
  (Covered.one covered53_98) (Covered.one covered53_99))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_100) (Covered.one covered53_101)) (Covered.pair
  (Covered.one covered53_102) (Covered.one covered53_103)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_104) (Covered.one covered53_105)) (Covered.pair
  (Covered.one covered53_106) (Covered.one covered53_107))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_108) (Covered.one covered53_109)) (Covered.pair
  (Covered.one covered53_110) (Covered.one covered53_111))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_112) (Covered.one covered53_113)) (Covered.pair
  (Covered.one covered53_114) (Covered.one covered53_115))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_116) (Covered.one covered53_117)) (Covered.pair
  (Covered.one covered53_118) (Covered.one covered53_119)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_120) (Covered.one covered53_121)) (Covered.pair
  (Covered.one covered53_122) (Covered.one covered53_123))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_124) (Covered.one covered53_125)) (Covered.pair
  (Covered.one covered53_126) (Covered.pair
  (Covered.one covered53_127) (Covered.one covered53_128))))))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_129) (Covered.one covered53_130)) (Covered.pair
  (Covered.one covered53_131) (Covered.one covered53_132))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_133) (Covered.one covered53_134)) (Covered.pair
  (Covered.one covered53_135) (Covered.one covered53_136)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_137) (Covered.one covered53_138)) (Covered.pair
  (Covered.one covered53_139) (Covered.one covered53_140))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_141) (Covered.one covered53_142)) (Covered.pair
  (Covered.one covered53_143) (Covered.one covered53_144))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_145) (Covered.one covered53_146)) (Covered.pair
  (Covered.one covered53_147) (Covered.one covered53_148))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_149) (Covered.one covered53_150)) (Covered.pair
  (Covered.one covered53_151) (Covered.one covered53_152)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_153) (Covered.one covered53_154)) (Covered.pair
  (Covered.one covered53_155) (Covered.one covered53_156))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_157) (Covered.one covered53_158)) (Covered.pair
  (Covered.one covered53_159) (Covered.one covered53_160)))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_161) (Covered.one covered53_162)) (Covered.pair
  (Covered.one covered53_163) (Covered.one covered53_164))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_165) (Covered.one covered53_166)) (Covered.pair
  (Covered.one covered53_167) (Covered.one covered53_168)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_169) (Covered.one covered53_170)) (Covered.pair
  (Covered.one covered53_171) (Covered.one covered53_172))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_173) (Covered.one covered53_174)) (Covered.pair
  (Covered.one covered53_175) (Covered.one covered53_176))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_177) (Covered.one covered53_178)) (Covered.pair
  (Covered.one covered53_179) (Covered.one covered53_180))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_181) (Covered.one covered53_182)) (Covered.pair
  (Covered.one covered53_183) (Covered.one covered53_184)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_185) (Covered.one covered53_186)) (Covered.pair
  (Covered.one covered53_187) (Covered.one covered53_188))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_189) (Covered.one covered53_190)) (Covered.pair
  (Covered.one covered53_191) (Covered.one covered53_192))))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_193) (Covered.one covered53_194)) (Covered.pair
  (Covered.one covered53_195) (Covered.one covered53_196))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_197) (Covered.one covered53_198)) (Covered.pair
  (Covered.one covered53_199) (Covered.one covered53_200)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_201) (Covered.one covered53_202)) (Covered.pair
  (Covered.one covered53_203) (Covered.one covered53_204))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_205) (Covered.one covered53_206)) (Covered.pair
  (Covered.one covered53_207) (Covered.one covered53_208))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_209) (Covered.one covered53_210)) (Covered.pair
  (Covered.one covered53_211) (Covered.one covered53_212))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_213) (Covered.one covered53_214)) (Covered.pair
  (Covered.one covered53_215) (Covered.one covered53_216)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_217) (Covered.one covered53_218)) (Covered.pair
  (Covered.one covered53_219) (Covered.one covered53_220))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_221) (Covered.one covered53_222)) (Covered.pair
  (Covered.one covered53_223) (Covered.one covered53_224)))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_225) (Covered.one covered53_226)) (Covered.pair
  (Covered.one covered53_227) (Covered.one covered53_228))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_229) (Covered.one covered53_230)) (Covered.pair
  (Covered.one covered53_231) (Covered.one covered53_232)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_233) (Covered.one covered53_234)) (Covered.pair
  (Covered.one covered53_235) (Covered.one covered53_236))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_237) (Covered.one covered53_238)) (Covered.pair
  (Covered.one covered53_239) (Covered.one covered53_240))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_241) (Covered.one covered53_242)) (Covered.pair
  (Covered.one covered53_243) (Covered.one covered53_244))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_245) (Covered.one covered53_246)) (Covered.pair
  (Covered.one covered53_247) (Covered.one covered53_248)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered53_249) (Covered.one covered53_250)) (Covered.pair
  (Covered.one covered53_251) (Covered.one covered53_252))) (Covered.pair
  (Covered.pair
  (Covered.one covered53_253) (Covered.one covered53_254)) (Covered.pair
  (Covered.one covered53_255) (Covered.pair
  (Covered.one covered53_256) (Covered.one covered53_257)))))))))))


lemma covered62_0 : ¬ reached 6 2 (reg62.item 0) :=
  Segment.complete part62_0_0
lemma covered62_1 : ¬ reached 6 2 (reg62.item 1) :=
  Segment.complete part62_1_0
lemma covered62_2 : ¬ reached 6 2 (reg62.item 2) :=
  Segment.complete part62_2_0
lemma covered62_3 : ¬ reached 6 2 (reg62.item 3) :=
  Segment.complete part62_3_0
lemma covered62_4 : ¬ reached 6 2 (reg62.item 4) :=
  Segment.complete part62_4_0
lemma covered62_5 : ¬ reached 6 2 (reg62.item 5) :=
  Segment.complete part62_5_0
lemma covered62_6 : ¬ reached 6 2 (reg62.item 6) :=
  Segment.complete part62_6_0
lemma covered62_7 : ¬ reached 6 2 (reg62.item 7) :=
  Segment.complete part62_7_0
lemma covered62_8 : ¬ reached 6 2 (reg62.item 8) :=
  Segment.complete part62_8_0
lemma covered62_9 : ¬ reached 6 2 (reg62.item 9) :=
  Segment.complete part62_9_0
lemma covered62_10 : ¬ reached 6 2 (reg62.item 10) :=
  Segment.complete part62_10_0
lemma covered62_11 : ¬ reached 6 2 (reg62.item 11) :=
  Segment.complete part62_11_0
lemma covered62_12 : ¬ reached 6 2 (reg62.item 12) :=
  Segment.complete part62_12_0
lemma covered62_13 : ¬ reached 6 2 (reg62.item 13) :=
  Segment.complete part62_13_0
lemma covered62_14 : ¬ reached 6 2 (reg62.item 14) :=
  Segment.complete part62_14_0
lemma covered62_15 : ¬ reached 6 2 (reg62.item 15) :=
  Segment.complete part62_15_0
lemma covered62_16 : ¬ reached 6 2 (reg62.item 16) :=
  Segment.complete part62_16_0
lemma covered62_17 : ¬ reached 6 2 (reg62.item 17) :=
  Segment.complete part62_17_0
lemma covered62_18 : ¬ reached 6 2 (reg62.item 18) :=
  Segment.complete part62_18_0
lemma covered62_19 : ¬ reached 6 2 (reg62.item 19) :=
  Segment.complete part62_19_0
lemma covered62_20 : ¬ reached 6 2 (reg62.item 20) :=
  Segment.complete part62_20_0
lemma covered62_21 : ¬ reached 6 2 (reg62.item 21) :=
  Segment.complete part62_21_0
lemma covered62_22 : ¬ reached 6 2 (reg62.item 22) :=
  Segment.complete part62_22_0
lemma covered62_23 : ¬ reached 6 2 (reg62.item 23) :=
  Segment.complete part62_23_0
lemma covered62_24 : ¬ reached 6 2 (reg62.item 24) :=
  Segment.complete part62_24_0
lemma covered62_25 : ¬ reached 6 2 (reg62.item 25) :=
  Segment.complete part62_25_0
lemma covered62_26 : ¬ reached 6 2 (reg62.item 26) :=
  Segment.complete part62_26_0
lemma covered62_27 : ¬ reached 6 2 (reg62.item 27) :=
  Segment.complete part62_27_0
lemma covered62_28 : ¬ reached 6 2 (reg62.item 28) :=
  Segment.complete part62_28_0
lemma covered62_29 : ¬ reached 6 2 (reg62.item 29) :=
  Segment.complete part62_29_0
lemma covered62_30 : ¬ reached 6 2 (reg62.item 30) :=
  Segment.complete part62_30_0
lemma covered62_31 : ¬ reached 6 2 (reg62.item 31) :=
  Segment.complete part62_31_0
lemma covered62_32 : ¬ reached 6 2 (reg62.item 32) :=
  Segment.complete part62_32_0
lemma covered62_33 : ¬ reached 6 2 (reg62.item 33) :=
  Segment.complete part62_33_0
lemma covered62_34 : ¬ reached 6 2 (reg62.item 34) :=
  Segment.complete part62_34_0
lemma covered62_35 : ¬ reached 6 2 (reg62.item 35) :=
  Segment.complete part62_35_0
lemma covered62_36 : ¬ reached 6 2 (reg62.item 36) :=
  Segment.complete part62_36_0
lemma covered62_37 : ¬ reached 6 2 (reg62.item 37) :=
  Segment.complete part62_37_0
lemma covered62_38 : ¬ reached 6 2 (reg62.item 38) :=
  Segment.complete part62_38_0
lemma covered62_39 : ¬ reached 6 2 (reg62.item 39) :=
  Segment.complete part62_39_0
lemma covered62_40 : ¬ reached 6 2 (reg62.item 40) :=
  Segment.complete part62_40_0
lemma covered62_41 : ¬ reached 6 2 (reg62.item 41) :=
  Segment.complete part62_41_0
lemma covered62_42 : ¬ reached 6 2 (reg62.item 42) :=
  Segment.complete part62_42_0
lemma covered62_43 : ¬ reached 6 2 (reg62.item 43) :=
  Segment.complete part62_43_0
lemma covered62_44 : ¬ reached 6 2 (reg62.item 44) :=
  Segment.complete part62_44_0
lemma covered62_45 : ¬ reached 6 2 (reg62.item 45) :=
  Segment.complete part62_45_0
lemma covered62_46 : ¬ reached 6 2 (reg62.item 46) :=
  Segment.complete part62_46_0
lemma covered62_47 : ¬ reached 6 2 (reg62.item 47) :=
  Segment.complete part62_47_0
lemma covered62_48 : ¬ reached 6 2 (reg62.item 48) :=
  Segment.complete part62_48_0
lemma covered62_49 : ¬ reached 6 2 (reg62.item 49) :=
  Segment.complete part62_49_0
lemma covered62_50 : ¬ reached 6 2 (reg62.item 50) :=
  Segment.complete part62_50_0
lemma covered62_51 : ¬ reached 6 2 (reg62.item 51) :=
  Segment.complete part62_51_0
lemma covered62_52 : ¬ reached 6 2 (reg62.item 52) :=
  Segment.complete part62_52_0
lemma covered62_53 : ¬ reached 6 2 (reg62.item 53) :=
  Segment.complete part62_53_0
lemma covered62_54 : ¬ reached 6 2 (reg62.item 54) :=
  Segment.complete part62_54_0
lemma covered62_55 : ¬ reached 6 2 (reg62.item 55) :=
  Segment.complete part62_55_0
lemma covered62_56 : ¬ reached 6 2 (reg62.item 56) :=
  Segment.complete part62_56_0
lemma covered62_57 : ¬ reached 6 2 (reg62.item 57) :=
  Segment.complete part62_57_0
lemma covered62_58 : ¬ reached 6 2 (reg62.item 58) :=
  Segment.complete part62_58_0
lemma covered62_59 : ¬ reached 6 2 (reg62.item 59) :=
  Segment.complete part62_59_0
lemma covered62_60 : ¬ reached 6 2 (reg62.item 60) :=
  Segment.complete part62_60_0
lemma covered62_61 : ¬ reached 6 2 (reg62.item 61) :=
  Segment.complete part62_61_0
lemma covered62_62 : ¬ reached 6 2 (reg62.item 62) :=
  Segment.complete part62_62_0
lemma covered62_63 : ¬ reached 6 2 (reg62.item 63) :=
  Segment.complete part62_63_0
lemma covered62_64 : ¬ reached 6 2 (reg62.item 64) :=
  Segment.complete part62_64_0
lemma covered62_65 : ¬ reached 6 2 (reg62.item 65) :=
  Segment.complete part62_65_0
lemma covered62_66 : ¬ reached 6 2 (reg62.item 66) :=
  Segment.complete part62_66_0
lemma covered62_67 : ¬ reached 6 2 (reg62.item 67) :=
  Segment.complete part62_67_0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem closed62 : ∀ code ∈ shapes6Strong, ¬ pending (decode 6 code) 2 :=
  recovering62 (Covered.finish (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_0) (Covered.one covered62_1)) (Covered.pair
  (Covered.one covered62_2) (Covered.one covered62_3))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_4) (Covered.one covered62_5)) (Covered.pair
  (Covered.one covered62_6) (Covered.one covered62_7)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_8) (Covered.one covered62_9)) (Covered.pair
  (Covered.one covered62_10) (Covered.one covered62_11))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_12) (Covered.one covered62_13)) (Covered.pair
  (Covered.one covered62_14) (Covered.pair
  (Covered.one covered62_15) (Covered.one covered62_16)))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_17) (Covered.one covered62_18)) (Covered.pair
  (Covered.one covered62_19) (Covered.one covered62_20))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_21) (Covered.one covered62_22)) (Covered.pair
  (Covered.one covered62_23) (Covered.one covered62_24)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_25) (Covered.one covered62_26)) (Covered.pair
  (Covered.one covered62_27) (Covered.one covered62_28))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_29) (Covered.one covered62_30)) (Covered.pair
  (Covered.one covered62_31) (Covered.pair
  (Covered.one covered62_32) (Covered.one covered62_33))))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_34) (Covered.one covered62_35)) (Covered.pair
  (Covered.one covered62_36) (Covered.one covered62_37))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_38) (Covered.one covered62_39)) (Covered.pair
  (Covered.one covered62_40) (Covered.one covered62_41)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_42) (Covered.one covered62_43)) (Covered.pair
  (Covered.one covered62_44) (Covered.one covered62_45))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_46) (Covered.one covered62_47)) (Covered.pair
  (Covered.one covered62_48) (Covered.pair
  (Covered.one covered62_49) (Covered.one covered62_50)))))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_51) (Covered.one covered62_52)) (Covered.pair
  (Covered.one covered62_53) (Covered.one covered62_54))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_55) (Covered.one covered62_56)) (Covered.pair
  (Covered.one covered62_57) (Covered.one covered62_58)))) (Covered.pair
  (Covered.pair
  (Covered.pair
  (Covered.one covered62_59) (Covered.one covered62_60)) (Covered.pair
  (Covered.one covered62_61) (Covered.one covered62_62))) (Covered.pair
  (Covered.pair
  (Covered.one covered62_63) (Covered.one covered62_64)) (Covered.pair
  (Covered.one covered62_65) (Covered.pair
  (Covered.one covered62_66) (Covered.one covered62_67)))))))))


end ElevenGeom.Recovery.Seven
