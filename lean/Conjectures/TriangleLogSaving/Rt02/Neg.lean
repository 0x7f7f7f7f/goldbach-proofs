import Conjectures.TriangleLogSaving.Rt02.NegUse
import Conjectures.TriangleLogSaving.Rt02.Single
import Conjectures.TriangleLogSaving.Rt02.NegB1_65617
import Conjectures.TriangleLogSaving.Rt02.NegB111_2061
import Conjectures.TriangleLogSaving.Rt02.NegB114_29
import Conjectures.TriangleLogSaving.Rt02.NegB119_2061
import Conjectures.TriangleLogSaving.Rt02.NegB121_4121
import Conjectures.TriangleLogSaving.Rt02.NegB123_34836
import Conjectures.TriangleLogSaving.Rt02.NegB127_29
import Conjectures.TriangleLogSaving.Rt02.NegB129_2061
import Conjectures.TriangleLogSaving.Rt02.NegB133_8213
import Conjectures.TriangleLogSaving.Rt02.NegB134_2061
import Conjectures.TriangleLogSaving.Rt02.NegB143_332
import Conjectures.TriangleLogSaving.Rt02.NegB145_10245
import Conjectures.TriangleLogSaving.Rt02.NegB146_2061
import Conjectures.TriangleLogSaving.Rt02.NegB155_33029
import Conjectures.TriangleLogSaving.Rt02.NegB160_8217
import Conjectures.TriangleLogSaving.Rt02.NegB169_2324
import Conjectures.TriangleLogSaving.Rt02.NegB172_32789
import Conjectures.TriangleLogSaving.Rt02.NegB173_67620
import Conjectures.TriangleLogSaving.Rt02.NegB173_67680

namespace RTTwoNeg
open RQTenData RQTenRefine

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad1_65617 : ¬ RTTwoPos.Relax 1 (pick 65617) :=
  reject closed1_65617 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad110_29 : ¬ RTTwoPos.Relax 110 (pick 29) :=
  reject closed114_29 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad111_2061 : ¬ RTTwoPos.Relax 111 (pick 2061) :=
  reject closed111_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad114_29 : ¬ RTTwoPos.Relax 114 (pick 29) :=
  reject closed114_29 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad118_2061 : ¬ RTTwoPos.Relax 118 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad119_2061 : ¬ RTTwoPos.Relax 119 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad121_4121 : ¬ RTTwoPos.Relax 121 (pick 4121) :=
  reject closed121_4121 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad122_2061 : ¬ RTTwoPos.Relax 122 (pick 2061) :=
  reject closed111_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad123_34836 : ¬ RTTwoPos.Relax 123 (pick 34836) :=
  reject closed123_34836 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad127_29 : ¬ RTTwoPos.Relax 127 (pick 29) :=
  reject closed127_29 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad129_2061 : ¬ RTTwoPos.Relax 129 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad130_2061 : ¬ RTTwoPos.Relax 130 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad133_8213 : ¬ RTTwoPos.Relax 133 (pick 8213) :=
  reject closed133_8213 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad134_2061 : ¬ RTTwoPos.Relax 134 (pick 2061) :=
  reject closed134_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad136_2061 : ¬ RTTwoPos.Relax 136 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad141_29 : ¬ RTTwoPos.Relax 141 (pick 29) :=
  reject closed114_29 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad143_332 : ¬ RTTwoPos.Relax 143 (pick 332) :=
  reject closed143_332 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad145_10245 : ¬ RTTwoPos.Relax 145 (pick 10245) :=
  reject closed145_10245 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad146_2061 : ¬ RTTwoPos.Relax 146 (pick 2061) :=
  reject closed146_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad147_2061 : ¬ RTTwoPos.Relax 147 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad150_2061 : ¬ RTTwoPos.Relax 150 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad152_4121 : ¬ RTTwoPos.Relax 152 (pick 4121) :=
  reject closed121_4121 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad153_29 : ¬ RTTwoPos.Relax 153 (pick 29) :=
  reject closed114_29 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad155_33029 : ¬ RTTwoPos.Relax 155 (pick 33029) :=
  reject closed155_33029 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad156_2061 : ¬ RTTwoPos.Relax 156 (pick 2061) :=
  reject closed119_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad160_8217 : ¬ RTTwoPos.Relax 160 (pick 8217) :=
  reject closed160_8217 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad163_2061 : ¬ RTTwoPos.Relax 163 (pick 2061) :=
  reject closed134_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad165_2061 : ¬ RTTwoPos.Relax 165 (pick 2061) :=
  reject closed129_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad166_2061 : ¬ RTTwoPos.Relax 166 (pick 2061) :=
  reject closed111_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad167_2061 : ¬ RTTwoPos.Relax 167 (pick 2061) :=
  reject closed146_2061 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad169_2324 : ¬ RTTwoPos.Relax 169 (pick 2324) :=
  reject closed169_2324 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad172_32789 : ¬ RTTwoPos.Relax 172 (pick 32789) :=
  reject closed172_32789 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad173_67620 : ¬ RTTwoPos.Relax 173 (pick 67620) :=
  reject closed173_67620 (by unfold justified; decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma bad173_67680 : ¬ RTTwoPos.Relax 173 (pick 67680) :=
  reject closed173_67680 (by unfold justified; decide +kernel)

def failures : List (ℕ × ℕ) :=
  [(1,65617), (110,29), (111,2061), (114,29), (118,2061), (119,2061), (121,4121), (122,2061), (123,34836), (127,29), (129,2061), (130,2061), (133,8213), (134,2061), (136,2061), (141,29), (143,332), (145,10245), (146,2061), (147,2061), (150,2061), (152,4121), (153,29), (155,33029), (156,2061), (160,8217), (163,2061), (165,2061), (166,2061), (167,2061), (169,2324), (172,32789), (173,67620), (173,67680), (132,9221)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
theorem denied : Denied failures :=
  (add 1 65617 bad1_65617
  (add 110 29 bad110_29
  (add 111 2061 bad111_2061
  (add 114 29 bad114_29
  (add 118 2061 bad118_2061
  (add 119 2061 bad119_2061
  (add 121 4121 bad121_4121
  (add 122 2061 bad122_2061
  (add 123 34836 bad123_34836
  (add 127 29 bad127_29
  (add 129 2061 bad129_2061
  (add 130 2061 bad130_2061
  (add 133 8213 bad133_8213
  (add 134 2061 bad134_2061
  (add 136 2061 bad136_2061
  (add 141 29 bad141_29
  (add 143 332 bad143_332
  (add 145 10245 bad145_10245
  (add 146 2061 bad146_2061
  (add 147 2061 bad147_2061
  (add 150 2061 bad150_2061
  (add 152 4121 bad152_4121
  (add 153 29 bad153_29
  (add 155 33029 bad155_33029
  (add 156 2061 bad156_2061
  (add 160 8217 bad160_8217
  (add 163 2061 bad163_2061
  (add 165 2061 bad165_2061
  (add 166 2061 bad166_2061
  (add 167 2061 bad167_2061
  (add 169 2324 bad169_2324
  (add 172 32789 bad172_32789
  (add 173 67620 bad173_67620
  (add 173 67680 bad173_67680
  (add 132 9221 RTTwoSingle.obstruction done)))))))))))))))))))))))))))))))))))

end RTTwoNeg
