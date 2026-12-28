import Conjectures.Erdos.P1020.Junction
import Conjectures.Erdos.P1020.Witness005
import Conjectures.Erdos.P1020.Witness002
import Conjectures.Erdos.P1020.Witness001
import Conjectures.Erdos.P1020.Witness008
import Conjectures.Erdos.P1020.Witness000
import Conjectures.Erdos.P1020.Witness013
import Conjectures.Erdos.P1020.Witness027
import Conjectures.Erdos.P1020.Witness017
import Conjectures.Erdos.P1020.Witness011
import Conjectures.Erdos.P1020.Witness004
import Conjectures.Erdos.P1020.Witness032
import Conjectures.Erdos.P1020.Witness048
import Conjectures.Erdos.P1020.Witness012
import Conjectures.Erdos.P1020.Witness020
import Conjectures.Erdos.P1020.Witness037
import Conjectures.Erdos.P1020.Witness016
import Conjectures.Erdos.P1020.Witness052
import Conjectures.Erdos.P1020.Witness024
import Conjectures.Erdos.P1020.Witness029
import Conjectures.Erdos.P1020.Witness036
import Conjectures.Erdos.P1020.Witness058
import Conjectures.Erdos.P1020.Witness031
import Conjectures.Erdos.P1020.Witness043
import Conjectures.Erdos.P1020.Witness114
import Conjectures.Erdos.P1020.Witness087
import Conjectures.Erdos.P1020.Witness103
import Conjectures.Erdos.P1020.Witness091
import Conjectures.Erdos.P1020.Witness127
import Conjectures.Erdos.P1020.Witness144
import Conjectures.Erdos.P1020.Witness156
import Conjectures.Erdos.P1020.Witness168
import Conjectures.Erdos.P1020.Witness169
import Conjectures.Erdos.P1020.Witness006
import Conjectures.Erdos.P1020.Witness009
import Conjectures.Erdos.P1020.Witness003
import Conjectures.Erdos.P1020.Witness015
import Conjectures.Erdos.P1020.Witness007
import Conjectures.Erdos.P1020.Witness022
import Conjectures.Erdos.P1020.Witness019
import Conjectures.Erdos.P1020.Witness040
import Conjectures.Erdos.P1020.Witness041
import Conjectures.Erdos.P1020.Witness034
import Conjectures.Erdos.P1020.Witness026
import Conjectures.Erdos.P1020.Witness025
import Conjectures.Erdos.P1020.Witness023
import Conjectures.Erdos.P1020.Witness045
import Conjectures.Erdos.P1020.Witness021
import Conjectures.Erdos.P1020.Witness038
import Conjectures.Erdos.P1020.Witness059
import Conjectures.Erdos.P1020.Witness105
import Conjectures.Erdos.P1020.Witness116
import Conjectures.Erdos.P1020.Witness172
import Conjectures.Erdos.P1020.Witness198
import Conjectures.Erdos.P1020.Witness207
import Conjectures.Erdos.P1020.Witness014
import Conjectures.Erdos.P1020.Witness010
import Conjectures.Erdos.P1020.Witness018
import Conjectures.Erdos.P1020.Witness039
import Conjectures.Erdos.P1020.Witness050
import Conjectures.Erdos.P1020.Witness042
import Conjectures.Erdos.P1020.Witness053
import Conjectures.Erdos.P1020.Witness057
import Conjectures.Erdos.P1020.Witness081
import Conjectures.Erdos.P1020.Witness080
import Conjectures.Erdos.P1020.Witness117
import Conjectures.Erdos.P1020.Witness125
import Conjectures.Erdos.P1020.Witness132
import Conjectures.Erdos.P1020.Witness191
import Conjectures.Erdos.P1020.Witness205
import Conjectures.Erdos.P1020.Witness085
import Conjectures.Erdos.P1020.Witness134
import Conjectures.Erdos.P1020.Witness084
import Conjectures.Erdos.P1020.Witness107

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Checker.ClosedA
section
noncomputable section
namespace Checker
theorem closed_a_2_2_3_3 : Closed (T .low 2 2 3 3 57 100 60 0) := ⟨cert_a_2_2_3_3, cert_a_2_2_3_3_check, rfl⟩
theorem closed_a_2_2_4_4 : Closed (T .low 2 2 4 4 50 100 70 0) := ⟨cert_a_2_2_4_4, cert_a_2_2_4_4_check, rfl⟩
theorem closed_a_2_2_5_6 : Closed (T .low 2 2 5 6 40 100 100 0) := ⟨cert_a_2_2_5_6, cert_a_2_2_5_6_check, rfl⟩
theorem closed_a_2_2_7_12 : Closed (T .low 2 2 7 12 28 100 100 0) := ⟨cert_a_2_2_7_12, cert_a_2_2_7_12_check, rfl⟩
theorem closed_a_2_2_13_24 : Closed (T .low 2 2 13 24 20 100 100 0) := ⟨cert_a_2_2_13_24, cert_a_2_2_13_24_check, rfl⟩
theorem closed_a_2_2_25_0 : Closed (T .low 2 2 25 0 0 0 100 0) := ⟨cert_a_2_2_25_0, cert_a_2_2_25_0_check, rfl⟩
theorem closed_a_3_3_3_3 : Closed (T .low 3 3 3 3 57 100 60 0) := ⟨cert_a_3_3_3_3, cert_a_3_3_3_3_check, rfl⟩
theorem closed_a_3_3_4_5 : Closed (T .low 3 3 4 5 44 100 70 0) := ⟨cert_a_3_3_4_5, cert_a_3_3_4_5_check, rfl⟩
theorem closed_a_3_3_6_10 : Closed (T .low 3 3 6 10 31 100 100 0) := ⟨cert_a_3_3_6_10, cert_a_3_3_6_10_check, rfl⟩
theorem closed_a_3_3_11_22 : Closed (T .low 3 3 11 22 21 100 100 0) := ⟨cert_a_3_3_11_22, cert_a_3_3_11_22_check, rfl⟩
theorem closed_a_3_3_23_0 : Closed (T .low 3 3 23 0 0 0 100 0) := ⟨cert_a_3_3_23_0, cert_a_3_3_23_0_check, rfl⟩
theorem closed_a_4_4_3_3 : Closed (T .low 4 4 3 3 57 100 60 0) := ⟨cert_a_4_4_3_3, cert_a_4_4_3_3_check, rfl⟩
theorem closed_a_4_4_4_5 : Closed (T .low 4 4 4 5 44 100 70 0) := ⟨cert_a_4_4_4_5, cert_a_4_4_4_5_check, rfl⟩
theorem closed_a_4_4_6_10 : Closed (T .low 4 4 6 10 31 100 100 0) := ⟨cert_a_4_4_6_10, cert_a_4_4_6_10_check, rfl⟩
theorem closed_a_4_4_11_22 : Closed (T .low 4 4 11 22 21 100 100 0) := ⟨cert_a_4_4_11_22, cert_a_4_4_11_22_check, rfl⟩
theorem closed_a_4_4_23_0 : Closed (T .low 4 4 23 0 0 0 100 0) := ⟨cert_a_4_4_23_0, cert_a_4_4_23_0_check, rfl⟩
theorem closed_a_5_5_3_3 : Closed (T .low 5 5 3 3 57 100 60 0) := ⟨cert_a_5_5_3_3, cert_a_5_5_3_3_check, rfl⟩
theorem closed_a_5_5_4_5 : Closed (T .low 5 5 4 5 44 100 70 0) := ⟨cert_a_5_5_4_5, cert_a_5_5_4_5_check, rfl⟩
theorem closed_a_5_5_6_10 : Closed (T .low 5 5 6 10 31 100 100 0) := ⟨cert_a_5_5_6_10, cert_a_5_5_6_10_check, rfl⟩
theorem closed_a_5_5_11_22 : Closed (T .low 5 5 11 22 21 100 100 0) := ⟨cert_a_5_5_11_22, cert_a_5_5_11_22_check, rfl⟩
theorem closed_a_5_5_23_0 : Closed (T .low 5 5 23 0 0 0 100 0) := ⟨cert_a_5_5_23_0, cert_a_5_5_23_0_check, rfl⟩
theorem closed_a_6_6_3_3 : Closed (T .low 6 6 3 3 57 100 60 0) := ⟨cert_a_6_6_3_3, cert_a_6_6_3_3_check, rfl⟩
theorem closed_a_6_6_4_5 : Closed (T .low 6 6 4 5 44 100 70 0) := ⟨cert_a_6_6_4_5, cert_a_6_6_4_5_check, rfl⟩
theorem closed_a_6_6_6_10 : Closed (T .low 6 6 6 10 31 100 70 0) := ⟨cert_a_6_6_6_10, cert_a_6_6_6_10_check, rfl⟩
theorem closed_a_6_6_11_22 : Closed (T .low 6 6 11 22 21 100 80 0) := ⟨cert_a_6_6_11_22, cert_a_6_6_11_22_check, rfl⟩
theorem closed_a_6_6_23_0 : Closed (T .low 6 6 23 0 0 0 80 0) := ⟨cert_a_6_6_23_0, cert_a_6_6_23_0_check, rfl⟩
theorem closed_a_7_9_7_10 : Closed (T .low 7 9 7 10 31 100 80 0) := ⟨cert_a_7_9_7_10, cert_a_7_9_7_10_check, rfl⟩
theorem closed_a_7_9_11_15 : Closed (T .low 7 9 11 15 25 100 80 0) := ⟨cert_a_7_9_11_15, cert_a_7_9_11_15_check, rfl⟩
theorem closed_a_7_9_16_28 : Closed (T .low 7 9 16 28 18 100 80 0) := ⟨cert_a_7_9_16_28, cert_a_7_9_16_28_check, rfl⟩
theorem closed_a_7_9_29_0 : Closed (T .low 7 9 29 0 0 0 80 0) := ⟨cert_a_7_9_29_0, cert_a_7_9_29_0_check, rfl⟩
theorem closed_a_7_10_3_3 : Closed (T .low 7 10 3 3 57 100 60 0) := ⟨cert_a_7_10_3_3, cert_a_7_10_3_3_check, rfl⟩
theorem closed_a_7_10_4_4 : Closed (T .low 7 10 4 4 50 100 70 0) := ⟨cert_a_7_10_4_4, cert_a_7_10_4_4_check, rfl⟩
theorem closed_a_7_10_5_5 : Closed (T .low 7 10 5 5 44 100 70 0) := ⟨cert_a_7_10_5_5, cert_a_7_10_5_5_check, rfl⟩
theorem closed_a_7_10_6_6 : Closed (T .low 7 10 6 6 40 100 70 0) := ⟨cert_a_7_10_6_6, cert_a_7_10_6_6_check, rfl⟩
theorem closed_a_10_14_7_10 : Closed (T .low 10 14 7 10 31 100 80 0) := ⟨cert_a_10_14_7_10, cert_a_10_14_7_10_check, rfl⟩
theorem closed_a_10_14_11_15 : Closed (T .low 10 14 11 15 25 100 80 0) := ⟨cert_a_10_14_11_15, cert_a_10_14_11_15_check, rfl⟩
theorem closed_a_10_14_16_28 : Closed (T .low 10 14 16 28 18 100 80 0) := ⟨cert_a_10_14_16_28, cert_a_10_14_16_28_check, rfl⟩
theorem closed_a_10_14_29_0 : Closed (T .low 10 14 29 0 0 0 80 0) := ⟨cert_a_10_14_29_0, cert_a_10_14_29_0_check, rfl⟩
theorem closed_a_11_18_3_3 : Closed (T .low 11 18 3 3 57 100 60 0) := ⟨cert_a_11_18_3_3, cert_a_11_18_3_3_check, rfl⟩
theorem closed_a_11_18_4_4 : Closed (T .low 11 18 4 4 50 100 70 0) := ⟨cert_a_11_18_4_4, cert_a_11_18_4_4_check, rfl⟩
theorem closed_a_11_18_5_5 : Closed (T .low 11 18 5 5 44 100 70 0) := ⟨cert_a_11_18_5_5, cert_a_11_18_5_5_check, rfl⟩
theorem closed_a_11_18_6_6 : Closed (T .low 11 18 6 6 40 100 70 0) := ⟨cert_a_11_18_6_6, cert_a_11_18_6_6_check, rfl⟩
theorem closed_a_15_24_7_10 : Closed (T .low 15 24 7 10 31 100 80 0) := ⟨cert_a_15_24_7_10, cert_a_15_24_7_10_check, rfl⟩
theorem closed_a_15_24_11_15 : Closed (T .low 15 24 11 15 25 100 80 0) := ⟨cert_a_15_24_11_15, cert_a_15_24_11_15_check, rfl⟩
theorem closed_a_15_24_16_28 : Closed (T .low 15 24 16 28 18 100 80 0) := ⟨cert_a_15_24_16_28, cert_a_15_24_16_28_check, rfl⟩
theorem closed_a_15_24_29_0 : Closed (T .low 15 24 29 0 0 0 80 0) := ⟨cert_a_15_24_29_0, cert_a_15_24_29_0_check, rfl⟩
theorem closed_a_19_40_3_3 : Closed (T .low 19 40 3 3 57 100 60 0) := ⟨cert_a_19_40_3_3, cert_a_19_40_3_3_check, rfl⟩
theorem closed_a_19_40_4_4 : Closed (T .low 19 40 4 4 50 100 70 0) := ⟨cert_a_19_40_4_4, cert_a_19_40_4_4_check, rfl⟩
theorem closed_a_19_40_5_5 : Closed (T .low 19 40 5 5 44 100 70 0) := ⟨cert_a_19_40_5_5, cert_a_19_40_5_5_check, rfl⟩
theorem closed_a_19_40_6_6 : Closed (T .low 19 40 6 6 40 100 70 0) := ⟨cert_a_19_40_6_6, cert_a_19_40_6_6_check, rfl⟩
theorem closed_a_25_45_7_10 : Closed (T .low 25 45 7 10 31 100 80 0) := ⟨cert_a_25_45_7_10, cert_a_25_45_7_10_check, rfl⟩
theorem closed_a_25_45_11_15 : Closed (T .low 25 45 11 15 25 100 80 0) := ⟨cert_a_25_45_11_15, cert_a_25_45_11_15_check, rfl⟩
theorem closed_a_25_45_16_28 : Closed (T .low 25 45 16 28 18 100 80 0) := ⟨cert_a_25_45_16_28, cert_a_25_45_16_28_check, rfl⟩
theorem closed_a_25_45_29_0 : Closed (T .low 25 45 29 0 0 0 80 0) := ⟨cert_a_25_45_29_0, cert_a_25_45_29_0_check, rfl⟩
theorem closed_a_41_0_3_3 : Closed (T .low 41 0 3 3 57 100 60 0) := ⟨cert_a_41_0_3_3, cert_a_41_0_3_3_check, rfl⟩
theorem closed_a_41_0_4_4 : Closed (T .low 41 0 4 4 50 100 70 0) := ⟨cert_a_41_0_4_4, cert_a_41_0_4_4_check, rfl⟩
theorem closed_a_41_0_5_5 : Closed (T .low 41 0 5 5 44 100 70 0) := ⟨cert_a_41_0_5_5, cert_a_41_0_5_5_check, rfl⟩
theorem closed_a_41_82_6_6 : Closed (T .low 41 82 6 6 40 100 70 0) := ⟨cert_a_41_82_6_6, cert_a_41_82_6_6_check, rfl⟩
theorem closed_a_46_95_7_10 : Closed (T .low 46 95 7 10 31 100 80 0) := ⟨cert_a_46_95_7_10, cert_a_46_95_7_10_check, rfl⟩
theorem closed_a_46_95_11_15 : Closed (T .low 46 95 11 15 25 100 80 0) := ⟨cert_a_46_95_11_15, cert_a_46_95_11_15_check, rfl⟩
theorem closed_a_46_95_16_28 : Closed (T .low 46 95 16 28 18 100 80 0) := ⟨cert_a_46_95_16_28, cert_a_46_95_16_28_check, rfl⟩
theorem closed_a_46_95_29_58 : Closed (T .low 46 95 29 58 0 0 80 0) := ⟨cert_a_46_95_29_58, cert_a_46_95_29_58_check, rfl⟩
theorem closed_a_46_95_59_0 : Closed (T .low 46 95 59 0 0 0 80 0) := ⟨cert_a_46_95_59_0, cert_a_46_95_59_0_check, rfl⟩
theorem closed_a_83_0_6_6 : Closed (T .low 83 0 6 6 40 100 70 0) := ⟨cert_a_83_0_6_6, cert_a_83_0_6_6_check, rfl⟩
theorem closed_a_96_0_7_10 : Closed (T .low 96 0 7 10 31 100 80 0) := ⟨cert_a_96_0_7_10, cert_a_96_0_7_10_check, rfl⟩
theorem closed_a_96_0_11_15 : Closed (T .low 96 0 11 15 25 100 80 0) := ⟨cert_a_96_0_11_15, cert_a_96_0_11_15_check, rfl⟩
theorem closed_a_96_0_16_28 : Closed (T .low 96 0 16 28 18 100 80 0) := ⟨cert_a_96_0_16_28, cert_a_96_0_16_28_check, rfl⟩
theorem closed_a_96_192_29_58 : Closed (T .low 96 192 29 58 0 0 80 0) := ⟨cert_a_96_192_29_58, cert_a_96_192_29_58_check, rfl⟩
theorem closed_a_96_192_59_0 : Closed (T .low 96 192 59 0 0 0 80 0) := ⟨cert_a_96_192_59_0, cert_a_96_192_59_0_check, rfl⟩
theorem closed_a_193_0_29_58 : Closed (T .low 193 0 29 58 0 0 80 0) := ⟨cert_a_193_0_29_58, cert_a_193_0_29_58_check, rfl⟩
theorem closed_a_193_0_59_118 : Closed (T .low 193 0 59 118 0 0 80 0) := ⟨cert_a_193_0_59_118, cert_a_193_0_59_118_check, rfl⟩
theorem closed_a_193_0_119_0 : Closed (T .low 193 0 119 0 0 0 80 0) := ⟨cert_a_193_0_119_0, cert_a_193_0_119_0_check, rfl⟩
def tiles_low : List Tile := [T .low 2 2 3 3 57 100 60 0,
    T .low 2 2 4 4 50 100 70 0,
    T .low 2 2 5 6 40 100 100 0,
    T .low 2 2 7 12 28 100 100 0,
    T .low 2 2 13 24 20 100 100 0,
    T .low 2 2 25 0 0 0 100 0,
    T .low 3 3 3 3 57 100 60 0,
    T .low 3 3 4 5 44 100 70 0,
    T .low 3 3 6 10 31 100 100 0,
    T .low 3 3 11 22 21 100 100 0,
    T .low 3 3 23 0 0 0 100 0,
    T .low 4 4 3 3 57 100 60 0,
    T .low 4 4 4 5 44 100 70 0,
    T .low 4 4 6 10 31 100 100 0,
    T .low 4 4 11 22 21 100 100 0,
    T .low 4 4 23 0 0 0 100 0,
    T .low 5 5 3 3 57 100 60 0,
    T .low 5 5 4 5 44 100 70 0,
    T .low 5 5 6 10 31 100 100 0,
    T .low 5 5 11 22 21 100 100 0,
    T .low 5 5 23 0 0 0 100 0,
    T .low 6 6 3 3 57 100 60 0,
    T .low 6 6 4 5 44 100 70 0,
    T .low 6 6 6 10 31 100 70 0,
    T .low 6 6 11 22 21 100 80 0,
    T .low 6 6 23 0 0 0 80 0,
    T .low 7 9 7 10 31 100 80 0,
    T .low 7 9 11 15 25 100 80 0,
    T .low 7 9 16 28 18 100 80 0,
    T .low 7 9 29 0 0 0 80 0,
    T .low 7 10 3 3 57 100 60 0,
    T .low 7 10 4 4 50 100 70 0,
    T .low 7 10 5 5 44 100 70 0,
    T .low 7 10 6 6 40 100 70 0,
    T .low 10 14 7 10 31 100 80 0,
    T .low 10 14 11 15 25 100 80 0,
    T .low 10 14 16 28 18 100 80 0,
    T .low 10 14 29 0 0 0 80 0,
    T .low 11 18 3 3 57 100 60 0,
    T .low 11 18 4 4 50 100 70 0,
    T .low 11 18 5 5 44 100 70 0,
    T .low 11 18 6 6 40 100 70 0,
    T .low 15 24 7 10 31 100 80 0,
    T .low 15 24 11 15 25 100 80 0,
    T .low 15 24 16 28 18 100 80 0,
    T .low 15 24 29 0 0 0 80 0,
    T .low 19 40 3 3 57 100 60 0,
    T .low 19 40 4 4 50 100 70 0,
    T .low 19 40 5 5 44 100 70 0,
    T .low 19 40 6 6 40 100 70 0,
    T .low 25 45 7 10 31 100 80 0,
    T .low 25 45 11 15 25 100 80 0,
    T .low 25 45 16 28 18 100 80 0,
    T .low 25 45 29 0 0 0 80 0,
    T .low 41 0 3 3 57 100 60 0,
    T .low 41 0 4 4 50 100 70 0,
    T .low 41 0 5 5 44 100 70 0,
    T .low 41 82 6 6 40 100 70 0,
    T .low 46 95 7 10 31 100 80 0,
    T .low 46 95 11 15 25 100 80 0,
    T .low 46 95 16 28 18 100 80 0,
    T .low 46 95 29 58 0 0 80 0,
    T .low 46 95 59 0 0 0 80 0,
    T .low 83 0 6 6 40 100 70 0,
    T .low 96 0 7 10 31 100 80 0,
    T .low 96 0 11 15 25 100 80 0,
    T .low 96 0 16 28 18 100 80 0,
    T .low 96 192 29 58 0 0 80 0,
    T .low 96 192 59 0 0 0 80 0,
    T .low 193 0 29 58 0 0 80 0,
    T .low 193 0 59 118 0 0 80 0,
    T .low 193 0 119 0 0 0 80 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem closed_low : ∀ t ∈ tiles_low, Closed t :=
  List.forall_mem_cons.2 ⟨closed_a_2_2_3_3,
  List.forall_mem_cons.2 ⟨closed_a_2_2_4_4,
  List.forall_mem_cons.2 ⟨closed_a_2_2_5_6,
  List.forall_mem_cons.2 ⟨closed_a_2_2_7_12,
  List.forall_mem_cons.2 ⟨closed_a_2_2_13_24,
  List.forall_mem_cons.2 ⟨closed_a_2_2_25_0,
  List.forall_mem_cons.2 ⟨closed_a_3_3_3_3,
  List.forall_mem_cons.2 ⟨closed_a_3_3_4_5,
  List.forall_mem_cons.2 ⟨closed_a_3_3_6_10,
  List.forall_mem_cons.2 ⟨closed_a_3_3_11_22,
  List.forall_mem_cons.2 ⟨closed_a_3_3_23_0,
  List.forall_mem_cons.2 ⟨closed_a_4_4_3_3,
  List.forall_mem_cons.2 ⟨closed_a_4_4_4_5,
  List.forall_mem_cons.2 ⟨closed_a_4_4_6_10,
  List.forall_mem_cons.2 ⟨closed_a_4_4_11_22,
  List.forall_mem_cons.2 ⟨closed_a_4_4_23_0,
  List.forall_mem_cons.2 ⟨closed_a_5_5_3_3,
  List.forall_mem_cons.2 ⟨closed_a_5_5_4_5,
  List.forall_mem_cons.2 ⟨closed_a_5_5_6_10,
  List.forall_mem_cons.2 ⟨closed_a_5_5_11_22,
  List.forall_mem_cons.2 ⟨closed_a_5_5_23_0,
  List.forall_mem_cons.2 ⟨closed_a_6_6_3_3,
  List.forall_mem_cons.2 ⟨closed_a_6_6_4_5,
  List.forall_mem_cons.2 ⟨closed_a_6_6_6_10,
  List.forall_mem_cons.2 ⟨closed_a_6_6_11_22,
  List.forall_mem_cons.2 ⟨closed_a_6_6_23_0,
  List.forall_mem_cons.2 ⟨closed_a_7_9_7_10,
  List.forall_mem_cons.2 ⟨closed_a_7_9_11_15,
  List.forall_mem_cons.2 ⟨closed_a_7_9_16_28,
  List.forall_mem_cons.2 ⟨closed_a_7_9_29_0,
  List.forall_mem_cons.2 ⟨closed_a_7_10_3_3,
  List.forall_mem_cons.2 ⟨closed_a_7_10_4_4,
  List.forall_mem_cons.2 ⟨closed_a_7_10_5_5,
  List.forall_mem_cons.2 ⟨closed_a_7_10_6_6,
  List.forall_mem_cons.2 ⟨closed_a_10_14_7_10,
  List.forall_mem_cons.2 ⟨closed_a_10_14_11_15,
  List.forall_mem_cons.2 ⟨closed_a_10_14_16_28,
  List.forall_mem_cons.2 ⟨closed_a_10_14_29_0,
  List.forall_mem_cons.2 ⟨closed_a_11_18_3_3,
  List.forall_mem_cons.2 ⟨closed_a_11_18_4_4,
  List.forall_mem_cons.2 ⟨closed_a_11_18_5_5,
  List.forall_mem_cons.2 ⟨closed_a_11_18_6_6,
  List.forall_mem_cons.2 ⟨closed_a_15_24_7_10,
  List.forall_mem_cons.2 ⟨closed_a_15_24_11_15,
  List.forall_mem_cons.2 ⟨closed_a_15_24_16_28,
  List.forall_mem_cons.2 ⟨closed_a_15_24_29_0,
  List.forall_mem_cons.2 ⟨closed_a_19_40_3_3,
  List.forall_mem_cons.2 ⟨closed_a_19_40_4_4,
  List.forall_mem_cons.2 ⟨closed_a_19_40_5_5,
  List.forall_mem_cons.2 ⟨closed_a_19_40_6_6,
  List.forall_mem_cons.2 ⟨closed_a_25_45_7_10,
  List.forall_mem_cons.2 ⟨closed_a_25_45_11_15,
  List.forall_mem_cons.2 ⟨closed_a_25_45_16_28,
  List.forall_mem_cons.2 ⟨closed_a_25_45_29_0,
  List.forall_mem_cons.2 ⟨closed_a_41_0_3_3,
  List.forall_mem_cons.2 ⟨closed_a_41_0_4_4,
  List.forall_mem_cons.2 ⟨closed_a_41_0_5_5,
  List.forall_mem_cons.2 ⟨closed_a_41_82_6_6,
  List.forall_mem_cons.2 ⟨closed_a_46_95_7_10,
  List.forall_mem_cons.2 ⟨closed_a_46_95_11_15,
  List.forall_mem_cons.2 ⟨closed_a_46_95_16_28,
  List.forall_mem_cons.2 ⟨closed_a_46_95_29_58,
  List.forall_mem_cons.2 ⟨closed_a_46_95_59_0,
  List.forall_mem_cons.2 ⟨closed_a_83_0_6_6,
  List.forall_mem_cons.2 ⟨closed_a_96_0_7_10,
  List.forall_mem_cons.2 ⟨closed_a_96_0_11_15,
  List.forall_mem_cons.2 ⟨closed_a_96_0_16_28,
  List.forall_mem_cons.2 ⟨closed_a_96_192_29_58,
  List.forall_mem_cons.2 ⟨closed_a_96_192_59_0,
  List.forall_mem_cons.2 ⟨closed_a_193_0_29_58,
  List.forall_mem_cons.2 ⟨closed_a_193_0_59_118,
  List.forall_mem_cons.2 ⟨closed_a_193_0_119_0,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Checker
end
end

-- Checker.Closed4
section
noncomputable section
namespace Checker
theorem closed_4_2_2_3_3 : Closed (T .high 2 2 3 3 57 100 60 0) := ⟨cert_4_2_2_3_3, cert_4_2_2_3_3_check, rfl⟩
theorem closed_4_2_2_4_4 : Closed (T .high 2 2 4 4 50 100 70 0) := ⟨cert_4_2_2_4_4, cert_4_2_2_4_4_check, rfl⟩
theorem closed_4_2_2_5_6 : Closed (T .high 2 2 5 6 40 100 100 0) := ⟨cert_4_2_2_5_6, cert_4_2_2_5_6_check, rfl⟩
theorem closed_4_2_2_7_12 : Closed (T .high 2 2 7 12 28 100 100 0) := ⟨cert_4_2_2_7_12, cert_4_2_2_7_12_check, rfl⟩
theorem closed_4_2_2_13_24 : Closed (T .high 2 2 13 24 20 100 100 0) := ⟨cert_4_2_2_13_24, cert_4_2_2_13_24_check, rfl⟩
theorem closed_4_2_2_25_50 : Closed (T .high 2 2 25 50 0 0 100 0) := ⟨cert_4_2_2_25_50, cert_4_2_2_25_50_check, rfl⟩
theorem closed_4_2_2_51_0 : Closed (T .high 2 2 51 0 0 0 100 0) := ⟨cert_4_2_2_51_0, cert_4_2_2_51_0_check, rfl⟩
theorem closed_4_3_3_3_3 : Closed (T .high 3 3 3 3 57 100 60 0) := ⟨cert_4_3_3_3_3, cert_4_3_3_3_3_check, rfl⟩
theorem closed_4_3_3_4_5 : Closed (T .high 3 3 4 5 44 100 70 0) := ⟨cert_4_3_3_4_5, cert_4_3_3_4_5_check, rfl⟩
theorem closed_4_3_3_6_10 : Closed (T .high 3 3 6 10 31 100 100 0) := ⟨cert_4_3_3_6_10, cert_4_3_3_6_10_check, rfl⟩
theorem closed_4_3_3_11_14 : Closed (T .high 3 3 11 14 26 100 100 0) := ⟨cert_4_3_3_11_14, cert_4_3_3_11_14_check, rfl⟩
theorem closed_4_3_3_15_22 : Closed (T .high 3 3 15 22 21 100 100 0) := ⟨cert_4_3_3_15_22, cert_4_3_3_15_22_check, rfl⟩
theorem closed_4_3_3_23_30 : Closed (T .high 3 3 23 30 0 0 100 0) := ⟨cert_4_3_3_23_30, cert_4_3_3_23_30_check, rfl⟩
theorem closed_4_3_3_31_46 : Closed (T .high 3 3 31 46 0 0 100 0) := ⟨cert_4_3_3_31_46, cert_4_3_3_31_46_check, rfl⟩
theorem closed_4_3_3_47_94 : Closed (T .high 3 3 47 94 0 0 100 0) := ⟨cert_4_3_3_47_94, cert_4_3_3_47_94_check, rfl⟩
theorem closed_4_3_3_95_0 : Closed (T .high 3 3 95 0 0 0 100 0) := ⟨cert_4_3_3_95_0, cert_4_3_3_95_0_check, rfl⟩
theorem closed_4_4_4_3_3 : Closed (T .high 4 4 3 3 57 100 60 0) := ⟨cert_4_4_4_3_3, cert_4_4_4_3_3_check, rfl⟩
theorem closed_4_4_4_4_5 : Closed (T .high 4 4 4 5 44 100 70 0) := ⟨cert_4_4_4_4_5, cert_4_4_4_4_5_check, rfl⟩
theorem closed_4_4_4_6_10 : Closed (T .high 4 4 6 10 31 100 100 0) := ⟨cert_4_4_4_6_10, cert_4_4_4_6_10_check, rfl⟩
theorem closed_4_4_4_11_14 : Closed (T .high 4 4 11 14 26 100 100 0) := ⟨cert_4_4_4_11_14, cert_4_4_4_11_14_check, rfl⟩
theorem closed_4_4_4_15_22 : Closed (T .high 4 4 15 22 21 100 100 0) := ⟨cert_4_4_4_15_22, cert_4_4_4_15_22_check, rfl⟩
theorem closed_4_4_4_23_46 : Closed (T .high 4 4 23 46 0 0 100 0) := ⟨cert_4_4_4_23_46, cert_4_4_4_23_46_check, rfl⟩
theorem closed_4_4_4_47_0 : Closed (T .high 4 4 47 0 0 0 100 0) := ⟨cert_4_4_4_47_0, cert_4_4_4_47_0_check, rfl⟩
theorem closed_4_5_5_3_3 : Closed (T .high 5 5 3 3 57 100 60 0) := ⟨cert_4_5_5_3_3, cert_4_5_5_3_3_check, rfl⟩
theorem closed_4_5_5_4_5 : Closed (T .high 5 5 4 5 44 100 70 0) := ⟨cert_4_5_5_4_5, cert_4_5_5_4_5_check, rfl⟩
theorem closed_4_5_5_6_10 : Closed (T .high 5 5 6 10 31 100 100 0) := ⟨cert_4_5_5_6_10, cert_4_5_5_6_10_check, rfl⟩
theorem closed_4_5_5_11_22 : Closed (T .high 5 5 11 22 21 100 100 0) := ⟨cert_4_5_5_11_22, cert_4_5_5_11_22_check, rfl⟩
theorem closed_4_5_5_23_46 : Closed (T .high 5 5 23 46 0 0 100 0) := ⟨cert_4_5_5_23_46, cert_4_5_5_23_46_check, rfl⟩
theorem closed_4_5_5_47_0 : Closed (T .high 5 5 47 0 0 0 100 0) := ⟨cert_4_5_5_47_0, cert_4_5_5_47_0_check, rfl⟩
theorem closed_4_6_6_3_3 : Closed (T .high 6 6 3 3 57 100 60 0) := ⟨cert_4_6_6_3_3, cert_4_6_6_3_3_check, rfl⟩
theorem closed_4_6_6_4_5 : Closed (T .high 6 6 4 5 44 100 70 0) := ⟨cert_4_6_6_4_5, cert_4_6_6_4_5_check, rfl⟩
theorem closed_4_6_6_6_10 : Closed (T .high 6 6 6 10 31 100 70 0) := ⟨cert_4_6_6_6_10, cert_4_6_6_6_10_check, rfl⟩
theorem closed_4_6_6_11_14 : Closed (T .high 6 6 11 14 26 100 80 0) := ⟨cert_4_6_6_11_14, cert_4_6_6_11_14_check, rfl⟩
theorem closed_4_6_6_15_22 : Closed (T .high 6 6 15 22 21 100 80 0) := ⟨cert_4_6_6_15_22, cert_4_6_6_15_22_check, rfl⟩
theorem closed_4_6_6_23_46 : Closed (T .high 6 6 23 46 0 0 80 0) := ⟨cert_4_6_6_23_46, cert_4_6_6_23_46_check, rfl⟩
theorem closed_4_6_6_47_0 : Closed (T .high 6 6 47 0 0 0 80 0) := ⟨cert_4_6_6_47_0, cert_4_6_6_47_0_check, rfl⟩
theorem closed_4_7_7_11_16 : Closed (T .high 7 7 11 16 25 100 80 0) := ⟨cert_4_7_7_11_16, cert_4_7_7_11_16_check, rfl⟩
theorem closed_4_7_7_17_33 : Closed (T .high 7 7 17 33 0 0 80 0) := ⟨cert_4_7_7_17_33, cert_4_7_7_17_33_check, rfl⟩
theorem closed_4_7_7_34_0 : Closed (T .high 7 7 34 0 0 0 80 0) := ⟨cert_4_7_7_34_0, cert_4_7_7_34_0_check, rfl⟩
theorem closed_4_7_9_7_10 : Closed (T .high 7 9 7 10 31 100 80 0) := ⟨cert_4_7_9_7_10, cert_4_7_9_7_10_check, rfl⟩
theorem closed_4_7_10_3_3 : Closed (T .high 7 10 3 3 57 100 60 0) := ⟨cert_4_7_10_3_3, cert_4_7_10_3_3_check, rfl⟩
theorem closed_4_7_10_4_4 : Closed (T .high 7 10 4 4 50 100 70 0) := ⟨cert_4_7_10_4_4, cert_4_7_10_4_4_check, rfl⟩
theorem closed_4_7_10_5_5 : Closed (T .high 7 10 5 5 44 100 70 0) := ⟨cert_4_7_10_5_5, cert_4_7_10_5_5_check, rfl⟩
theorem closed_4_7_10_6_6 : Closed (T .high 7 10 6 6 40 100 70 0) := ⟨cert_4_7_10_6_6, cert_4_7_10_6_6_check, rfl⟩
theorem closed_4_8_9_11_16 : Closed (T .high 8 9 11 16 25 100 80 0) := ⟨cert_4_8_9_11_16, cert_4_8_9_11_16_check, rfl⟩
theorem closed_4_8_9_17_33 : Closed (T .high 8 9 17 33 0 0 80 0) := ⟨cert_4_8_9_17_33, cert_4_8_9_17_33_check, rfl⟩
theorem closed_4_8_9_34_0 : Closed (T .high 8 9 34 0 0 0 80 0) := ⟨cert_4_8_9_34_0, cert_4_8_9_34_0_check, rfl⟩
theorem closed_4_10_11_34_0 : Closed (T .high 10 11 34 0 0 0 80 0) := ⟨cert_4_10_11_34_0, cert_4_10_11_34_0_check, rfl⟩
theorem closed_4_10_14_7_10 : Closed (T .high 10 14 7 10 31 100 80 0) := ⟨cert_4_10_14_7_10, cert_4_10_14_7_10_check, rfl⟩
theorem closed_4_10_14_11_16 : Closed (T .high 10 14 11 16 25 100 80 0) := ⟨cert_4_10_14_11_16, cert_4_10_14_11_16_check, rfl⟩
theorem closed_4_10_14_17_33 : Closed (T .high 10 14 17 33 0 0 80 0) := ⟨cert_4_10_14_17_33, cert_4_10_14_17_33_check, rfl⟩
theorem closed_4_11_19_3_3 : Closed (T .high 11 19 3 3 57 100 60 0) := ⟨cert_4_11_19_3_3, cert_4_11_19_3_3_check, rfl⟩
theorem closed_4_11_19_4_4 : Closed (T .high 11 19 4 4 50 100 70 0) := ⟨cert_4_11_19_4_4, cert_4_11_19_4_4_check, rfl⟩
theorem closed_4_11_19_5_5 : Closed (T .high 11 19 5 5 44 100 70 0) := ⟨cert_4_11_19_5_5, cert_4_11_19_5_5_check, rfl⟩
theorem closed_4_11_19_6_6 : Closed (T .high 11 19 6 6 40 100 70 0) := ⟨cert_4_11_19_6_6, cert_4_11_19_6_6_check, rfl⟩
theorem closed_4_12_14_34_0 : Closed (T .high 12 14 34 0 0 0 80 0) := ⟨cert_4_12_14_34_0, cert_4_12_14_34_0_check, rfl⟩
theorem closed_4_15_18_34_0 : Closed (T .high 15 18 34 0 0 0 80 0) := ⟨cert_4_15_18_34_0, cert_4_15_18_34_0_check, rfl⟩
theorem closed_4_15_23_7_10 : Closed (T .high 15 23 7 10 31 100 80 0) := ⟨cert_4_15_23_7_10, cert_4_15_23_7_10_check, rfl⟩
theorem closed_4_15_23_11_16 : Closed (T .high 15 23 11 16 25 100 80 0) := ⟨cert_4_15_23_11_16, cert_4_15_23_11_16_check, rfl⟩
theorem closed_4_15_23_17_33 : Closed (T .high 15 23 17 33 0 0 80 0) := ⟨cert_4_15_23_17_33, cert_4_15_23_17_33_check, rfl⟩
theorem closed_4_19_23_34_0 : Closed (T .high 19 23 34 0 0 0 80 0) := ⟨cert_4_19_23_34_0, cert_4_19_23_34_0_check, rfl⟩
theorem closed_4_20_40_3_3 : Closed (T .high 20 40 3 3 57 100 60 0) := ⟨cert_4_20_40_3_3, cert_4_20_40_3_3_check, rfl⟩
theorem closed_4_20_40_4_4 : Closed (T .high 20 40 4 4 50 100 70 0) := ⟨cert_4_20_40_4_4, cert_4_20_40_4_4_check, rfl⟩
theorem closed_4_20_40_5_5 : Closed (T .high 20 40 5 5 44 100 70 0) := ⟨cert_4_20_40_5_5, cert_4_20_40_5_5_check, rfl⟩
theorem closed_4_20_40_6_6 : Closed (T .high 20 40 6 6 40 100 70 0) := ⟨cert_4_20_40_6_6, cert_4_20_40_6_6_check, rfl⟩
theorem closed_4_24_32_17_33 : Closed (T .high 24 32 17 33 0 0 80 0) := ⟨cert_4_24_32_17_33, cert_4_24_32_17_33_check, rfl⟩
theorem closed_4_24_32_34_0 : Closed (T .high 24 32 34 0 0 0 80 0) := ⟨cert_4_24_32_34_0, cert_4_24_32_34_0_check, rfl⟩
theorem closed_4_24_50_7_10 : Closed (T .high 24 50 7 10 31 100 80 0) := ⟨cert_4_24_50_7_10, cert_4_24_50_7_10_check, rfl⟩
theorem closed_4_24_50_11_16 : Closed (T .high 24 50 11 16 25 100 80 0) := ⟨cert_4_24_50_11_16, cert_4_24_50_11_16_check, rfl⟩
theorem closed_4_33_50_17_33 : Closed (T .high 33 50 17 33 0 0 80 0) := ⟨cert_4_33_50_17_33, cert_4_33_50_17_33_check, rfl⟩
theorem closed_4_33_50_34_0 : Closed (T .high 33 50 34 0 0 0 80 0) := ⟨cert_4_33_50_34_0, cert_4_33_50_34_0_check, rfl⟩
theorem closed_4_41_0_3_3 : Closed (T .high 41 0 3 3 57 100 60 0) := ⟨cert_4_41_0_3_3, cert_4_41_0_3_3_check, rfl⟩
theorem closed_4_41_0_4_4 : Closed (T .high 41 0 4 4 50 100 70 0) := ⟨cert_4_41_0_4_4, cert_4_41_0_4_4_check, rfl⟩
theorem closed_4_41_0_5_5 : Closed (T .high 41 0 5 5 44 100 70 0) := ⟨cert_4_41_0_5_5, cert_4_41_0_5_5_check, rfl⟩
theorem closed_4_41_82_6_6 : Closed (T .high 41 82 6 6 40 100 70 0) := ⟨cert_4_41_82_6_6, cert_4_41_82_6_6_check, rfl⟩
theorem closed_4_51_102_7_8 : Closed (T .high 51 102 7 8 35 100 80 0) := ⟨cert_4_51_102_7_8, cert_4_51_102_7_8_check, rfl⟩
theorem closed_4_51_102_9_10 : Closed (T .high 51 102 9 10 31 100 80 0) := ⟨cert_4_51_102_9_10, cert_4_51_102_9_10_check, rfl⟩
theorem closed_4_51_102_11_16 : Closed (T .high 51 102 11 16 25 100 80 0) := ⟨cert_4_51_102_11_16, cert_4_51_102_11_16_check, rfl⟩
theorem closed_4_51_102_17_33 : Closed (T .high 51 102 17 33 0 0 80 0) := ⟨cert_4_51_102_17_33, cert_4_51_102_17_33_check, rfl⟩
theorem closed_4_51_102_34_68 : Closed (T .high 51 102 34 68 0 0 80 0) := ⟨cert_4_51_102_34_68, cert_4_51_102_34_68_check, rfl⟩
theorem closed_4_51_102_69_0 : Closed (T .high 51 102 69 0 0 0 80 0) := ⟨cert_4_51_102_69_0, cert_4_51_102_69_0_check, rfl⟩
theorem closed_4_83_0_6_6 : Closed (T .high 83 0 6 6 40 100 70 0) := ⟨cert_4_83_0_6_6, cert_4_83_0_6_6_check, rfl⟩
theorem closed_4_103_0_7_8 : Closed (T .high 103 0 7 8 35 100 80 0) := ⟨cert_4_103_0_7_8, cert_4_103_0_7_8_check, rfl⟩
theorem closed_4_103_0_9_10 : Closed (T .high 103 0 9 10 31 100 80 0) := ⟨cert_4_103_0_9_10, cert_4_103_0_9_10_check, rfl⟩
theorem closed_4_103_0_17_22 : Closed (T .high 103 0 17 22 21 100 80 0) := ⟨cert_4_103_0_17_22, cert_4_103_0_17_22_check, rfl⟩
theorem closed_4_103_206_11_13 : Closed (T .high 103 206 11 13 27 100 80 0) := ⟨cert_4_103_206_11_13, cert_4_103_206_11_13_check, rfl⟩
theorem closed_4_103_206_14_16 : Closed (T .high 103 206 14 16 25 100 80 0) := ⟨cert_4_103_206_14_16, cert_4_103_206_14_16_check, rfl⟩
theorem closed_4_103_206_23_33 : Closed (T .high 103 206 23 33 0 0 80 0) := ⟨cert_4_103_206_23_33, cert_4_103_206_23_33_check, rfl⟩
theorem closed_4_103_206_34_68 : Closed (T .high 103 206 34 68 0 0 80 0) := ⟨cert_4_103_206_34_68, cert_4_103_206_34_68_check, rfl⟩
theorem closed_4_103_206_69_0 : Closed (T .high 103 206 69 0 0 0 80 0) := ⟨cert_4_103_206_69_0, cert_4_103_206_69_0_check, rfl⟩
theorem closed_4_207_0_11_13 : Closed (T .high 207 0 11 13 27 100 80 0) := ⟨cert_4_207_0_11_13, cert_4_207_0_11_13_check, rfl⟩
theorem closed_4_207_0_14_16 : Closed (T .high 207 0 14 16 25 100 80 0) := ⟨cert_4_207_0_14_16, cert_4_207_0_14_16_check, rfl⟩
theorem closed_4_207_0_23_33 : Closed (T .high 207 0 23 33 0 0 80 0) := ⟨cert_4_207_0_23_33, cert_4_207_0_23_33_check, rfl⟩
theorem closed_4_207_0_34_45 : Closed (T .high 207 0 34 45 0 0 80 0) := ⟨cert_4_207_0_34_45, cert_4_207_0_34_45_check, rfl⟩
theorem closed_4_207_0_46_68 : Closed (T .high 207 0 46 68 0 0 80 0) := ⟨cert_4_207_0_46_68, cert_4_207_0_46_68_check, rfl⟩
theorem closed_4_207_0_69_138 : Closed (T .high 207 0 69 138 0 0 80 0) := ⟨cert_4_207_0_69_138, cert_4_207_0_69_138_check, rfl⟩
theorem closed_4_207_0_139_0 : Closed (T .high 207 0 139 0 0 0 80 0) := ⟨cert_4_207_0_139_0, cert_4_207_0_139_0_check, rfl⟩
def tiles_high : List Tile := [T .high 2 2 3 3 57 100 60 0,
    T .high 2 2 4 4 50 100 70 0,
    T .high 2 2 5 6 40 100 100 0,
    T .high 2 2 7 12 28 100 100 0,
    T .high 2 2 13 24 20 100 100 0,
    T .high 2 2 25 50 0 0 100 0,
    T .high 2 2 51 0 0 0 100 0,
    T .high 3 3 3 3 57 100 60 0,
    T .high 3 3 4 5 44 100 70 0,
    T .high 3 3 6 10 31 100 100 0,
    T .high 3 3 11 14 26 100 100 0,
    T .high 3 3 15 22 21 100 100 0,
    T .high 3 3 23 30 0 0 100 0,
    T .high 3 3 31 46 0 0 100 0,
    T .high 3 3 47 94 0 0 100 0,
    T .high 3 3 95 0 0 0 100 0,
    T .high 4 4 3 3 57 100 60 0,
    T .high 4 4 4 5 44 100 70 0,
    T .high 4 4 6 10 31 100 100 0,
    T .high 4 4 11 14 26 100 100 0,
    T .high 4 4 15 22 21 100 100 0,
    T .high 4 4 23 46 0 0 100 0,
    T .high 4 4 47 0 0 0 100 0,
    T .high 5 5 3 3 57 100 60 0,
    T .high 5 5 4 5 44 100 70 0,
    T .high 5 5 6 10 31 100 100 0,
    T .high 5 5 11 22 21 100 100 0,
    T .high 5 5 23 46 0 0 100 0,
    T .high 5 5 47 0 0 0 100 0,
    T .high 6 6 3 3 57 100 60 0,
    T .high 6 6 4 5 44 100 70 0,
    T .high 6 6 6 10 31 100 70 0,
    T .high 6 6 11 14 26 100 80 0,
    T .high 6 6 15 22 21 100 80 0,
    T .high 6 6 23 46 0 0 80 0,
    T .high 6 6 47 0 0 0 80 0,
    T .high 7 7 11 16 25 100 80 0,
    T .high 7 7 17 33 0 0 80 0,
    T .high 7 7 34 0 0 0 80 0,
    T .high 7 9 7 10 31 100 80 0,
    T .high 7 10 3 3 57 100 60 0,
    T .high 7 10 4 4 50 100 70 0,
    T .high 7 10 5 5 44 100 70 0,
    T .high 7 10 6 6 40 100 70 0,
    T .high 8 9 11 16 25 100 80 0,
    T .high 8 9 17 33 0 0 80 0,
    T .high 8 9 34 0 0 0 80 0,
    T .high 10 11 34 0 0 0 80 0,
    T .high 10 14 7 10 31 100 80 0,
    T .high 10 14 11 16 25 100 80 0,
    T .high 10 14 17 33 0 0 80 0,
    T .high 11 19 3 3 57 100 60 0,
    T .high 11 19 4 4 50 100 70 0,
    T .high 11 19 5 5 44 100 70 0,
    T .high 11 19 6 6 40 100 70 0,
    T .high 12 14 34 0 0 0 80 0,
    T .high 15 18 34 0 0 0 80 0,
    T .high 15 23 7 10 31 100 80 0,
    T .high 15 23 11 16 25 100 80 0,
    T .high 15 23 17 33 0 0 80 0,
    T .high 19 23 34 0 0 0 80 0,
    T .high 20 40 3 3 57 100 60 0,
    T .high 20 40 4 4 50 100 70 0,
    T .high 20 40 5 5 44 100 70 0,
    T .high 20 40 6 6 40 100 70 0,
    T .high 24 32 17 33 0 0 80 0,
    T .high 24 32 34 0 0 0 80 0,
    T .high 24 50 7 10 31 100 80 0,
    T .high 24 50 11 16 25 100 80 0,
    T .high 33 50 17 33 0 0 80 0,
    T .high 33 50 34 0 0 0 80 0,
    T .high 41 0 3 3 57 100 60 0,
    T .high 41 0 4 4 50 100 70 0,
    T .high 41 0 5 5 44 100 70 0,
    T .high 41 82 6 6 40 100 70 0,
    T .high 51 102 7 8 35 100 80 0,
    T .high 51 102 9 10 31 100 80 0,
    T .high 51 102 11 16 25 100 80 0,
    T .high 51 102 17 33 0 0 80 0,
    T .high 51 102 34 68 0 0 80 0,
    T .high 51 102 69 0 0 0 80 0,
    T .high 83 0 6 6 40 100 70 0,
    T .high 103 0 7 8 35 100 80 0,
    T .high 103 0 9 10 31 100 80 0,
    T .high 103 0 17 22 21 100 80 0,
    T .high 103 206 11 13 27 100 80 0,
    T .high 103 206 14 16 25 100 80 0,
    T .high 103 206 23 33 0 0 80 0,
    T .high 103 206 34 68 0 0 80 0,
    T .high 103 206 69 0 0 0 80 0,
    T .high 207 0 11 13 27 100 80 0,
    T .high 207 0 14 16 25 100 80 0,
    T .high 207 0 23 33 0 0 80 0,
    T .high 207 0 34 45 0 0 80 0,
    T .high 207 0 46 68 0 0 80 0,
    T .high 207 0 69 138 0 0 80 0,
    T .high 207 0 139 0 0 0 80 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem closed_high : ∀ t ∈ tiles_high, Closed t :=
  List.forall_mem_cons.2 ⟨closed_4_2_2_3_3,
  List.forall_mem_cons.2 ⟨closed_4_2_2_4_4,
  List.forall_mem_cons.2 ⟨closed_4_2_2_5_6,
  List.forall_mem_cons.2 ⟨closed_4_2_2_7_12,
  List.forall_mem_cons.2 ⟨closed_4_2_2_13_24,
  List.forall_mem_cons.2 ⟨closed_4_2_2_25_50,
  List.forall_mem_cons.2 ⟨closed_4_2_2_51_0,
  List.forall_mem_cons.2 ⟨closed_4_3_3_3_3,
  List.forall_mem_cons.2 ⟨closed_4_3_3_4_5,
  List.forall_mem_cons.2 ⟨closed_4_3_3_6_10,
  List.forall_mem_cons.2 ⟨closed_4_3_3_11_14,
  List.forall_mem_cons.2 ⟨closed_4_3_3_15_22,
  List.forall_mem_cons.2 ⟨closed_4_3_3_23_30,
  List.forall_mem_cons.2 ⟨closed_4_3_3_31_46,
  List.forall_mem_cons.2 ⟨closed_4_3_3_47_94,
  List.forall_mem_cons.2 ⟨closed_4_3_3_95_0,
  List.forall_mem_cons.2 ⟨closed_4_4_4_3_3,
  List.forall_mem_cons.2 ⟨closed_4_4_4_4_5,
  List.forall_mem_cons.2 ⟨closed_4_4_4_6_10,
  List.forall_mem_cons.2 ⟨closed_4_4_4_11_14,
  List.forall_mem_cons.2 ⟨closed_4_4_4_15_22,
  List.forall_mem_cons.2 ⟨closed_4_4_4_23_46,
  List.forall_mem_cons.2 ⟨closed_4_4_4_47_0,
  List.forall_mem_cons.2 ⟨closed_4_5_5_3_3,
  List.forall_mem_cons.2 ⟨closed_4_5_5_4_5,
  List.forall_mem_cons.2 ⟨closed_4_5_5_6_10,
  List.forall_mem_cons.2 ⟨closed_4_5_5_11_22,
  List.forall_mem_cons.2 ⟨closed_4_5_5_23_46,
  List.forall_mem_cons.2 ⟨closed_4_5_5_47_0,
  List.forall_mem_cons.2 ⟨closed_4_6_6_3_3,
  List.forall_mem_cons.2 ⟨closed_4_6_6_4_5,
  List.forall_mem_cons.2 ⟨closed_4_6_6_6_10,
  List.forall_mem_cons.2 ⟨closed_4_6_6_11_14,
  List.forall_mem_cons.2 ⟨closed_4_6_6_15_22,
  List.forall_mem_cons.2 ⟨closed_4_6_6_23_46,
  List.forall_mem_cons.2 ⟨closed_4_6_6_47_0,
  List.forall_mem_cons.2 ⟨closed_4_7_7_11_16,
  List.forall_mem_cons.2 ⟨closed_4_7_7_17_33,
  List.forall_mem_cons.2 ⟨closed_4_7_7_34_0,
  List.forall_mem_cons.2 ⟨closed_4_7_9_7_10,
  List.forall_mem_cons.2 ⟨closed_4_7_10_3_3,
  List.forall_mem_cons.2 ⟨closed_4_7_10_4_4,
  List.forall_mem_cons.2 ⟨closed_4_7_10_5_5,
  List.forall_mem_cons.2 ⟨closed_4_7_10_6_6,
  List.forall_mem_cons.2 ⟨closed_4_8_9_11_16,
  List.forall_mem_cons.2 ⟨closed_4_8_9_17_33,
  List.forall_mem_cons.2 ⟨closed_4_8_9_34_0,
  List.forall_mem_cons.2 ⟨closed_4_10_11_34_0,
  List.forall_mem_cons.2 ⟨closed_4_10_14_7_10,
  List.forall_mem_cons.2 ⟨closed_4_10_14_11_16,
  List.forall_mem_cons.2 ⟨closed_4_10_14_17_33,
  List.forall_mem_cons.2 ⟨closed_4_11_19_3_3,
  List.forall_mem_cons.2 ⟨closed_4_11_19_4_4,
  List.forall_mem_cons.2 ⟨closed_4_11_19_5_5,
  List.forall_mem_cons.2 ⟨closed_4_11_19_6_6,
  List.forall_mem_cons.2 ⟨closed_4_12_14_34_0,
  List.forall_mem_cons.2 ⟨closed_4_15_18_34_0,
  List.forall_mem_cons.2 ⟨closed_4_15_23_7_10,
  List.forall_mem_cons.2 ⟨closed_4_15_23_11_16,
  List.forall_mem_cons.2 ⟨closed_4_15_23_17_33,
  List.forall_mem_cons.2 ⟨closed_4_19_23_34_0,
  List.forall_mem_cons.2 ⟨closed_4_20_40_3_3,
  List.forall_mem_cons.2 ⟨closed_4_20_40_4_4,
  List.forall_mem_cons.2 ⟨closed_4_20_40_5_5,
  List.forall_mem_cons.2 ⟨closed_4_20_40_6_6,
  List.forall_mem_cons.2 ⟨closed_4_24_32_17_33,
  List.forall_mem_cons.2 ⟨closed_4_24_32_34_0,
  List.forall_mem_cons.2 ⟨closed_4_24_50_7_10,
  List.forall_mem_cons.2 ⟨closed_4_24_50_11_16,
  List.forall_mem_cons.2 ⟨closed_4_33_50_17_33,
  List.forall_mem_cons.2 ⟨closed_4_33_50_34_0,
  List.forall_mem_cons.2 ⟨closed_4_41_0_3_3,
  List.forall_mem_cons.2 ⟨closed_4_41_0_4_4,
  List.forall_mem_cons.2 ⟨closed_4_41_0_5_5,
  List.forall_mem_cons.2 ⟨closed_4_41_82_6_6,
  List.forall_mem_cons.2 ⟨closed_4_51_102_7_8,
  List.forall_mem_cons.2 ⟨closed_4_51_102_9_10,
  List.forall_mem_cons.2 ⟨closed_4_51_102_11_16,
  List.forall_mem_cons.2 ⟨closed_4_51_102_17_33,
  List.forall_mem_cons.2 ⟨closed_4_51_102_34_68,
  List.forall_mem_cons.2 ⟨closed_4_51_102_69_0,
  List.forall_mem_cons.2 ⟨closed_4_83_0_6_6,
  List.forall_mem_cons.2 ⟨closed_4_103_0_7_8,
  List.forall_mem_cons.2 ⟨closed_4_103_0_9_10,
  List.forall_mem_cons.2 ⟨closed_4_103_0_17_22,
  List.forall_mem_cons.2 ⟨closed_4_103_206_11_13,
  List.forall_mem_cons.2 ⟨closed_4_103_206_14_16,
  List.forall_mem_cons.2 ⟨closed_4_103_206_23_33,
  List.forall_mem_cons.2 ⟨closed_4_103_206_34_68,
  List.forall_mem_cons.2 ⟨closed_4_103_206_69_0,
  List.forall_mem_cons.2 ⟨closed_4_207_0_11_13,
  List.forall_mem_cons.2 ⟨closed_4_207_0_14_16,
  List.forall_mem_cons.2 ⟨closed_4_207_0_23_33,
  List.forall_mem_cons.2 ⟨closed_4_207_0_34_45,
  List.forall_mem_cons.2 ⟨closed_4_207_0_46_68,
  List.forall_mem_cons.2 ⟨closed_4_207_0_69_138,
  List.forall_mem_cons.2 ⟨closed_4_207_0_139_0,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Checker
end
end

-- Checker.ClosedF
section
noncomputable section
namespace Checker
theorem closed_f_2_2_3_3 : Closed (T .far 2 2 3 3 57 100 60 0) := ⟨cert_f_2_2_3_3, cert_f_2_2_3_3_check, rfl⟩
theorem closed_f_2_2_4_4 : Closed (T .far 2 2 4 4 50 100 70 0) := ⟨cert_f_2_2_4_4, cert_f_2_2_4_4_check, rfl⟩
theorem closed_f_2_2_5_6 : Closed (T .far 2 2 5 6 40 100 100 0) := ⟨cert_f_2_2_5_6, cert_f_2_2_5_6_check, rfl⟩
theorem closed_f_2_2_7_12 : Closed (T .far 2 2 7 12 28 100 100 0) := ⟨cert_f_2_2_7_12, cert_f_2_2_7_12_check, rfl⟩
theorem closed_f_2_2_13_24 : Closed (T .far 2 2 13 24 20 100 100 0) := ⟨cert_f_2_2_13_24, cert_f_2_2_13_24_check, rfl⟩
theorem closed_f_2_2_25_0 : Closed (T .far 2 2 25 0 0 0 100 0) := ⟨cert_f_2_2_25_0, cert_f_2_2_25_0_check, rfl⟩
theorem closed_f_3_3_3_3 : Closed (T .far 3 3 3 3 57 100 60 0) := ⟨cert_f_3_3_3_3, cert_f_3_3_3_3_check, rfl⟩
theorem closed_f_3_3_4_5 : Closed (T .far 3 3 4 5 44 100 70 0) := ⟨cert_f_3_3_4_5, cert_f_3_3_4_5_check, rfl⟩
theorem closed_f_3_3_6_10 : Closed (T .far 3 3 6 10 31 100 100 0) := ⟨cert_f_3_3_6_10, cert_f_3_3_6_10_check, rfl⟩
theorem closed_f_3_3_11_22 : Closed (T .far 3 3 11 22 21 100 100 0) := ⟨cert_f_3_3_11_22, cert_f_3_3_11_22_check, rfl⟩
theorem closed_f_3_3_23_0 : Closed (T .far 3 3 23 0 0 0 100 0) := ⟨cert_f_3_3_23_0, cert_f_3_3_23_0_check, rfl⟩
theorem closed_f_4_4_3_3 : Closed (T .far 4 4 3 3 57 100 60 0) := ⟨cert_f_4_4_3_3, cert_f_4_4_3_3_check, rfl⟩
theorem closed_f_4_4_4_5 : Closed (T .far 4 4 4 5 44 100 70 0) := ⟨cert_f_4_4_4_5, cert_f_4_4_4_5_check, rfl⟩
theorem closed_f_4_4_6_10 : Closed (T .far 4 4 6 10 31 100 100 0) := ⟨cert_f_4_4_6_10, cert_f_4_4_6_10_check, rfl⟩
theorem closed_f_4_4_11_22 : Closed (T .far 4 4 11 22 21 100 100 0) := ⟨cert_f_4_4_11_22, cert_f_4_4_11_22_check, rfl⟩
theorem closed_f_4_4_23_0 : Closed (T .far 4 4 23 0 0 0 100 0) := ⟨cert_f_4_4_23_0, cert_f_4_4_23_0_check, rfl⟩
theorem closed_f_5_5_3_3 : Closed (T .far 5 5 3 3 57 100 60 0) := ⟨cert_f_5_5_3_3, cert_f_5_5_3_3_check, rfl⟩
theorem closed_f_5_5_4_5 : Closed (T .far 5 5 4 5 44 100 70 0) := ⟨cert_f_5_5_4_5, cert_f_5_5_4_5_check, rfl⟩
theorem closed_f_5_5_6_10 : Closed (T .far 5 5 6 10 31 100 100 0) := ⟨cert_f_5_5_6_10, cert_f_5_5_6_10_check, rfl⟩
theorem closed_f_5_5_11_22 : Closed (T .far 5 5 11 22 21 100 100 0) := ⟨cert_f_5_5_11_22, cert_f_5_5_11_22_check, rfl⟩
theorem closed_f_5_5_23_0 : Closed (T .far 5 5 23 0 0 0 100 0) := ⟨cert_f_5_5_23_0, cert_f_5_5_23_0_check, rfl⟩
theorem closed_f_6_6_3_3 : Closed (T .far 6 6 3 3 57 100 60 0) := ⟨cert_f_6_6_3_3, cert_f_6_6_3_3_check, rfl⟩
theorem closed_f_6_6_4_5 : Closed (T .far 6 6 4 5 44 100 70 0) := ⟨cert_f_6_6_4_5, cert_f_6_6_4_5_check, rfl⟩
theorem closed_f_6_6_6_10 : Closed (T .far 6 6 6 10 31 100 70 0) := ⟨cert_f_6_6_6_10, cert_f_6_6_6_10_check, rfl⟩
theorem closed_f_6_6_11_22 : Closed (T .far 6 6 11 22 21 100 80 0) := ⟨cert_f_6_6_11_22, cert_f_6_6_11_22_check, rfl⟩
theorem closed_f_6_6_23_0 : Closed (T .far 6 6 23 0 0 0 80 0) := ⟨cert_f_6_6_23_0, cert_f_6_6_23_0_check, rfl⟩
theorem closed_f_7_9_7_10 : Closed (T .far 7 9 7 10 31 100 80 0) := ⟨cert_f_7_9_7_10, cert_f_7_9_7_10_check, rfl⟩
theorem closed_f_7_9_11_16 : Closed (T .far 7 9 11 16 25 100 80 0) := ⟨cert_f_7_9_11_16, cert_f_7_9_11_16_check, rfl⟩
theorem closed_f_7_9_17_33 : Closed (T .far 7 9 17 33 0 0 80 0) := ⟨cert_f_7_9_17_33, cert_f_7_9_17_33_check, rfl⟩
theorem closed_f_7_9_34_0 : Closed (T .far 7 9 34 0 0 0 80 0) := ⟨cert_f_7_9_34_0, cert_f_7_9_34_0_check, rfl⟩
theorem closed_f_7_10_3_3 : Closed (T .far 7 10 3 3 57 100 60 0) := ⟨cert_f_7_10_3_3, cert_f_7_10_3_3_check, rfl⟩
theorem closed_f_7_10_4_4 : Closed (T .far 7 10 4 4 50 100 70 0) := ⟨cert_f_7_10_4_4, cert_f_7_10_4_4_check, rfl⟩
theorem closed_f_7_10_5_5 : Closed (T .far 7 10 5 5 44 100 70 0) := ⟨cert_f_7_10_5_5, cert_f_7_10_5_5_check, rfl⟩
theorem closed_f_7_10_6_6 : Closed (T .far 7 10 6 6 40 100 70 0) := ⟨cert_f_7_10_6_6, cert_f_7_10_6_6_check, rfl⟩
theorem closed_f_10_14_7_10 : Closed (T .far 10 14 7 10 31 100 80 0) := ⟨cert_f_10_14_7_10, cert_f_10_14_7_10_check, rfl⟩
theorem closed_f_10_14_11_16 : Closed (T .far 10 14 11 16 25 100 80 0) := ⟨cert_f_10_14_11_16, cert_f_10_14_11_16_check, rfl⟩
theorem closed_f_10_14_17_33 : Closed (T .far 10 14 17 33 0 0 80 0) := ⟨cert_f_10_14_17_33, cert_f_10_14_17_33_check, rfl⟩
theorem closed_f_10_14_34_0 : Closed (T .far 10 14 34 0 0 0 80 0) := ⟨cert_f_10_14_34_0, cert_f_10_14_34_0_check, rfl⟩
theorem closed_f_11_19_3_3 : Closed (T .far 11 19 3 3 57 100 60 0) := ⟨cert_f_11_19_3_3, cert_f_11_19_3_3_check, rfl⟩
theorem closed_f_11_19_4_4 : Closed (T .far 11 19 4 4 50 100 70 0) := ⟨cert_f_11_19_4_4, cert_f_11_19_4_4_check, rfl⟩
theorem closed_f_11_19_5_5 : Closed (T .far 11 19 5 5 44 100 70 0) := ⟨cert_f_11_19_5_5, cert_f_11_19_5_5_check, rfl⟩
theorem closed_f_11_19_6_6 : Closed (T .far 11 19 6 6 40 100 70 0) := ⟨cert_f_11_19_6_6, cert_f_11_19_6_6_check, rfl⟩
theorem closed_f_15_23_7_10 : Closed (T .far 15 23 7 10 31 100 80 0) := ⟨cert_f_15_23_7_10, cert_f_15_23_7_10_check, rfl⟩
theorem closed_f_15_23_11_16 : Closed (T .far 15 23 11 16 25 100 80 0) := ⟨cert_f_15_23_11_16, cert_f_15_23_11_16_check, rfl⟩
theorem closed_f_15_23_17_33 : Closed (T .far 15 23 17 33 0 0 80 0) := ⟨cert_f_15_23_17_33, cert_f_15_23_17_33_check, rfl⟩
theorem closed_f_15_23_34_0 : Closed (T .far 15 23 34 0 0 0 80 0) := ⟨cert_f_15_23_34_0, cert_f_15_23_34_0_check, rfl⟩
theorem closed_f_20_0_3_3 : Closed (T .far 20 0 3 3 57 100 60 0) := ⟨cert_f_20_0_3_3, cert_f_20_0_3_3_check, rfl⟩
theorem closed_f_20_0_4_4 : Closed (T .far 20 0 4 4 50 100 70 0) := ⟨cert_f_20_0_4_4, cert_f_20_0_4_4_check, rfl⟩
theorem closed_f_20_0_5_5 : Closed (T .far 20 0 5 5 44 100 70 0) := ⟨cert_f_20_0_5_5, cert_f_20_0_5_5_check, rfl⟩
theorem closed_f_20_0_6_6 : Closed (T .far 20 0 6 6 40 100 70 0) := ⟨cert_f_20_0_6_6, cert_f_20_0_6_6_check, rfl⟩
theorem closed_f_24_50_7_10 : Closed (T .far 24 50 7 10 31 100 80 0) := ⟨cert_f_24_50_7_10, cert_f_24_50_7_10_check, rfl⟩
theorem closed_f_24_50_11_16 : Closed (T .far 24 50 11 16 25 100 80 0) := ⟨cert_f_24_50_11_16, cert_f_24_50_11_16_check, rfl⟩
theorem closed_f_24_50_17_33 : Closed (T .far 24 50 17 33 0 0 80 0) := ⟨cert_f_24_50_17_33, cert_f_24_50_17_33_check, rfl⟩
theorem closed_f_24_50_34_0 : Closed (T .far 24 50 34 0 0 0 80 0) := ⟨cert_f_24_50_34_0, cert_f_24_50_34_0_check, rfl⟩
theorem closed_f_51_0_7_10 : Closed (T .far 51 0 7 10 31 100 80 0) := ⟨cert_f_51_0_7_10, cert_f_51_0_7_10_check, rfl⟩
theorem closed_f_51_0_11_16 : Closed (T .far 51 0 11 16 25 100 80 0) := ⟨cert_f_51_0_11_16, cert_f_51_0_11_16_check, rfl⟩
theorem closed_f_51_0_17_33 : Closed (T .far 51 0 17 33 0 0 80 0) := ⟨cert_f_51_0_17_33, cert_f_51_0_17_33_check, rfl⟩
theorem closed_f_51_102_34_0 : Closed (T .far 51 102 34 0 0 0 80 0) := ⟨cert_f_51_102_34_0, cert_f_51_102_34_0_check, rfl⟩
theorem closed_f_103_0_34_68 : Closed (T .far 103 0 34 68 0 0 80 0) := ⟨cert_f_103_0_34_68, cert_f_103_0_34_68_check, rfl⟩
theorem closed_f_103_0_69_0 : Closed (T .far 103 0 69 0 0 0 80 0) := ⟨cert_f_103_0_69_0, cert_f_103_0_69_0_check, rfl⟩
def tiles_far : List Tile := [T .far 2 2 3 3 57 100 60 0,
    T .far 2 2 4 4 50 100 70 0,
    T .far 2 2 5 6 40 100 100 0,
    T .far 2 2 7 12 28 100 100 0,
    T .far 2 2 13 24 20 100 100 0,
    T .far 2 2 25 0 0 0 100 0,
    T .far 3 3 3 3 57 100 60 0,
    T .far 3 3 4 5 44 100 70 0,
    T .far 3 3 6 10 31 100 100 0,
    T .far 3 3 11 22 21 100 100 0,
    T .far 3 3 23 0 0 0 100 0,
    T .far 4 4 3 3 57 100 60 0,
    T .far 4 4 4 5 44 100 70 0,
    T .far 4 4 6 10 31 100 100 0,
    T .far 4 4 11 22 21 100 100 0,
    T .far 4 4 23 0 0 0 100 0,
    T .far 5 5 3 3 57 100 60 0,
    T .far 5 5 4 5 44 100 70 0,
    T .far 5 5 6 10 31 100 100 0,
    T .far 5 5 11 22 21 100 100 0,
    T .far 5 5 23 0 0 0 100 0,
    T .far 6 6 3 3 57 100 60 0,
    T .far 6 6 4 5 44 100 70 0,
    T .far 6 6 6 10 31 100 70 0,
    T .far 6 6 11 22 21 100 80 0,
    T .far 6 6 23 0 0 0 80 0,
    T .far 7 9 7 10 31 100 80 0,
    T .far 7 9 11 16 25 100 80 0,
    T .far 7 9 17 33 0 0 80 0,
    T .far 7 9 34 0 0 0 80 0,
    T .far 7 10 3 3 57 100 60 0,
    T .far 7 10 4 4 50 100 70 0,
    T .far 7 10 5 5 44 100 70 0,
    T .far 7 10 6 6 40 100 70 0,
    T .far 10 14 7 10 31 100 80 0,
    T .far 10 14 11 16 25 100 80 0,
    T .far 10 14 17 33 0 0 80 0,
    T .far 10 14 34 0 0 0 80 0,
    T .far 11 19 3 3 57 100 60 0,
    T .far 11 19 4 4 50 100 70 0,
    T .far 11 19 5 5 44 100 70 0,
    T .far 11 19 6 6 40 100 70 0,
    T .far 15 23 7 10 31 100 80 0,
    T .far 15 23 11 16 25 100 80 0,
    T .far 15 23 17 33 0 0 80 0,
    T .far 15 23 34 0 0 0 80 0,
    T .far 20 0 3 3 57 100 60 0,
    T .far 20 0 4 4 50 100 70 0,
    T .far 20 0 5 5 44 100 70 0,
    T .far 20 0 6 6 40 100 70 0,
    T .far 24 50 7 10 31 100 80 0,
    T .far 24 50 11 16 25 100 80 0,
    T .far 24 50 17 33 0 0 80 0,
    T .far 24 50 34 0 0 0 80 0,
    T .far 51 0 7 10 31 100 80 0,
    T .far 51 0 11 16 25 100 80 0,
    T .far 51 0 17 33 0 0 80 0,
    T .far 51 102 34 0 0 0 80 0,
    T .far 103 0 34 68 0 0 80 0,
    T .far 103 0 69 0 0 0 80 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem closed_far : ∀ t ∈ tiles_far, Closed t :=
  List.forall_mem_cons.2 ⟨closed_f_2_2_3_3,
  List.forall_mem_cons.2 ⟨closed_f_2_2_4_4,
  List.forall_mem_cons.2 ⟨closed_f_2_2_5_6,
  List.forall_mem_cons.2 ⟨closed_f_2_2_7_12,
  List.forall_mem_cons.2 ⟨closed_f_2_2_13_24,
  List.forall_mem_cons.2 ⟨closed_f_2_2_25_0,
  List.forall_mem_cons.2 ⟨closed_f_3_3_3_3,
  List.forall_mem_cons.2 ⟨closed_f_3_3_4_5,
  List.forall_mem_cons.2 ⟨closed_f_3_3_6_10,
  List.forall_mem_cons.2 ⟨closed_f_3_3_11_22,
  List.forall_mem_cons.2 ⟨closed_f_3_3_23_0,
  List.forall_mem_cons.2 ⟨closed_f_4_4_3_3,
  List.forall_mem_cons.2 ⟨closed_f_4_4_4_5,
  List.forall_mem_cons.2 ⟨closed_f_4_4_6_10,
  List.forall_mem_cons.2 ⟨closed_f_4_4_11_22,
  List.forall_mem_cons.2 ⟨closed_f_4_4_23_0,
  List.forall_mem_cons.2 ⟨closed_f_5_5_3_3,
  List.forall_mem_cons.2 ⟨closed_f_5_5_4_5,
  List.forall_mem_cons.2 ⟨closed_f_5_5_6_10,
  List.forall_mem_cons.2 ⟨closed_f_5_5_11_22,
  List.forall_mem_cons.2 ⟨closed_f_5_5_23_0,
  List.forall_mem_cons.2 ⟨closed_f_6_6_3_3,
  List.forall_mem_cons.2 ⟨closed_f_6_6_4_5,
  List.forall_mem_cons.2 ⟨closed_f_6_6_6_10,
  List.forall_mem_cons.2 ⟨closed_f_6_6_11_22,
  List.forall_mem_cons.2 ⟨closed_f_6_6_23_0,
  List.forall_mem_cons.2 ⟨closed_f_7_9_7_10,
  List.forall_mem_cons.2 ⟨closed_f_7_9_11_16,
  List.forall_mem_cons.2 ⟨closed_f_7_9_17_33,
  List.forall_mem_cons.2 ⟨closed_f_7_9_34_0,
  List.forall_mem_cons.2 ⟨closed_f_7_10_3_3,
  List.forall_mem_cons.2 ⟨closed_f_7_10_4_4,
  List.forall_mem_cons.2 ⟨closed_f_7_10_5_5,
  List.forall_mem_cons.2 ⟨closed_f_7_10_6_6,
  List.forall_mem_cons.2 ⟨closed_f_10_14_7_10,
  List.forall_mem_cons.2 ⟨closed_f_10_14_11_16,
  List.forall_mem_cons.2 ⟨closed_f_10_14_17_33,
  List.forall_mem_cons.2 ⟨closed_f_10_14_34_0,
  List.forall_mem_cons.2 ⟨closed_f_11_19_3_3,
  List.forall_mem_cons.2 ⟨closed_f_11_19_4_4,
  List.forall_mem_cons.2 ⟨closed_f_11_19_5_5,
  List.forall_mem_cons.2 ⟨closed_f_11_19_6_6,
  List.forall_mem_cons.2 ⟨closed_f_15_23_7_10,
  List.forall_mem_cons.2 ⟨closed_f_15_23_11_16,
  List.forall_mem_cons.2 ⟨closed_f_15_23_17_33,
  List.forall_mem_cons.2 ⟨closed_f_15_23_34_0,
  List.forall_mem_cons.2 ⟨closed_f_20_0_3_3,
  List.forall_mem_cons.2 ⟨closed_f_20_0_4_4,
  List.forall_mem_cons.2 ⟨closed_f_20_0_5_5,
  List.forall_mem_cons.2 ⟨closed_f_20_0_6_6,
  List.forall_mem_cons.2 ⟨closed_f_24_50_7_10,
  List.forall_mem_cons.2 ⟨closed_f_24_50_11_16,
  List.forall_mem_cons.2 ⟨closed_f_24_50_17_33,
  List.forall_mem_cons.2 ⟨closed_f_24_50_34_0,
  List.forall_mem_cons.2 ⟨closed_f_51_0_7_10,
  List.forall_mem_cons.2 ⟨closed_f_51_0_11_16,
  List.forall_mem_cons.2 ⟨closed_f_51_0_17_33,
  List.forall_mem_cons.2 ⟨closed_f_51_102_34_0,
  List.forall_mem_cons.2 ⟨closed_f_103_0_34_68,
  List.forall_mem_cons.2 ⟨closed_f_103_0_69_0,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Checker
end
end

-- Checker.Closed
section
noncomputable section
namespace Checker
theorem closed : ∀ t ∈ (plan systems).tiles, Closed t := by
  have e : (plan systems).tiles = tiles_low ++ (tiles_high ++ tiles_far) := rfl
  rw [e]
  exact List.forall_mem_append.2 ⟨closed_low, List.forall_mem_append.2 ⟨closed_high, closed_far⟩⟩
end Checker
end
end

