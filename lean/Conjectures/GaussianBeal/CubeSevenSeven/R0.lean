import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList0 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK0 : ∀ t ∈ rowList0, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 16383 at hU
    change Good 7 1 y
    have hypos : 1 ≤ y := by
      by_contra! h
      obtain rfl : y = 0 := by omega
      norm_num at hL
    by_cases h1 : y < 2
    · exact range_good (L := 1)
        (show chk 1 1 [(16, [(1350, 1350, -1, 0), (1352, 1352, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 16383 at hU
    change Good 7 2 y
    by_cases h0 : y < 3
    · exact range_good (L := 3)
        (show chk 2 0 [(23, [(1351, 1349, 0, -1), (1353, 1351, 1, 0), (1351, 1353, 0, 1)]), (15, [(1353, 1352, 1, 0)]), (16, [(1351, 1351, 0, 0), (1353, 1353, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 16383 at hU
    change Good 7 3 y
    by_cases h0 : y < 4
    · exact range_good (L := 4)
        (show chk 3 0 [(27, [(1354, 1351, 1, 0)]), (15, [(1354, 1352, 1, 0)]), (17, [(1354, 1353, 1, 0)]), (17, [(1354, 1354, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 16383 at hU
    change Good 7 4 y
    by_cases h0 : y < 5
    · exact range_good (L := 5)
        (show chk 4 0 [(16, [(1347, 1351, -1, 0), (1355, 1351, 1, 0)]), (15, [(1355, 1352, 1, 0)]), (16, [(1355, 1353, 1, 0)]), (15, [(1355, 1354, 1, 0)]), (16, [(1355, 1347, 0, -1), (1347, 1355, 0, 1), (1355, 1355, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 5 at hy
    change 2 ≤ 5*5+y*y at hL
    change 5*5+y*y ≤ 16383 at hU
    change Good 7 5 y
    by_cases h0 : y < 6
    · exact range_good (L := 6)
        (show chk 5 0 [(17, [(1356, 1351, 1, 0)]), (16, [(1356, 1352, 1, 0)]), (15, [(1356, 1353, 1, 0)]), (16, [(1356, 1354, 1, 0)]), (14, [(1356, 1355, 1, 0)]), (16, [(1356, 1356, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 6 at hy
    change 2 ≤ 6*6+y*y at hL
    change 6*6+y*y ≤ 16383 at hU
    change Good 7 6 y
    by_cases h0 : y < 7
    · exact range_good (L := 7)
        (show chk 6 0 [(17, [(1357, 1351, 1, 0)]), (17, [(1357, 1352, 1, 0)]), (15, [(1357, 1353, 1, 0)]), (17, [(1357, 1354, 1, 0)]), (21, [(1357, 1355, 1, 0)]), (16, [(1357, 1356, 1, 0)]), (17, [(1357, 1357, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 7 at hy
    change 2 ≤ 7*7+y*y at hL
    change 7*7+y*y ≤ 16383 at hU
    change Good 7 7 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 7 0 [(19, [(1358, 1351, 1, 0)]), (16, [(1358, 1352, 1, 0)]), (15, [(1358, 1353, 1, 0)]), (15, [(1358, 1354, 1, 0)]), (15, [(1358, 1355, 1, 0)]), (14, [(1358, 1356, 1, 0)]), (17, [(1358, 1357, 1, 0)]), (17, [(1358, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 8 at hy
    change 2 ≤ 8*8+y*y at hL
    change 8*8+y*y ≤ 16383 at hU
    change Good 7 8 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 8 0 [(19, [(1351, 1351, 0, 0), (1359, 1351, 1, 0)]), (15, [(1359, 1352, 1, 0)]), (15, [(1359, 1353, 1, 0)]), (15, [(1359, 1354, 1, 0)]), (15, [(1359, 1355, 1, 0)]), (16, [(1359, 1356, 1, 0)]), (16, [(1359, 1357, 1, 0)]), (15, [(1359, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 9
    · exact range_good (L := 1)
        (show chk 8 8 [(19, [(1343, 1343, -1, 0), (1359, 1359, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 9 at hy
    change 2 ≤ 9*9+y*y at hL
    change 9*9+y*y ≤ 16383 at hU
    change Good 7 9 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 9 0 [(17, [(1360, 1351, 1, 0)]), (16, [(1360, 1352, 1, 0)]), (16, [(1360, 1353, 1, 0)]), (15, [(1360, 1354, 1, 0)]), (17, [(1360, 1355, 1, 0)]), (15, [(1360, 1356, 1, 0)]), (17, [(1360, 1357, 1, 0)]), (15, [(1360, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 10
    · exact range_good (L := 2)
        (show chk 9 8 [(15, [(1360, 1359, 1, 0)]), (16, [(1360, 1360, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 10 at hy
    change 2 ≤ 10*10+y*y at hL
    change 10*10+y*y ≤ 16383 at hU
    change Good 7 10 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 10 0 [(14, [(1361, 1351, 1, 0)]), (17, [(1361, 1352, 1, 0)]), (15, [(1361, 1353, 1, 0)]), (15, [(1361, 1354, 1, 0)]), (15, [(1361, 1355, 1, 0)]), (16, [(1361, 1356, 1, 0)]), (15, [(1361, 1357, 1, 0)]), (16, [(1361, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 11
    · exact range_good (L := 3)
        (show chk 10 8 [(15, [(1361, 1359, 1, 0)]), (15, [(1361, 1360, 1, 0)]), (18, [(1361, 1361, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 11 at hy
    change 2 ≤ 11*11+y*y at hL
    change 11*11+y*y ≤ 16383 at hU
    change Good 7 11 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 11 0 [(18, [(1362, 1351, 1, 0)]), (16, [(1362, 1352, 1, 0)]), (16, [(1351, 1351, 0, 0), (1362, 1353, 1, 0)]), (16, [(1362, 1354, 1, 0)]), (16, [(1362, 1355, 1, 0)]), (18, [(1362, 1356, 1, 0)]), (17, [(1362, 1357, 1, 0)]), (14, [(1362, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 12
    · exact range_good (L := 4)
        (show chk 11 8 [(17, [(1362, 1359, 1, 0)]), (18, [(1362, 1360, 1, 0)]), (15, [(1362, 1361, 1, 0)]), (16, [(1362, 1362, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 12 at hy
    change 2 ≤ 12*12+y*y at hL
    change 12*12+y*y ≤ 16383 at hU
    change Good 7 12 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 12 0 [(19, [(1363, 1351, 1, 0)]), (17, [(1363, 1352, 1, 0)]), (18, [(1363, 1353, 1, 0)]), (16, [(1363, 1354, 1, 0)]), (17, [(1363, 1355, 1, 0)]), (16, [(1363, 1356, 1, 0)]), (19, [(1363, 1357, 1, 0)]), (15, [(1363, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 13
    · exact range_good (L := 5)
        (show chk 12 8 [(15, [(1363, 1359, 1, 0)]), (17, [(1363, 1360, 1, 0)]), (15, [(1363, 1361, 1, 0)]), (16, [(1363, 1362, 1, 0)]), (15, [(1363, 1363, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 13 at hy
    change 2 ≤ 13*13+y*y at hL
    change 13*13+y*y ≤ 16383 at hU
    change Good 7 13 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 13 0 [(19, [(1364, 1351, 1, 0)]), (15, [(1364, 1352, 1, 0)]), (17, [(1364, 1353, 1, 0)]), (18, [(1364, 1354, 1, 0)]), (16, [(1364, 1355, 1, 0)]), (16, [(1364, 1356, 1, 0)]), (15, [(1364, 1357, 1, 0)]), (16, [(1364, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 14
    · exact range_good (L := 6)
        (show chk 13 8 [(15, [(1364, 1359, 1, 0)]), (16, [(1338, 1342, -1, 0), (1364, 1360, 1, 0)]), (16, [(1364, 1361, 1, 0)]), (16, [(1364, 1362, 1, 0)]), (17, [(1364, 1363, 1, 0)]), (17, [(1364, 1364, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 14 at hy
    change 2 ≤ 14*14+y*y at hL
    change 14*14+y*y ≤ 16383 at hU
    change Good 7 14 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 14 0 [(15, [(1365, 1351, 1, 0)]), (15, [(1365, 1352, 1, 0)]), (16, [(1365, 1353, 1, 0)]), (15, [(1365, 1354, 1, 0)]), (15, [(1365, 1355, 1, 0)]), (16, [(1365, 1356, 1, 0)]), (18, [(1365, 1357, 1, 0)]), (16, [(1365, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 15
    · exact range_good (L := 7)
        (show chk 14 8 [(15, [(1365, 1359, 1, 0)]), (16, [(1365, 1360, 1, 0)]), (15, [(1365, 1361, 1, 0)]), (16, [(1365, 1362, 1, 0)]), (15, [(1365, 1363, 1, 0)]), (16, [(1365, 1364, 1, 0)]), (19, [(1365, 1365, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 15 at hy
    change 2 ≤ 15*15+y*y at hL
    change 15*15+y*y ≤ 16383 at hU
    change Good 7 15 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 15 0 [(18, [(1366, 1351, 1, 0)]), (16, [(1366, 1352, 1, 0)]), (17, [(1366, 1353, 1, 0)]), (16, [(1366, 1354, 1, 0)]), (16, [(1366, 1355, 1, 0)]), (15, [(1366, 1356, 1, 0)]), (15, [(1366, 1357, 1, 0)]), (17, [(1366, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 15 8 [(17, [(1366, 1359, 1, 0)]), (16, [(1366, 1360, 1, 0)]), (17, [(1366, 1361, 1, 0)]), (15, [(1366, 1362, 1, 0)]), (16, [(1366, 1363, 1, 0)]), (19, [(1366, 1364, 1, 0)]), (15, [(1366, 1365, 1, 0)]), (16, [(1366, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 16 at hy
    change 2 ≤ 16*16+y*y at hL
    change 16*16+y*y ≤ 16383 at hU
    change Good 7 16 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 16 0 [(15, [(1351, 1335, 0, -1), (1367, 1351, 1, 0), (1351, 1367, 0, 1)]), (16, [(1367, 1352, 1, 0)]), (17, [(1367, 1353, 1, 0)]), (17, [(1367, 1354, 1, 0)]), (14, [(1367, 1355, 1, 0)]), (16, [(1367, 1356, 1, 0)]), (15, [(1367, 1357, 1, 0)]), (14, [(1367, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 16 8 [(18, [(1367, 1359, 1, 0)]), (17, [(1367, 1360, 1, 0)]), (16, [(1367, 1361, 1, 0)]), (16, [(1367, 1362, 1, 0)]), (15, [(1367, 1363, 1, 0)]), (16, [(1367, 1364, 1, 0)]), (15, [(1367, 1365, 1, 0)]), (16, [(1367, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 17
    · exact range_good (L := 1)
        (show chk 16 16 [(17, [(1351, 1351, 0, 0), (1367, 1367, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
