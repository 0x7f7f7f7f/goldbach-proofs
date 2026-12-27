import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList54 : List Nat := [122, 123, 124, 125, 126]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK54 : ∀ t ∈ rowList54, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 122 at hy
    change 2 ≤ 122*122+y*y at hL
    change 122*122+y*y ≤ 16383 at hU
    change Good 7 122 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 122 0 [(17, [(1473, 1351, 1, 0)]), (14, [(1473, 1352, 1, 0)]), (15, [(1473, 1353, 1, 0)]), (17, [(1473, 1354, 1, 0)]), (15, [(1473, 1355, 1, 0)]), (16, [(1473, 1356, 1, 0)]), (15, [(1473, 1357, 1, 0)]), (17, [(1473, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 122 8 [(17, [(1473, 1359, 1, 0)]), (17, [(1473, 1360, 1, 0)]), (17, [(1473, 1361, 1, 0)]), (17, [(1473, 1362, 1, 0)]), (20, [(1473, 1363, 1, 0)]), (16, [(1473, 1364, 1, 0)]), (16, [(1473, 1365, 1, 0)]), (14, [(1473, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 122 16 [(16, [(1473, 1367, 1, 0)]), (16, [(1473, 1368, 1, 0)]), (15, [(1473, 1369, 1, 0)]), (15, [(1473, 1370, 1, 0)]), (17, [(1473, 1371, 1, 0)]), (16, [(1473, 1372, 1, 0)]), (15, [(1473, 1373, 1, 0)]), (17, [(1473, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 122 24 [(20, [(1473, 1375, 1, 0)]), (16, [(1473, 1376, 1, 0)]), (16, [(1473, 1377, 1, 0)]), (15, [(1473, 1378, 1, 0)]), (17, [(1473, 1379, 1, 0)]), (16, [(1473, 1380, 1, 0)]), (16, [(1473, 1381, 1, 0)]), (15, [(1473, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 39
    · exact range_good (L := 7)
        (show chk 122 32 [(20, [(1473, 1383, 1, 0)]), (16, [(1473, 1384, 1, 0)]), (15, [(1473, 1385, 1, 0)]), (17, [(1473, 1386, 1, 0)]), (15, [(1473, 1387, 1, 0)]), (17, [(1473, 1388, 1, 0)]), (15, [(1473, 1389, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 39 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 123 at hy
    change 2 ≤ 123*123+y*y at hL
    change 123*123+y*y ≤ 16383 at hU
    change Good 7 123 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 123 0 [(17, [(1474, 1351, 1, 0)]), (16, [(1474, 1352, 1, 0)]), (15, [(1474, 1353, 1, 0)]), (17, [(1474, 1354, 1, 0)]), (16, [(1474, 1355, 1, 0)]), (17, [(1474, 1356, 1, 0)]), (14, [(1474, 1357, 1, 0)]), (16, [(1474, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 123 8 [(16, [(1474, 1359, 1, 0)]), (15, [(1474, 1360, 1, 0)]), (15, [(1474, 1361, 1, 0)]), (16, [(1474, 1362, 1, 0)]), (15, [(1474, 1363, 1, 0)]), (16, [(1474, 1364, 1, 0)]), (15, [(1474, 1365, 1, 0)]), (16, [(1474, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 123 16 [(16, [(1474, 1367, 1, 0)]), (15, [(1474, 1368, 1, 0)]), (16, [(1474, 1369, 1, 0)]), (15, [(1474, 1370, 1, 0)]), (15, [(1474, 1371, 1, 0)]), (16, [(1474, 1372, 1, 0)]), (16, [(1474, 1373, 1, 0)]), (14, [(1474, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 123 24 [(14, [(1474, 1375, 1, 0)]), (17, [(1474, 1376, 1, 0)]), (15, [(1474, 1377, 1, 0)]), (16, [(1474, 1378, 1, 0)]), (16, [(1474, 1379, 1, 0)]), (17, [(1474, 1380, 1, 0)]), (16, [(1474, 1381, 1, 0)]), (15, [(1474, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 36
    · exact range_good (L := 4)
        (show chk 123 32 [(16, [(1474, 1383, 1, 0)]), (18, [(1474, 1384, 1, 0)]), (17, [(1474, 1385, 1, 0)]), (16, [(1474, 1386, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 36 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 124 at hy
    change 2 ≤ 124*124+y*y at hL
    change 124*124+y*y ≤ 16383 at hU
    change Good 7 124 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 124 0 [(17, [(1475, 1351, 1, 0)]), (17, [(1475, 1352, 1, 0)]), (16, [(1475, 1353, 1, 0)]), (15, [(1475, 1354, 1, 0)]), (17, [(1475, 1355, 1, 0)]), (17, [(1475, 1356, 1, 0)]), (16, [(1475, 1357, 1, 0)]), (17, [(1475, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 124 8 [(16, [(1475, 1359, 1, 0)]), (17, [(1475, 1360, 1, 0)]), (17, [(1475, 1361, 1, 0)]), (16, [(1475, 1362, 1, 0)]), (15, [(1475, 1363, 1, 0)]), (15, [(1475, 1364, 1, 0)]), (14, [(1475, 1365, 1, 0)]), (17, [(1475, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 124 16 [(19, [(1475, 1367, 1, 0)]), (16, [(1475, 1368, 1, 0)]), (16, [(1475, 1369, 1, 0)]), (16, [(1475, 1370, 1, 0)]), (16, [(1475, 1371, 1, 0)]), (19, [(1475, 1372, 1, 0)]), (17, [(1475, 1373, 1, 0)]), (16, [(1475, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 124 24 [(14, [(1475, 1375, 1, 0)]), (15, [(1475, 1376, 1, 0)]), (15, [(1475, 1377, 1, 0)]), (17, [(1475, 1378, 1, 0)]), (17, [(1475, 1379, 1, 0)]), (17, [(1475, 1380, 1, 0)]), (17, [(1475, 1381, 1, 0)]), (16, [(1475, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 32 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 125 at hy
    change 2 ≤ 125*125+y*y at hL
    change 125*125+y*y ≤ 16383 at hU
    change Good 7 125 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 125 0 [(15, [(1351, 1351, 0, 0), (1476, 1351, 1, 0)]), (15, [(1476, 1352, 1, 0)]), (19, [(1476, 1353, 1, 0)]), (15, [(1476, 1354, 1, 0)]), (18, [(1476, 1355, 1, 0)]), (18, [(1476, 1356, 1, 0)]), (16, [(1476, 1357, 1, 0)]), (16, [(1476, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 125 8 [(16, [(1476, 1359, 1, 0)]), (15, [(1476, 1360, 1, 0)]), (16, [(1476, 1361, 1, 0)]), (16, [(1476, 1362, 1, 0)]), (17, [(1476, 1363, 1, 0)]), (16, [(1476, 1364, 1, 0)]), (19, [(1476, 1365, 1, 0)]), (17, [(1476, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 125 16 [(17, [(1476, 1367, 1, 0)]), (17, [(1476, 1368, 1, 0)]), (15, [(1476, 1369, 1, 0)]), (16, [(1476, 1370, 1, 0)]), (15, [(1476, 1371, 1, 0)]), (15, [(1476, 1372, 1, 0)]), (16, [(1476, 1373, 1, 0)]), (15, [(1476, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 28
    · exact range_good (L := 4)
        (show chk 125 24 [(16, [(1476, 1375, 1, 0)]), (17, [(1476, 1376, 1, 0)]), (15, [(1476, 1377, 1, 0)]), (15, [(1476, 1378, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 28 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 126 at hy
    change 2 ≤ 126*126+y*y at hL
    change 126*126+y*y ≤ 16383 at hU
    change Good 7 126 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 126 0 [(15, [(1477, 1351, 1, 0)]), (16, [(1477, 1352, 1, 0)]), (16, [(1477, 1353, 1, 0)]), (17, [(1477, 1354, 1, 0)]), (15, [(1477, 1355, 1, 0)]), (18, [(1477, 1356, 1, 0)]), (16, [(1477, 1357, 1, 0)]), (16, [(1477, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 126 8 [(16, [(1477, 1359, 1, 0)]), (15, [(1477, 1360, 1, 0)]), (15, [(1477, 1361, 1, 0)]), (16, [(1477, 1362, 1, 0)]), (15, [(1477, 1363, 1, 0)]), (15, [(1477, 1364, 1, 0)]), (16, [(1477, 1365, 1, 0)]), (15, [(1477, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 23
    · exact range_good (L := 7)
        (show chk 126 16 [(15, [(1477, 1367, 1, 0)]), (16, [(1477, 1368, 1, 0)]), (15, [(1477, 1369, 1, 0)]), (17, [(1477, 1370, 1, 0)]), (15, [(1477, 1371, 1, 0)]), (18, [(1477, 1372, 1, 0)]), (16, [(1477, 1373, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 23 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
