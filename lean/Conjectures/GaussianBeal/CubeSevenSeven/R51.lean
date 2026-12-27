import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList51 : List Nat := [114, 115]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK51 : ∀ t ∈ rowList51, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 114 at hy
    change 2 ≤ 114*114+y*y at hL
    change 114*114+y*y ≤ 16383 at hU
    change Good 7 114 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 114 0 [(16, [(1465, 1351, 1, 0)]), (15, [(1465, 1352, 1, 0)]), (16, [(1465, 1353, 1, 0)]), (15, [(1465, 1354, 1, 0)]), (15, [(1465, 1355, 1, 0)]), (15, [(1465, 1356, 1, 0)]), (15, [(1465, 1357, 1, 0)]), (16, [(1465, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 114 8 [(15, [(1465, 1359, 1, 0)]), (16, [(1465, 1360, 1, 0)]), (18, [(1465, 1361, 1, 0)]), (18, [(1465, 1362, 1, 0)]), (14, [(1465, 1363, 1, 0)]), (16, [(1465, 1364, 1, 0)]), (15, [(1465, 1365, 1, 0)]), (18, [(1465, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 114 16 [(16, [(1465, 1367, 1, 0)]), (16, [(1465, 1368, 1, 0)]), (17, [(1465, 1369, 1, 0)]), (16, [(1465, 1370, 1, 0)]), (16, [(1465, 1371, 1, 0)]), (14, [(1465, 1372, 1, 0)]), (18, [(1465, 1373, 1, 0)]), (15, [(1465, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 114 24 [(15, [(1465, 1375, 1, 0)]), (13, [(1465, 1376, 1, 0)]), (16, [(1465, 1377, 1, 0)]), (18, [(1465, 1378, 1, 0)]), (15, [(1465, 1379, 1, 0)]), (15, [(1465, 1380, 1, 0)]), (15, [(1465, 1381, 1, 0)]), (15, [(1465, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 114 32 [(16, [(1465, 1383, 1, 0)]), (15, [(1465, 1384, 1, 0)]), (15, [(1465, 1385, 1, 0)]), (16, [(1465, 1386, 1, 0)]), (15, [(1465, 1387, 1, 0)]), (17, [(1465, 1388, 1, 0)]), (16, [(1465, 1389, 1, 0)]), (17, [(1465, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 114 40 [(15, [(1465, 1391, 1, 0)]), (18, [(1465, 1392, 1, 0)]), (22, [(1465, 1393, 1, 0)]), (16, [(1465, 1394, 1, 0)]), (16, [(1465, 1395, 1, 0)]), (15, [(1465, 1396, 1, 0)]), (15, [(1465, 1397, 1, 0)]), (19, [(1465, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 114 48 [(15, [(1465, 1399, 1, 0)]), (15, [(1465, 1400, 1, 0)]), (15, [(1465, 1401, 1, 0)]), (16, [(1465, 1402, 1, 0)]), (15, [(1465, 1403, 1, 0)]), (19, [(1465, 1404, 1, 0)]), (15, [(1465, 1405, 1, 0)]), (23, [(1465, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 59
    · exact range_good (L := 3)
        (show chk 114 56 [(15, [(1465, 1407, 1, 0)]), (18, [(1465, 1408, 1, 0)]), (15, [(1465, 1409, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 59 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 115 at hy
    change 2 ≤ 115*115+y*y at hL
    change 115*115+y*y ≤ 16383 at hU
    change Good 7 115 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 115 0 [(21, [(1466, 1351, 1, 0)]), (14, [(1466, 1352, 1, 0)]), (16, [(1466, 1353, 1, 0)]), (16, [(1466, 1354, 1, 0)]), (16, [(1466, 1355, 1, 0)]), (16, [(1466, 1356, 1, 0)]), (15, [(1466, 1357, 1, 0)]), (16, [(1466, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 115 8 [(16, [(1466, 1359, 1, 0)]), (15, [(1466, 1360, 1, 0)]), (16, [(1466, 1361, 1, 0)]), (18, [(1466, 1362, 1, 0)]), (16, [(1466, 1363, 1, 0)]), (16, [(1466, 1364, 1, 0)]), (17, [(1466, 1365, 1, 0)]), (16, [(1466, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 115 16 [(16, [(1466, 1367, 1, 0)]), (15, [(1466, 1368, 1, 0)]), (16, [(1466, 1369, 1, 0)]), (19, [(1466, 1370, 1, 0)]), (16, [(1466, 1371, 1, 0)]), (19, [(1466, 1372, 1, 0)]), (16, [(1466, 1373, 1, 0)]), (15, [(1466, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 115 24 [(16, [(1466, 1375, 1, 0)]), (15, [(1466, 1376, 1, 0)]), (16, [(1466, 1377, 1, 0)]), (15, [(1466, 1378, 1, 0)]), (15, [(1466, 1379, 1, 0)]), (16, [(1466, 1380, 1, 0)]), (18, [(1466, 1381, 1, 0)]), (15, [(1466, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 115 32 [(18, [(1466, 1383, 1, 0)]), (16, [(1466, 1384, 1, 0)]), (16, [(1466, 1385, 1, 0)]), (15, [(1466, 1386, 1, 0)]), (16, [(1466, 1387, 1, 0)]), (15, [(1466, 1388, 1, 0)]), (15, [(1466, 1389, 1, 0)]), (16, [(1466, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 115 40 [(15, [(1466, 1391, 1, 0)]), (16, [(1466, 1392, 1, 0)]), (16, [(1466, 1393, 1, 0)]), (15, [(1466, 1394, 1, 0)]), (18, [(1466, 1395, 1, 0)]), (17, [(1466, 1396, 1, 0)]), (15, [(1466, 1397, 1, 0)]), (17, [(1466, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 115 48 [(15, [(1466, 1399, 1, 0)]), (15, [(1466, 1400, 1, 0)]), (15, [(1466, 1401, 1, 0)]), (15, [(1466, 1402, 1, 0)]), (16, [(1466, 1403, 1, 0)]), (16, [(1466, 1404, 1, 0)]), (17, [(1466, 1405, 1, 0)]), (15, [(1466, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 57
    · exact range_good (L := 1)
        (show chk 115 56 [(15, [(1466, 1407, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 57 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
