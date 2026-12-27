import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList49 : List Nat := [110, 111]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK49 : ∀ t ∈ rowList49, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 110 at hy
    change 2 ≤ 110*110+y*y at hL
    change 110*110+y*y ≤ 16383 at hU
    change Good 7 110 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 110 0 [(16, [(1461, 1351, 1, 0)]), (17, [(1461, 1352, 1, 0)]), (15, [(1461, 1353, 1, 0)]), (16, [(1461, 1354, 1, 0)]), (15, [(1461, 1355, 1, 0)]), (15, [(1461, 1356, 1, 0)]), (17, [(1461, 1357, 1, 0)]), (16, [(1461, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 110 8 [(16, [(1461, 1359, 1, 0)]), (16, [(1461, 1360, 1, 0)]), (16, [(1461, 1361, 1, 0)]), (15, [(1461, 1362, 1, 0)]), (15, [(1461, 1363, 1, 0)]), (15, [(1461, 1364, 1, 0)]), (18, [(1461, 1365, 1, 0)]), (14, [(1461, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 110 16 [(15, [(1461, 1367, 1, 0)]), (16, [(1461, 1368, 1, 0)]), (14, [(1461, 1369, 1, 0)]), (17, [(1461, 1370, 1, 0)]), (17, [(1461, 1371, 1, 0)]), (16, [(1461, 1372, 1, 0)]), (17, [(1461, 1373, 1, 0)]), (14, [(1461, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 110 24 [(17, [(1461, 1375, 1, 0)]), (17, [(1461, 1376, 1, 0)]), (15, [(1461, 1377, 1, 0)]), (15, [(1461, 1378, 1, 0)]), (15, [(1461, 1379, 1, 0)]), (15, [(1461, 1380, 1, 0)]), (16, [(1461, 1381, 1, 0)]), (17, [(1461, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 110 32 [(18, [(1461, 1383, 1, 0)]), (14, [(1461, 1384, 1, 0)]), (15, [(1461, 1385, 1, 0)]), (18, [(1461, 1386, 1, 0)]), (16, [(1461, 1387, 1, 0)]), (19, [(1461, 1388, 1, 0)]), (15, [(1461, 1389, 1, 0)]), (15, [(1461, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 110 40 [(16, [(1461, 1391, 1, 0)]), (15, [(1461, 1392, 1, 0)]), (15, [(1461, 1393, 1, 0)]), (14, [(1461, 1394, 1, 0)]), (15, [(1461, 1395, 1, 0)]), (19, [(1461, 1396, 1, 0)]), (16, [(1461, 1397, 1, 0)]), (17, [(1461, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 110 48 [(15, [(1461, 1399, 1, 0)]), (20, [(1461, 1400, 1, 0)]), (16, [(1461, 1401, 1, 0)]), (15, [(1461, 1402, 1, 0)]), (15, [(1461, 1403, 1, 0)]), (17, [(1461, 1404, 1, 0)]), (15, [(1461, 1405, 1, 0)]), (15, [(1461, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 110 56 [(17, [(1461, 1407, 1, 0)]), (15, [(1461, 1408, 1, 0)]), (17, [(1461, 1409, 1, 0)]), (15, [(1461, 1410, 1, 0)]), (15, [(1461, 1411, 1, 0)]), (18, [(1461, 1412, 1, 0)]), (16, [(1461, 1413, 1, 0)]), (15, [(1461, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 66
    · exact range_good (L := 2)
        (show chk 110 64 [(16, [(1461, 1415, 1, 0)]), (14, [(1461, 1416, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 66 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 111 at hy
    change 2 ≤ 111*111+y*y at hL
    change 111*111+y*y ≤ 16383 at hU
    change Good 7 111 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 111 0 [(17, [(1462, 1351, 1, 0)]), (16, [(1462, 1352, 1, 0)]), (16, [(1462, 1353, 1, 0)]), (14, [(1462, 1354, 1, 0)]), (16, [(1462, 1355, 1, 0)]), (17, [(1462, 1356, 1, 0)]), (15, [(1462, 1357, 1, 0)]), (15, [(1462, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 111 8 [(17, [(1462, 1359, 1, 0)]), (16, [(1462, 1360, 1, 0)]), (16, [(1462, 1361, 1, 0)]), (17, [(1462, 1362, 1, 0)]), (16, [(1462, 1363, 1, 0)]), (19, [(1462, 1364, 1, 0)]), (18, [(1462, 1365, 1, 0)]), (15, [(1462, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 111 16 [(18, [(1462, 1367, 1, 0)]), (15, [(1462, 1368, 1, 0)]), (18, [(1462, 1369, 1, 0)]), (15, [(1462, 1370, 1, 0)]), (16, [(1462, 1371, 1, 0)]), (18, [(1462, 1372, 1, 0)]), (17, [(1462, 1373, 1, 0)]), (16, [(1462, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 111 24 [(17, [(1462, 1375, 1, 0)]), (16, [(1462, 1376, 1, 0)]), (17, [(1462, 1377, 1, 0)]), (15, [(1462, 1378, 1, 0)]), (16, [(1462, 1379, 1, 0)]), (16, [(1462, 1380, 1, 0)]), (17, [(1462, 1381, 1, 0)]), (17, [(1462, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 111 32 [(17, [(1462, 1383, 1, 0)]), (14, [(1462, 1384, 1, 0)]), (16, [(1462, 1385, 1, 0)]), (16, [(1462, 1386, 1, 0)]), (16, [(1462, 1387, 1, 0)]), (17, [(1462, 1388, 1, 0)]), (15, [(1462, 1389, 1, 0)]), (16, [(1462, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 111 40 [(19, [(1462, 1391, 1, 0)]), (16, [(1462, 1392, 1, 0)]), (17, [(1462, 1393, 1, 0)]), (19, [(1462, 1394, 1, 0)]), (15, [(1462, 1395, 1, 0)]), (19, [(1462, 1396, 1, 0)]), (18, [(1462, 1397, 1, 0)]), (15, [(1462, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 111 48 [(16, [(1462, 1399, 1, 0)]), (17, [(1462, 1400, 1, 0)]), (16, [(1462, 1401, 1, 0)]), (15, [(1462, 1402, 1, 0)]), (15, [(1462, 1403, 1, 0)]), (15, [(1462, 1404, 1, 0)]), (15, [(1462, 1405, 1, 0)]), (19, [(1462, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 111 56 [(15, [(1462, 1407, 1, 0)]), (15, [(1462, 1408, 1, 0)]), (16, [(1462, 1409, 1, 0)]), (18, [(1462, 1410, 1, 0)]), (15, [(1462, 1411, 1, 0)]), (18, [(1462, 1412, 1, 0)]), (16, [(1462, 1413, 1, 0)]), (18, [(1462, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 64 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
