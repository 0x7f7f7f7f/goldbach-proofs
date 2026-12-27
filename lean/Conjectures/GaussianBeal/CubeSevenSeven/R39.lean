import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList39 : List Nat := [95]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK39 : ∀ t ∈ rowList39, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 95 at hy
    change 2 ≤ 95*95+y*y at hL
    change 95*95+y*y ≤ 16383 at hU
    change Good 7 95 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 95 0 [(17, [(1446, 1351, 1, 0)]), (17, [(1446, 1352, 1, 0)]), (16, [(1446, 1353, 1, 0)]), (15, [(1446, 1354, 1, 0)]), (16, [(1446, 1355, 1, 0)]), (16, [(1446, 1356, 1, 0)]), (18, [(1446, 1357, 1, 0)]), (15, [(1446, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 95 8 [(16, [(1446, 1359, 1, 0)]), (14, [(1446, 1360, 1, 0)]), (16, [(1446, 1361, 1, 0)]), (17, [(1446, 1362, 1, 0)]), (16, [(1446, 1363, 1, 0)]), (19, [(1446, 1364, 1, 0)]), (15, [(1446, 1365, 1, 0)]), (15, [(1446, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 95 16 [(15, [(1446, 1367, 1, 0)]), (18, [(1446, 1368, 1, 0)]), (16, [(1446, 1369, 1, 0)]), (17, [(1446, 1370, 1, 0)]), (17, [(1446, 1371, 1, 0)]), (15, [(1446, 1372, 1, 0)]), (15, [(1446, 1373, 1, 0)]), (16, [(1446, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 95 24 [(15, [(1446, 1375, 1, 0)]), (14, [(1446, 1376, 1, 0)]), (18, [(1446, 1377, 1, 0)]), (15, [(1446, 1378, 1, 0)]), (17, [(1446, 1379, 1, 0)]), (16, [(1446, 1380, 1, 0)]), (17, [(1446, 1381, 1, 0)]), (15, [(1446, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 95 32 [(15, [(1446, 1383, 1, 0)]), (16, [(1446, 1384, 1, 0)]), (14, [(1446, 1385, 1, 0)]), (15, [(1446, 1386, 1, 0)]), (15, [(1446, 1387, 1, 0)]), (15, [(1446, 1388, 1, 0)]), (15, [(1446, 1389, 1, 0)]), (17, [(1446, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 95 40 [(16, [(1446, 1391, 1, 0)]), (17, [(1446, 1392, 1, 0)]), (14, [(1446, 1393, 1, 0)]), (16, [(1446, 1394, 1, 0)]), (16, [(1446, 1395, 1, 0)]), (16, [(1446, 1396, 1, 0)]), (16, [(1446, 1397, 1, 0)]), (16, [(1446, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 95 48 [(15, [(1446, 1399, 1, 0)]), (15, [(1446, 1400, 1, 0)]), (15, [(1446, 1401, 1, 0)]), (17, [(1446, 1402, 1, 0)]), (15, [(1446, 1403, 1, 0)]), (16, [(1446, 1404, 1, 0)]), (16, [(1446, 1405, 1, 0)]), (16, [(1446, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 95 56 [(16, [(1446, 1407, 1, 0)]), (15, [(1446, 1408, 1, 0)]), (20, [(1446, 1409, 1, 0)]), (20, [(1446, 1410, 1, 0)]), (15, [(1446, 1411, 1, 0)]), (17, [(1446, 1412, 1, 0)]), (16, [(1446, 1413, 1, 0)]), (16, [(1446, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 95 64 [(15, [(1446, 1415, 1, 0)]), (15, [(1446, 1416, 1, 0)]), (17, [(1446, 1417, 1, 0)]), (17, [(1446, 1418, 1, 0)]), (16, [(1446, 1419, 1, 0)]), (15, [(1446, 1420, 1, 0)]), (16, [(1446, 1421, 1, 0)]), (16, [(1446, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 95 72 [(16, [(1446, 1423, 1, 0)]), (18, [(1446, 1424, 1, 0)]), (15, [(1446, 1425, 1, 0)]), (16, [(1446, 1426, 1, 0)]), (15, [(1446, 1427, 1, 0)]), (15, [(1446, 1428, 1, 0)]), (17, [(1446, 1429, 1, 0)]), (16, [(1446, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 86
    · exact range_good (L := 6)
        (show chk 95 80 [(17, [(1446, 1431, 1, 0)]), (18, [(1446, 1432, 1, 0)]), (16, [(1446, 1433, 1, 0)]), (16, [(1446, 1434, 1, 0)]), (14, [(1446, 1435, 1, 0)]), (14, [(1446, 1436, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 86 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
