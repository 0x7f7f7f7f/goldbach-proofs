import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList38 : List Nat := [94]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK38 : ∀ t ∈ rowList38, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 94 at hy
    change 2 ≤ 94*94+y*y at hL
    change 94*94+y*y ≤ 16383 at hU
    change Good 7 94 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 94 0 [(19, [(1445, 1351, 1, 0)]), (15, [(1445, 1352, 1, 0)]), (15, [(1445, 1353, 1, 0)]), (16, [(1445, 1354, 1, 0)]), (16, [(1445, 1355, 1, 0)]), (15, [(1445, 1356, 1, 0)]), (17, [(1445, 1357, 1, 0)]), (18, [(1445, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 94 8 [(16, [(1445, 1359, 1, 0)]), (17, [(1445, 1360, 1, 0)]), (16, [(1445, 1361, 1, 0)]), (15, [(1445, 1362, 1, 0)]), (16, [(1445, 1363, 1, 0)]), (17, [(1445, 1364, 1, 0)]), (18, [(1445, 1365, 1, 0)]), (15, [(1445, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 94 16 [(19, [(1445, 1367, 1, 0)]), (15, [(1445, 1368, 1, 0)]), (15, [(1445, 1369, 1, 0)]), (20, [(1445, 1370, 1, 0)]), (19, [(1445, 1371, 1, 0)]), (15, [(1445, 1372, 1, 0)]), (17, [(1445, 1373, 1, 0)]), (15, [(1445, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 94 24 [(15, [(1445, 1375, 1, 0)]), (16, [(1445, 1376, 1, 0)]), (15, [(1445, 1377, 1, 0)]), (17, [(1445, 1378, 1, 0)]), (15, [(1445, 1379, 1, 0)]), (16, [(1445, 1380, 1, 0)]), (16, [(1445, 1381, 1, 0)]), (15, [(1445, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 94 32 [(16, [(1445, 1383, 1, 0)]), (16, [(1445, 1384, 1, 0)]), (17, [(1445, 1385, 1, 0)]), (15, [(1445, 1386, 1, 0)]), (14, [(1445, 1387, 1, 0)]), (16, [(1445, 1388, 1, 0)]), (15, [(1445, 1389, 1, 0)]), (17, [(1445, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 94 40 [(15, [(1445, 1391, 1, 0)]), (16, [(1445, 1392, 1, 0)]), (16, [(1445, 1393, 1, 0)]), (16, [(1445, 1394, 1, 0)]), (19, [(1445, 1395, 1, 0)]), (16, [(1445, 1396, 1, 0)]), (16, [(1445, 1397, 1, 0)]), (18, [(1445, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 94 48 [(16, [(1445, 1399, 1, 0)]), (17, [(1445, 1400, 1, 0)]), (15, [(1445, 1401, 1, 0)]), (19, [(1445, 1402, 1, 0)]), (17, [(1445, 1403, 1, 0)]), (19, [(1445, 1404, 1, 0)]), (15, [(1445, 1405, 1, 0)]), (16, [(1445, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 94 56 [(16, [(1445, 1407, 1, 0)]), (16, [(1445, 1408, 1, 0)]), (16, [(1445, 1409, 1, 0)]), (16, [(1445, 1410, 1, 0)]), (16, [(1445, 1411, 1, 0)]), (14, [(1445, 1412, 1, 0)]), (16, [(1445, 1413, 1, 0)]), (15, [(1445, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 94 64 [(17, [(1445, 1415, 1, 0)]), (16, [(1445, 1416, 1, 0)]), (16, [(1445, 1417, 1, 0)]), (15, [(1445, 1418, 1, 0)]), (15, [(1445, 1419, 1, 0)]), (15, [(1445, 1420, 1, 0)]), (16, [(1445, 1421, 1, 0)]), (17, [(1445, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 94 72 [(17, [(1445, 1423, 1, 0)]), (14, [(1445, 1424, 1, 0)]), (18, [(1445, 1425, 1, 0)]), (17, [(1445, 1426, 1, 0)]), (18, [(1445, 1427, 1, 0)]), (15, [(1445, 1428, 1, 0)]), (15, [(1445, 1429, 1, 0)]), (16, [(1445, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 87
    · exact range_good (L := 7)
        (show chk 94 80 [(16, [(1445, 1431, 1, 0)]), (15, [(1445, 1432, 1, 0)]), (16, [(1445, 1433, 1, 0)]), (16, [(1445, 1434, 1, 0)]), (15, [(1445, 1435, 1, 0)]), (16, [(1445, 1436, 1, 0)]), (15, [(1445, 1437, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 87 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
