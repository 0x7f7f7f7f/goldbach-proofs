import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList37 : List Nat := [93]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK37 : ∀ t ∈ rowList37, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 93 at hy
    change 2 ≤ 93*93+y*y at hL
    change 93*93+y*y ≤ 16383 at hU
    change Good 7 93 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 93 0 [(16, [(1444, 1351, 1, 0)]), (15, [(1444, 1352, 1, 0)]), (17, [(1444, 1353, 1, 0)]), (15, [(1444, 1354, 1, 0)]), (15, [(1444, 1355, 1, 0)]), (17, [(1444, 1356, 1, 0)]), (15, [(1444, 1357, 1, 0)]), (15, [(1444, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 93 8 [(15, [(1444, 1359, 1, 0)]), (15, [(1444, 1360, 1, 0)]), (17, [(1444, 1361, 1, 0)]), (17, [(1444, 1362, 1, 0)]), (14, [(1444, 1363, 1, 0)]), (17, [(1444, 1364, 1, 0)]), (15, [(1444, 1365, 1, 0)]), (15, [(1444, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 93 16 [(17, [(1444, 1367, 1, 0)]), (15, [(1444, 1368, 1, 0)]), (15, [(1444, 1369, 1, 0)]), (15, [(1444, 1370, 1, 0)]), (15, [(1444, 1371, 1, 0)]), (15, [(1444, 1372, 1, 0)]), (17, [(1444, 1373, 1, 0)]), (15, [(1444, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 93 24 [(16, [(1444, 1375, 1, 0)]), (15, [(1444, 1376, 1, 0)]), (17, [(1444, 1377, 1, 0)]), (16, [(1444, 1378, 1, 0)]), (17, [(1444, 1379, 1, 0)]), (16, [(1444, 1380, 1, 0)]), (16, [(1444, 1381, 1, 0)]), (16, [(1444, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 93 32 [(16, [(1444, 1383, 1, 0)]), (16, [(1444, 1384, 1, 0)]), (16, [(1444, 1385, 1, 0)]), (19, [(1444, 1386, 1, 0)]), (15, [(1444, 1387, 1, 0)]), (16, [(1444, 1388, 1, 0)]), (15, [(1444, 1389, 1, 0)]), (15, [(1444, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 93 40 [(15, [(1444, 1391, 1, 0)]), (18, [(1444, 1392, 1, 0)]), (18, [(1444, 1393, 1, 0)]), (15, [(1444, 1394, 1, 0)]), (15, [(1444, 1395, 1, 0)]), (17, [(1444, 1396, 1, 0)]), (15, [(1444, 1397, 1, 0)]), (15, [(1444, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 93 48 [(18, [(1444, 1399, 1, 0)]), (16, [(1444, 1400, 1, 0)]), (15, [(1444, 1401, 1, 0)]), (15, [(1444, 1402, 1, 0)]), (15, [(1444, 1403, 1, 0)]), (17, [(1444, 1404, 1, 0)]), (17, [(1444, 1405, 1, 0)]), (15, [(1444, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 93 56 [(16, [(1444, 1407, 1, 0)]), (15, [(1444, 1408, 1, 0)]), (16, [(1444, 1409, 1, 0)]), (15, [(1444, 1410, 1, 0)]), (15, [(1444, 1411, 1, 0)]), (15, [(1444, 1412, 1, 0)]), (14, [(1444, 1413, 1, 0)]), (17, [(1444, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 93 64 [(15, [(1444, 1415, 1, 0)]), (17, [(1444, 1416, 1, 0)]), (18, [(1444, 1417, 1, 0)]), (15, [(1444, 1418, 1, 0)]), (17, [(1444, 1419, 1, 0)]), (14, [(1444, 1420, 1, 0)]), (15, [(1444, 1421, 1, 0)]), (18, [(1444, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 93 72 [(15, [(1444, 1423, 1, 0)]), (15, [(1444, 1424, 1, 0)]), (15, [(1444, 1425, 1, 0)]), (16, [(1444, 1426, 1, 0)]), (16, [(1444, 1427, 1, 0)]), (15, [(1444, 1428, 1, 0)]), (18, [(1444, 1429, 1, 0)]), (15, [(1444, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 88
    · exact range_good (L := 8)
        (show chk 93 80 [(15, [(1444, 1431, 1, 0)]), (16, [(1444, 1432, 1, 0)]), (15, [(1444, 1433, 1, 0)]), (16, [(1444, 1434, 1, 0)]), (15, [(1444, 1435, 1, 0)]), (16, [(1444, 1436, 1, 0)]), (16, [(1444, 1437, 1, 0)]), (16, [(1444, 1438, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 88 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
