import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList35 : List Nat := [91]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK35 : ∀ t ∈ rowList35, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 91 at hy
    change 2 ≤ 91*91+y*y at hL
    change 91*91+y*y ≤ 16383 at hU
    change Good 7 91 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 91 0 [(17, [(1442, 1351, 1, 0)]), (16, [(1442, 1352, 1, 0)]), (17, [(1442, 1353, 1, 0)]), (14, [(1442, 1354, 1, 0)]), (15, [(1442, 1355, 1, 0)]), (17, [(1442, 1356, 1, 0)]), (17, [(1442, 1357, 1, 0)]), (15, [(1442, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 91 8 [(15, [(1442, 1359, 1, 0)]), (17, [(1442, 1360, 1, 0)]), (15, [(1442, 1361, 1, 0)]), (15, [(1442, 1362, 1, 0)]), (17, [(1442, 1363, 1, 0)]), (16, [(1442, 1364, 1, 0)]), (16, [(1442, 1365, 1, 0)]), (15, [(1442, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 91 16 [(17, [(1442, 1367, 1, 0)]), (16, [(1442, 1368, 1, 0)]), (17, [(1442, 1369, 1, 0)]), (16, [(1442, 1370, 1, 0)]), (15, [(1442, 1371, 1, 0)]), (16, [(1442, 1372, 1, 0)]), (19, [(1442, 1373, 1, 0)]), (15, [(1442, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 91 24 [(16, [(1442, 1375, 1, 0)]), (15, [(1442, 1376, 1, 0)]), (15, [(1442, 1377, 1, 0)]), (15, [(1442, 1378, 1, 0)]), (16, [(1442, 1379, 1, 0)]), (15, [(1442, 1380, 1, 0)]), (17, [(1442, 1381, 1, 0)]), (18, [(1442, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 91 32 [(16, [(1442, 1383, 1, 0)]), (15, [(1442, 1384, 1, 0)]), (15, [(1442, 1385, 1, 0)]), (15, [(1442, 1386, 1, 0)]), (16, [(1442, 1387, 1, 0)]), (15, [(1442, 1388, 1, 0)]), (15, [(1442, 1389, 1, 0)]), (16, [(1442, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 91 40 [(17, [(1442, 1391, 1, 0)]), (18, [(1442, 1392, 1, 0)]), (16, [(1442, 1393, 1, 0)]), (19, [(1442, 1394, 1, 0)]), (16, [(1442, 1395, 1, 0)]), (16, [(1442, 1396, 1, 0)]), (16, [(1442, 1397, 1, 0)]), (15, [(1442, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 91 48 [(15, [(1442, 1399, 1, 0)]), (17, [(1442, 1400, 1, 0)]), (15, [(1442, 1401, 1, 0)]), (14, [(1442, 1402, 1, 0)]), (17, [(1442, 1403, 1, 0)]), (19, [(1442, 1404, 1, 0)]), (16, [(1442, 1405, 1, 0)]), (16, [(1442, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 91 56 [(16, [(1442, 1407, 1, 0)]), (18, [(1442, 1408, 1, 0)]), (16, [(1442, 1409, 1, 0)]), (18, [(1442, 1410, 1, 0)]), (18, [(1442, 1411, 1, 0)]), (15, [(1442, 1412, 1, 0)]), (17, [(1442, 1413, 1, 0)]), (15, [(1442, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 91 64 [(16, [(1442, 1415, 1, 0)]), (19, [(1442, 1416, 1, 0)]), (16, [(1442, 1417, 1, 0)]), (19, [(1442, 1418, 1, 0)]), (16, [(1442, 1419, 1, 0)]), (15, [(1442, 1420, 1, 0)]), (15, [(1442, 1421, 1, 0)]), (15, [(1442, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 91 72 [(15, [(1442, 1423, 1, 0)]), (15, [(1442, 1424, 1, 0)]), (14, [(1442, 1425, 1, 0)]), (16, [(1442, 1426, 1, 0)]), (16, [(1442, 1427, 1, 0)]), (16, [(1442, 1428, 1, 0)]), (17, [(1442, 1429, 1, 0)]), (17, [(1442, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 88
    · exact range_good (L := 8)
        (show chk 91 80 [(15, [(1442, 1431, 1, 0)]), (16, [(1442, 1432, 1, 0)]), (16, [(1442, 1433, 1, 0)]), (18, [(1442, 1434, 1, 0)]), (15, [(1442, 1435, 1, 0)]), (16, [(1442, 1436, 1, 0)]), (15, [(1442, 1437, 1, 0)]), (16, [(1442, 1438, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 91
    · exact range_good (L := 3)
        (show chk 91 88 [(17, [(1442, 1439, 1, 0)]), (16, [(1442, 1440, 1, 0)]), (16, [(1442, 1441, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 91 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
