import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList36 : List Nat := [92]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK36 : ∀ t ∈ rowList36, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 92 at hy
    change 2 ≤ 92*92+y*y at hL
    change 92*92+y*y ≤ 16383 at hU
    change Good 7 92 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 92 0 [(16, [(1443, 1351, 1, 0)]), (15, [(1443, 1352, 1, 0)]), (15, [(1443, 1353, 1, 0)]), (15, [(1443, 1354, 1, 0)]), (18, [(1443, 1355, 1, 0)]), (16, [(1443, 1356, 1, 0)]), (16, [(1443, 1357, 1, 0)]), (15, [(1443, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 92 8 [(15, [(1443, 1359, 1, 0)]), (19, [(1443, 1360, 1, 0)]), (16, [(1443, 1361, 1, 0)]), (19, [(1443, 1362, 1, 0)]), (17, [(1443, 1363, 1, 0)]), (14, [(1443, 1364, 1, 0)]), (16, [(1443, 1365, 1, 0)]), (16, [(1443, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 92 16 [(15, [(1443, 1367, 1, 0)]), (16, [(1443, 1368, 1, 0)]), (17, [(1369, 1259, 0, -1), (1443, 1369, 1, 0), (1333, 1443, 0, 1)]), (17, [(1443, 1370, 1, 0)]), (15, [(1443, 1371, 1, 0)]), (16, [(1443, 1372, 1, 0)]), (15, [(1443, 1373, 1, 0)]), (17, [(1443, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 92 24 [(15, [(1443, 1375, 1, 0)]), (17, [(1443, 1376, 1, 0)]), (15, [(1443, 1377, 1, 0)]), (16, [(1443, 1378, 1, 0)]), (16, [(1443, 1379, 1, 0)]), (16, [(1443, 1380, 1, 0)]), (15, [(1443, 1381, 1, 0)]), (15, [(1443, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 92 32 [(18, [(1443, 1383, 1, 0)]), (15, [(1443, 1384, 1, 0)]), (16, [(1443, 1385, 1, 0)]), (18, [(1443, 1386, 1, 0)]), (16, [(1443, 1387, 1, 0)]), (16, [(1443, 1388, 1, 0)]), (17, [(1443, 1389, 1, 0)]), (16, [(1443, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 92 40 [(16, [(1443, 1391, 1, 0)]), (18, [(1443, 1392, 1, 0)]), (15, [(1443, 1393, 1, 0)]), (14, [(1443, 1394, 1, 0)]), (16, [(1443, 1395, 1, 0)]), (15, [(1443, 1396, 1, 0)]), (15, [(1443, 1397, 1, 0)]), (16, [(1443, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 92 48 [(16, [(1443, 1399, 1, 0)]), (17, [(1443, 1400, 1, 0)]), (15, [(1443, 1401, 1, 0)]), (15, [(1443, 1402, 1, 0)]), (16, [(1443, 1403, 1, 0)]), (16, [(1443, 1404, 1, 0)]), (14, [(1443, 1405, 1, 0)]), (14, [(1443, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 92 56 [(15, [(1443, 1407, 1, 0)]), (16, [(1443, 1408, 1, 0)]), (14, [(1443, 1409, 1, 0)]), (15, [(1443, 1410, 1, 0)]), (15, [(1443, 1411, 1, 0)]), (18, [(1443, 1412, 1, 0)]), (16, [(1443, 1413, 1, 0)]), (16, [(1443, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 92 64 [(16, [(1443, 1415, 1, 0)]), (16, [(1443, 1416, 1, 0)]), (15, [(1443, 1417, 1, 0)]), (16, [(1443, 1418, 1, 0)]), (17, [(1443, 1419, 1, 0)]), (14, [(1443, 1420, 1, 0)]), (16, [(1443, 1421, 1, 0)]), (16, [(1443, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 92 72 [(15, [(1443, 1423, 1, 0)]), (16, [(1443, 1424, 1, 0)]), (15, [(1443, 1425, 1, 0)]), (15, [(1443, 1426, 1, 0)]), (16, [(1443, 1427, 1, 0)]), (16, [(1443, 1428, 1, 0)]), (15, [(1443, 1429, 1, 0)]), (15, [(1443, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 88
    · exact range_good (L := 8)
        (show chk 92 80 [(16, [(1443, 1431, 1, 0)]), (17, [(1443, 1432, 1, 0)]), (18, [(1443, 1433, 1, 0)]), (18, [(1443, 1434, 1, 0)]), (14, [(1443, 1435, 1, 0)]), (16, [(1443, 1436, 1, 0)]), (15, [(1443, 1437, 1, 0)]), (15, [(1443, 1438, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 89
    · exact range_good (L := 1)
        (show chk 92 88 [(15, [(1443, 1439, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 89 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
