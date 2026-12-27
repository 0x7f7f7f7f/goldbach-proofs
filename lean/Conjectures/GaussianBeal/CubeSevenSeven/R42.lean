import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList42 : List Nat := [98]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK42 : ∀ t ∈ rowList42, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 98 at hy
    change 2 ≤ 98*98+y*y at hL
    change 98*98+y*y ≤ 16383 at hU
    change Good 7 98 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 98 0 [(18, [(1449, 1351, 1, 0)]), (14, [(1449, 1352, 1, 0)]), (16, [(1449, 1353, 1, 0)]), (16, [(1449, 1354, 1, 0)]), (15, [(1449, 1355, 1, 0)]), (14, [(1449, 1356, 1, 0)]), (16, [(1449, 1357, 1, 0)]), (15, [(1449, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 98 8 [(15, [(1449, 1359, 1, 0)]), (16, [(1449, 1360, 1, 0)]), (16, [(1449, 1361, 1, 0)]), (15, [(1449, 1362, 1, 0)]), (16, [(1449, 1363, 1, 0)]), (16, [(1449, 1364, 1, 0)]), (16, [(1449, 1365, 1, 0)]), (17, [(1449, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 98 16 [(18, [(1449, 1367, 1, 0)]), (18, [(1449, 1368, 1, 0)]), (15, [(1449, 1369, 1, 0)]), (17, [(1449, 1370, 1, 0)]), (17, [(1449, 1371, 1, 0)]), (15, [(1449, 1372, 1, 0)]), (17, [(1449, 1373, 1, 0)]), (21, [(1449, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 98 24 [(16, [(1449, 1375, 1, 0)]), (14, [(1449, 1376, 1, 0)]), (15, [(1449, 1377, 1, 0)]), (17, [(1449, 1378, 1, 0)]), (15, [(1449, 1379, 1, 0)]), (16, [(1449, 1380, 1, 0)]), (16, [(1449, 1381, 1, 0)]), (15, [(1449, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 98 32 [(20, [(1449, 1383, 1, 0)]), (15, [(1449, 1384, 1, 0)]), (15, [(1449, 1385, 1, 0)]), (19, [(1449, 1386, 1, 0)]), (17, [(1449, 1387, 1, 0)]), (15, [(1449, 1388, 1, 0)]), (16, [(1449, 1389, 1, 0)]), (16, [(1449, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 98 40 [(16, [(1449, 1391, 1, 0)]), (17, [(1449, 1392, 1, 0)]), (18, [(1449, 1393, 1, 0)]), (18, [(1449, 1394, 1, 0)]), (16, [(1449, 1395, 1, 0)]), (16, [(1449, 1396, 1, 0)]), (18, [(1449, 1397, 1, 0)]), (16, [(1449, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 98 48 [(16, [(1449, 1399, 1, 0)]), (16, [(1449, 1400, 1, 0)]), (15, [(1449, 1401, 1, 0)]), (16, [(1449, 1402, 1, 0)]), (15, [(1449, 1403, 1, 0)]), (18, [(1449, 1404, 1, 0)]), (16, [(1449, 1405, 1, 0)]), (15, [(1449, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 98 56 [(16, [(1449, 1407, 1, 0)]), (14, [(1449, 1408, 1, 0)]), (15, [(1449, 1409, 1, 0)]), (19, [(1449, 1410, 1, 0)]), (17, [(1449, 1411, 1, 0)]), (14, [(1449, 1412, 1, 0)]), (15, [(1449, 1413, 1, 0)]), (17, [(1449, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 98 64 [(18, [(1449, 1415, 1, 0)]), (15, [(1449, 1416, 1, 0)]), (16, [(1449, 1417, 1, 0)]), (16, [(1449, 1418, 1, 0)]), (17, [(1449, 1419, 1, 0)]), (15, [(1449, 1420, 1, 0)]), (15, [(1449, 1421, 1, 0)]), (17, [(1449, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 98 72 [(16, [(1449, 1423, 1, 0)]), (16, [(1449, 1424, 1, 0)]), (16, [(1449, 1425, 1, 0)]), (17, [(1449, 1426, 1, 0)]), (16, [(1449, 1427, 1, 0)]), (16, [(1449, 1428, 1, 0)]), (17, [(1449, 1429, 1, 0)]), (15, [(1449, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 83
    · exact range_good (L := 3)
        (show chk 98 80 [(17, [(1449, 1431, 1, 0)]), (16, [(1449, 1432, 1, 0)]), (16, [(1449, 1433, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 83 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
