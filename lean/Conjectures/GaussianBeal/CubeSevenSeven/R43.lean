import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList43 : List Nat := [99]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK43 : ∀ t ∈ rowList43, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 99 at hy
    change 2 ≤ 99*99+y*y at hL
    change 99*99+y*y ≤ 16383 at hU
    change Good 7 99 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 99 0 [(15, [(1450, 1351, 1, 0)]), (15, [(1450, 1352, 1, 0)]), (17, [(1450, 1353, 1, 0)]), (16, [(1450, 1354, 1, 0)]), (15, [(1450, 1355, 1, 0)]), (18, [(1252, 1346, -1, 0), (1450, 1356, 1, 0)]), (15, [(1450, 1357, 1, 0)]), (16, [(1450, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 99 8 [(18, [(1450, 1359, 1, 0)]), (16, [(1450, 1360, 1, 0)]), (17, [(1450, 1361, 1, 0)]), (15, [(1450, 1362, 1, 0)]), (14, [(1450, 1363, 1, 0)]), (17, [(1450, 1364, 1, 0)]), (23, [(1450, 1365, 1, 0)]), (16, [(1450, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 99 16 [(15, [(1450, 1367, 1, 0)]), (15, [(1450, 1368, 1, 0)]), (17, [(1450, 1369, 1, 0)]), (16, [(1450, 1370, 1, 0)]), (16, [(1450, 1371, 1, 0)]), (16, [(1450, 1372, 1, 0)]), (14, [(1450, 1373, 1, 0)]), (16, [(1450, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 99 24 [(17, [(1450, 1375, 1, 0)]), (15, [(1450, 1376, 1, 0)]), (16, [(1450, 1377, 1, 0)]), (16, [(1450, 1378, 1, 0)]), (15, [(1450, 1379, 1, 0)]), (14, [(1450, 1380, 1, 0)]), (14, [(1450, 1381, 1, 0)]), (15, [(1450, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 99 32 [(16, [(1450, 1383, 1, 0)]), (18, [(1450, 1384, 1, 0)]), (16, [(1450, 1385, 1, 0)]), (15, [(1450, 1386, 1, 0)]), (15, [(1450, 1387, 1, 0)]), (16, [(1450, 1388, 1, 0)]), (15, [(1450, 1389, 1, 0)]), (15, [(1450, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 99 40 [(15, [(1450, 1391, 1, 0)]), (15, [(1450, 1392, 1, 0)]), (17, [(1450, 1393, 1, 0)]), (16, [(1450, 1394, 1, 0)]), (17, [(1450, 1395, 1, 0)]), (16, [(1450, 1396, 1, 0)]), (16, [(1450, 1397, 1, 0)]), (14, [(1450, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 99 48 [(17, [(1450, 1399, 1, 0)]), (15, [(1450, 1400, 1, 0)]), (15, [(1450, 1401, 1, 0)]), (16, [(1450, 1402, 1, 0)]), (17, [(1450, 1403, 1, 0)]), (15, [(1450, 1404, 1, 0)]), (15, [(1450, 1405, 1, 0)]), (17, [(1450, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 99 56 [(16, [(1450, 1407, 1, 0)]), (15, [(1450, 1408, 1, 0)]), (16, [(1450, 1409, 1, 0)]), (15, [(1450, 1410, 1, 0)]), (17, [(1450, 1411, 1, 0)]), (15, [(1450, 1412, 1, 0)]), (15, [(1450, 1413, 1, 0)]), (15, [(1450, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 99 64 [(15, [(1450, 1415, 1, 0)]), (16, [(1450, 1416, 1, 0)]), (16, [(1450, 1417, 1, 0)]), (17, [(1450, 1418, 1, 0)]), (15, [(1450, 1419, 1, 0)]), (15, [(1450, 1420, 1, 0)]), (14, [(1450, 1421, 1, 0)]), (15, [(1450, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 99 72 [(16, [(1450, 1423, 1, 0)]), (15, [(1450, 1424, 1, 0)]), (17, [(1450, 1425, 1, 0)]), (16, [(1450, 1426, 1, 0)]), (15, [(1450, 1427, 1, 0)]), (15, [(1450, 1428, 1, 0)]), (15, [(1450, 1429, 1, 0)]), (16, [(1450, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 82
    · exact range_good (L := 2)
        (show chk 99 80 [(15, [(1450, 1431, 1, 0)]), (15, [(1450, 1432, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 82 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
