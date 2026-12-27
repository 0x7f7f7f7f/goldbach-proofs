import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList41 : List Nat := [97]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK41 : ∀ t ∈ rowList41, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 97 at hy
    change 2 ≤ 97*97+y*y at hL
    change 97*97+y*y ≤ 16383 at hU
    change Good 7 97 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 97 0 [(15, [(1448, 1351, 1, 0)]), (16, [(1448, 1352, 1, 0)]), (17, [(1448, 1353, 1, 0)]), (16, [(1448, 1354, 1, 0)]), (17, [(1448, 1355, 1, 0)]), (15, [(1448, 1356, 1, 0)]), (17, [(1448, 1357, 1, 0)]), (15, [(1448, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 97 8 [(16, [(1448, 1359, 1, 0)]), (15, [(1448, 1360, 1, 0)]), (16, [(1448, 1361, 1, 0)]), (15, [(1448, 1362, 1, 0)]), (15, [(1448, 1363, 1, 0)]), (15, [(1448, 1364, 1, 0)]), (15, [(1448, 1365, 1, 0)]), (18, [(1448, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 97 16 [(17, [(1448, 1367, 1, 0)]), (15, [(1448, 1368, 1, 0)]), (17, [(1448, 1369, 1, 0)]), (17, [(1448, 1370, 1, 0)]), (15, [(1448, 1371, 1, 0)]), (18, [(1448, 1372, 1, 0)]), (18, [(1448, 1373, 1, 0)]), (16, [(1448, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 97 24 [(15, [(1448, 1375, 1, 0)]), (16, [(1448, 1376, 1, 0)]), (15, [(1448, 1377, 1, 0)]), (15, [(1448, 1378, 1, 0)]), (17, [(1448, 1379, 1, 0)]), (16, [(1448, 1380, 1, 0)]), (17, [(1448, 1381, 1, 0)]), (18, [(1448, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 97 32 [(14, [(1448, 1383, 1, 0)]), (16, [(1448, 1384, 1, 0)]), (17, [(1448, 1385, 1, 0)]), (17, [(1448, 1386, 1, 0)]), (14, [(1448, 1387, 1, 0)]), (17, [(1448, 1388, 1, 0)]), (20, [(1448, 1389, 1, 0)]), (15, [(1448, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 97 40 [(17, [(1448, 1391, 1, 0)]), (17, [(1448, 1392, 1, 0)]), (15, [(1448, 1393, 1, 0)]), (15, [(1448, 1394, 1, 0)]), (15, [(1448, 1395, 1, 0)]), (14, [(1448, 1396, 1, 0)]), (15, [(1448, 1397, 1, 0)]), (16, [(1448, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 97 48 [(15, [(1448, 1399, 1, 0)]), (16, [(1448, 1400, 1, 0)]), (16, [(1448, 1401, 1, 0)]), (15, [(1448, 1402, 1, 0)]), (15, [(1448, 1403, 1, 0)]), (16, [(1448, 1404, 1, 0)]), (17, [(1448, 1405, 1, 0)]), (16, [(1448, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 97 56 [(16, [(1448, 1407, 1, 0)]), (15, [(1448, 1408, 1, 0)]), (15, [(1448, 1409, 1, 0)]), (14, [(1448, 1410, 1, 0)]), (16, [(1448, 1411, 1, 0)]), (14, [(1448, 1412, 1, 0)]), (17, [(1448, 1413, 1, 0)]), (20, [(1448, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 97 64 [(15, [(1448, 1415, 1, 0)]), (15, [(1448, 1416, 1, 0)]), (15, [(1448, 1417, 1, 0)]), (16, [(1448, 1418, 1, 0)]), (17, [(1448, 1419, 1, 0)]), (16, [(1448, 1420, 1, 0)]), (18, [(1448, 1421, 1, 0)]), (16, [(1448, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 97 72 [(15, [(1448, 1423, 1, 0)]), (17, [(1448, 1424, 1, 0)]), (17, [(1448, 1425, 1, 0)]), (17, [(1448, 1426, 1, 0)]), (17, [(1448, 1427, 1, 0)]), (16, [(1448, 1428, 1, 0)]), (19, [(1448, 1429, 1, 0)]), (16, [(1448, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 84
    · exact range_good (L := 4)
        (show chk 97 80 [(16, [(1448, 1431, 1, 0)]), (16, [(1448, 1432, 1, 0)]), (16, [(1448, 1433, 1, 0)]), (15, [(1448, 1434, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 84 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
