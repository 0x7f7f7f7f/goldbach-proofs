import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList40 : List Nat := [96]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK40 : ∀ t ∈ rowList40, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 96 at hy
    change 2 ≤ 96*96+y*y at hL
    change 96*96+y*y ≤ 16383 at hU
    change Good 7 96 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 96 0 [(16, [(1447, 1351, 1, 0)]), (15, [(1447, 1352, 1, 0)]), (15, [(1447, 1353, 1, 0)]), (16, [(1447, 1354, 1, 0)]), (17, [(1447, 1355, 1, 0)]), (17, [(1447, 1356, 1, 0)]), (16, [(1447, 1357, 1, 0)]), (18, [(1447, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 96 8 [(16, [(1447, 1359, 1, 0)]), (15, [(1447, 1360, 1, 0)]), (17, [(1447, 1361, 1, 0)]), (15, [(1447, 1362, 1, 0)]), (15, [(1447, 1363, 1, 0)]), (18, [(1447, 1364, 1, 0)]), (17, [(1447, 1365, 1, 0)]), (15, [(1447, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 96 16 [(17, [(1447, 1367, 1, 0)]), (14, [(1447, 1368, 1, 0)]), (14, [(1447, 1369, 1, 0)]), (15, [(1447, 1370, 1, 0)]), (16, [(1447, 1371, 1, 0)]), (17, [(1447, 1372, 1, 0)]), (15, [(1447, 1373, 1, 0)]), (15, [(1447, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 96 24 [(17, [(1447, 1375, 1, 0)]), (15, [(1447, 1376, 1, 0)]), (17, [(1447, 1377, 1, 0)]), (16, [(1447, 1378, 1, 0)]), (16, [(1447, 1379, 1, 0)]), (15, [(1447, 1380, 1, 0)]), (15, [(1447, 1381, 1, 0)]), (16, [(1447, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 96 32 [(15, [(1447, 1383, 1, 0)]), (16, [(1447, 1384, 1, 0)]), (16, [(1447, 1385, 1, 0)]), (15, [(1447, 1386, 1, 0)]), (19, [(1447, 1387, 1, 0)]), (15, [(1447, 1388, 1, 0)]), (18, [(1447, 1389, 1, 0)]), (16, [(1447, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 96 40 [(16, [(1447, 1391, 1, 0)]), (16, [(1447, 1392, 1, 0)]), (15, [(1447, 1393, 1, 0)]), (15, [(1447, 1394, 1, 0)]), (16, [(1447, 1395, 1, 0)]), (16, [(1447, 1396, 1, 0)]), (15, [(1447, 1397, 1, 0)]), (16, [(1447, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 96 48 [(17, [(1447, 1399, 1, 0)]), (17, [(1447, 1400, 1, 0)]), (16, [(1447, 1401, 1, 0)]), (17, [(1447, 1402, 1, 0)]), (16, [(1447, 1403, 1, 0)]), (15, [(1447, 1404, 1, 0)]), (16, [(1447, 1405, 1, 0)]), (15, [(1447, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 96 56 [(16, [(1447, 1407, 1, 0)]), (17, [(1447, 1408, 1, 0)]), (15, [(1447, 1409, 1, 0)]), (15, [(1447, 1410, 1, 0)]), (15, [(1447, 1411, 1, 0)]), (15, [(1447, 1412, 1, 0)]), (14, [(1447, 1413, 1, 0)]), (17, [(1447, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 96 64 [(15, [(1447, 1415, 1, 0)]), (15, [(1447, 1416, 1, 0)]), (15, [(1447, 1417, 1, 0)]), (18, [(1447, 1418, 1, 0)]), (15, [(1447, 1419, 1, 0)]), (15, [(1447, 1420, 1, 0)]), (18, [(1447, 1421, 1, 0)]), (19, [(1447, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 96 72 [(15, [(1447, 1423, 1, 0)]), (16, [(1447, 1424, 1, 0)]), (15, [(1447, 1425, 1, 0)]), (15, [(1447, 1426, 1, 0)]), (17, [(1447, 1427, 1, 0)]), (15, [(1447, 1428, 1, 0)]), (14, [(1447, 1429, 1, 0)]), (15, [(1447, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 85
    · exact range_good (L := 5)
        (show chk 96 80 [(15, [(1447, 1431, 1, 0)]), (15, [(1447, 1432, 1, 0)]), (15, [(1447, 1433, 1, 0)]), (16, [(1447, 1434, 1, 0)]), (16, [(1447, 1435, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 85 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
