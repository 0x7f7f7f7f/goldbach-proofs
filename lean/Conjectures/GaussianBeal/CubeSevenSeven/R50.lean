import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList50 : List Nat := [112, 113]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK50 : ∀ t ∈ rowList50, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 112 at hy
    change 2 ≤ 112*112+y*y at hL
    change 112*112+y*y ≤ 16383 at hU
    change Good 7 112 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 112 0 [(16, [(1463, 1351, 1, 0)]), (14, [(1463, 1352, 1, 0)]), (15, [(1463, 1353, 1, 0)]), (16, [(1463, 1354, 1, 0)]), (14, [(1463, 1355, 1, 0)]), (19, [(1463, 1356, 1, 0)]), (18, [(1463, 1357, 1, 0)]), (14, [(1463, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 112 8 [(15, [(1463, 1359, 1, 0)]), (15, [(1463, 1360, 1, 0)]), (15, [(1463, 1361, 1, 0)]), (18, [(1463, 1362, 1, 0)]), (15, [(1463, 1363, 1, 0)]), (16, [(1463, 1364, 1, 0)]), (16, [(1463, 1365, 1, 0)]), (14, [(1478, 1254, 1, -1), (1463, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 112 16 [(15, [(1463, 1367, 1, 0)]), (14, [(1463, 1368, 1, 0)]), (15, [(1463, 1369, 1, 0)]), (16, [(1463, 1370, 1, 0)]), (15, [(1463, 1371, 1, 0)]), (15, [(1463, 1372, 1, 0)]), (15, [(1463, 1373, 1, 0)]), (16, [(1463, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 112 24 [(15, [(1463, 1375, 1, 0)]), (16, [(1463, 1376, 1, 0)]), (16, [(1463, 1377, 1, 0)]), (14, [(1463, 1378, 1, 0)]), (16, [(1463, 1379, 1, 0)]), (16, [(1463, 1380, 1, 0)]), (15, [(1463, 1381, 1, 0)]), (15, [(1463, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 112 32 [(16, [(1463, 1383, 1, 0)]), (15, [(1463, 1384, 1, 0)]), (14, [(1463, 1385, 1, 0)]), (15, [(1463, 1386, 1, 0)]), (17, [(1463, 1387, 1, 0)]), (16, [(1463, 1388, 1, 0)]), (15, [(1463, 1389, 1, 0)]), (14, [(1463, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 112 40 [(18, [(1463, 1391, 1, 0)]), (17, [(1463, 1392, 1, 0)]), (15, [(1463, 1393, 1, 0)]), (15, [(1463, 1394, 1, 0)]), (20, [(1463, 1395, 1, 0)]), (15, [(1463, 1396, 1, 0)]), (15, [(1463, 1397, 1, 0)]), (15, [(1463, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 112 48 [(19, [(1463, 1399, 1, 0)]), (17, [(1463, 1400, 1, 0)]), (16, [(1463, 1401, 1, 0)]), (15, [(1463, 1402, 1, 0)]), (17, [(1463, 1403, 1, 0)]), (16, [(1463, 1404, 1, 0)]), (16, [(1463, 1405, 1, 0)]), (15, [(1463, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 62
    · exact range_good (L := 6)
        (show chk 112 56 [(16, [(1463, 1407, 1, 0)]), (16, [(1463, 1408, 1, 0)]), (18, [(1463, 1409, 1, 0)]), (15, [(1463, 1410, 1, 0)]), (16, [(1463, 1411, 1, 0)]), (16, [(1463, 1412, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 62 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 113 at hy
    change 2 ≤ 113*113+y*y at hL
    change 113*113+y*y ≤ 16383 at hU
    change Good 7 113 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 113 0 [(14, [(1464, 1351, 1, 0)]), (17, [(1464, 1352, 1, 0)]), (15, [(1464, 1353, 1, 0)]), (20, [(1464, 1354, 1, 0)]), (15, [(1464, 1355, 1, 0)]), (18, [(1464, 1356, 1, 0)]), (17, [(1464, 1357, 1, 0)]), (16, [(1464, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 113 8 [(16, [(1464, 1359, 1, 0)]), (15, [(1464, 1360, 1, 0)]), (15, [(1464, 1361, 1, 0)]), (16, [(1464, 1362, 1, 0)]), (16, [(1464, 1363, 1, 0)]), (18, [(1464, 1364, 1, 0)]), (16, [(1464, 1365, 1, 0)]), (16, [(1464, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 113 16 [(16, [(1464, 1367, 1, 0)]), (15, [(1464, 1368, 1, 0)]), (16, [(1464, 1369, 1, 0)]), (15, [(1464, 1370, 1, 0)]), (16, [(1464, 1371, 1, 0)]), (15, [(1464, 1372, 1, 0)]), (17, [(1464, 1373, 1, 0)]), (14, [(1464, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 113 24 [(16, [(1464, 1375, 1, 0)]), (16, [(1464, 1376, 1, 0)]), (15, [(1464, 1377, 1, 0)]), (15, [(1464, 1378, 1, 0)]), (18, [(1464, 1379, 1, 0)]), (15, [(1464, 1380, 1, 0)]), (16, [(1464, 1381, 1, 0)]), (15, [(1464, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 113 32 [(16, [(1464, 1383, 1, 0)]), (15, [(1464, 1384, 1, 0)]), (17, [(1464, 1385, 1, 0)]), (16, [(1464, 1386, 1, 0)]), (15, [(1464, 1387, 1, 0)]), (15, [(1464, 1388, 1, 0)]), (15, [(1464, 1389, 1, 0)]), (15, [(1464, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 113 40 [(17, [(1464, 1391, 1, 0)]), (16, [(1464, 1392, 1, 0)]), (16, [(1464, 1393, 1, 0)]), (15, [(1464, 1394, 1, 0)]), (15, [(1464, 1395, 1, 0)]), (16, [(1464, 1396, 1, 0)]), (16, [(1464, 1397, 1, 0)]), (16, [(1464, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 113 48 [(15, [(1464, 1399, 1, 0)]), (18, [(1464, 1400, 1, 0)]), (16, [(1464, 1401, 1, 0)]), (15, [(1464, 1402, 1, 0)]), (15, [(1464, 1403, 1, 0)]), (14, [(1464, 1404, 1, 0)]), (16, [(1464, 1405, 1, 0)]), (17, [(1464, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 61
    · exact range_good (L := 5)
        (show chk 113 56 [(16, [(1464, 1407, 1, 0)]), (16, [(1464, 1408, 1, 0)]), (15, [(1464, 1409, 1, 0)]), (16, [(1464, 1410, 1, 0)]), (14, [(1464, 1411, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 61 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
