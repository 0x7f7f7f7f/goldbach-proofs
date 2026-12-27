import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList52 : List Nat := [116, 117, 118]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK52 : ∀ t ∈ rowList52, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 116 at hy
    change 2 ≤ 116*116+y*y at hL
    change 116*116+y*y ≤ 16383 at hU
    change Good 7 116 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 116 0 [(15, [(1467, 1351, 1, 0)]), (16, [(1467, 1352, 1, 0)]), (15, [(1467, 1353, 1, 0)]), (21, [(1467, 1354, 1, 0)]), (15, [(1467, 1355, 1, 0)]), (14, [(1467, 1356, 1, 0)]), (17, [(1467, 1357, 1, 0)]), (16, [(1467, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 116 8 [(15, [(1467, 1359, 1, 0)]), (17, [(1467, 1360, 1, 0)]), (17, [(1467, 1361, 1, 0)]), (16, [(1467, 1362, 1, 0)]), (16, [(1467, 1363, 1, 0)]), (15, [(1467, 1364, 1, 0)]), (18, [(1467, 1365, 1, 0)]), (15, [(1467, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 116 16 [(15, [(1467, 1367, 1, 0)]), (15, [(1467, 1368, 1, 0)]), (16, [(1467, 1369, 1, 0)]), (17, [(1467, 1370, 1, 0)]), (16, [(1467, 1371, 1, 0)]), (17, [(1467, 1372, 1, 0)]), (16, [(1467, 1373, 1, 0)]), (15, [(1467, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 116 24 [(16, [(1467, 1375, 1, 0)]), (15, [(1467, 1376, 1, 0)]), (16, [(1467, 1377, 1, 0)]), (16, [(1467, 1378, 1, 0)]), (18, [(1467, 1379, 1, 0)]), (16, [(1467, 1380, 1, 0)]), (14, [(1467, 1381, 1, 0)]), (14, [(1467, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 116 32 [(15, [(1467, 1383, 1, 0)]), (16, [(1467, 1384, 1, 0)]), (16, [(1467, 1385, 1, 0)]), (15, [(1467, 1386, 1, 0)]), (17, [(1467, 1387, 1, 0)]), (15, [(1467, 1388, 1, 0)]), (17, [(1467, 1389, 1, 0)]), (16, [(1467, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 116 40 [(15, [(1467, 1391, 1, 0)]), (16, [(1467, 1392, 1, 0)]), (17, [(1467, 1393, 1, 0)]), (17, [(1467, 1394, 1, 0)]), (15, [(1467, 1395, 1, 0)]), (16, [(1467, 1396, 1, 0)]), (15, [(1467, 1397, 1, 0)]), (17, [(1467, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 55
    · exact range_good (L := 7)
        (show chk 116 48 [(18, [(1467, 1399, 1, 0)]), (15, [(1467, 1400, 1, 0)]), (16, [(1467, 1401, 1, 0)]), (16, [(1467, 1402, 1, 0)]), (17, [(1467, 1403, 1, 0)]), (15, [(1467, 1404, 1, 0)]), (16, [(1467, 1405, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 55 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 117 at hy
    change 2 ≤ 117*117+y*y at hL
    change 117*117+y*y ≤ 16383 at hU
    change Good 7 117 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 117 0 [(21, [(1468, 1351, 1, 0)]), (15, [(1468, 1352, 1, 0)]), (17, [(1468, 1353, 1, 0)]), (16, [(1468, 1354, 1, 0)]), (16, [(1468, 1355, 1, 0)]), (17, [(1468, 1356, 1, 0)]), (15, [(1468, 1357, 1, 0)]), (15, [(1468, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 117 8 [(17, [(1468, 1359, 1, 0)]), (16, [(1468, 1360, 1, 0)]), (15, [(1468, 1361, 1, 0)]), (15, [(1468, 1362, 1, 0)]), (14, [(1468, 1363, 1, 0)]), (16, [(1468, 1364, 1, 0)]), (18, [(1468, 1365, 1, 0)]), (16, [(1468, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 117 16 [(16, [(1468, 1367, 1, 0)]), (14, [(1468, 1368, 1, 0)]), (14, [(1468, 1369, 1, 0)]), (17, [(1468, 1370, 1, 0)]), (20, [(1468, 1371, 1, 0)]), (18, [(1468, 1372, 1, 0)]), (15, [(1468, 1373, 1, 0)]), (16, [(1468, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 117 24 [(17, [(1468, 1375, 1, 0)]), (17, [(1468, 1376, 1, 0)]), (15, [(1468, 1377, 1, 0)]), (15, [(1468, 1378, 1, 0)]), (15, [(1468, 1379, 1, 0)]), (16, [(1468, 1380, 1, 0)]), (15, [(1468, 1381, 1, 0)]), (16, [(1468, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 117 32 [(15, [(1468, 1383, 1, 0)]), (16, [(1468, 1384, 1, 0)]), (15, [(1468, 1385, 1, 0)]), (15, [(1468, 1386, 1, 0)]), (15, [(1468, 1387, 1, 0)]), (16, [(1468, 1388, 1, 0)]), (16, [(1468, 1389, 1, 0)]), (17, [(1468, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 117 40 [(17, [(1468, 1391, 1, 0)]), (19, [(1468, 1392, 1, 0)]), (15, [(1468, 1393, 1, 0)]), (17, [(1468, 1394, 1, 0)]), (16, [(1351, 1351, 0, 0), (1468, 1395, 1, 0)]), (15, [(1468, 1396, 1, 0)]), (16, [(1468, 1397, 1, 0)]), (16, [(1468, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 52
    · exact range_good (L := 4)
        (show chk 117 48 [(15, [(1468, 1399, 1, 0)]), (19, [(1468, 1400, 1, 0)]), (16, [(1468, 1401, 1, 0)]), (16, [(1468, 1402, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 52 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 118 at hy
    change 2 ≤ 118*118+y*y at hL
    change 118*118+y*y ≤ 16383 at hU
    change Good 7 118 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 118 0 [(17, [(1469, 1351, 1, 0)]), (15, [(1469, 1352, 1, 0)]), (15, [(1469, 1353, 1, 0)]), (16, [(1469, 1354, 1, 0)]), (16, [(1469, 1355, 1, 0)]), (17, [(1469, 1356, 1, 0)]), (15, [(1469, 1357, 1, 0)]), (15, [(1469, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 118 8 [(15, [(1469, 1359, 1, 0)]), (17, [(1469, 1360, 1, 0)]), (16, [(1469, 1361, 1, 0)]), (17, [(1469, 1362, 1, 0)]), (16, [(1469, 1363, 1, 0)]), (16, [(1469, 1364, 1, 0)]), (15, [(1469, 1365, 1, 0)]), (16, [(1469, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 118 16 [(16, [(1469, 1367, 1, 0)]), (14, [(1469, 1368, 1, 0)]), (15, [(1469, 1369, 1, 0)]), (15, [(1469, 1370, 1, 0)]), (15, [(1469, 1371, 1, 0)]), (15, [(1469, 1372, 1, 0)]), (17, [(1469, 1373, 1, 0)]), (17, [(1469, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 118 24 [(16, [(1469, 1375, 1, 0)]), (16, [(1469, 1376, 1, 0)]), (16, [(1469, 1377, 1, 0)]), (15, [(1469, 1378, 1, 0)]), (15, [(1469, 1379, 1, 0)]), (16, [(1469, 1380, 1, 0)]), (15, [(1469, 1381, 1, 0)]), (15, [(1469, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 118 32 [(15, [(1469, 1383, 1, 0)]), (15, [(1469, 1384, 1, 0)]), (18, [(1469, 1385, 1, 0)]), (16, [(1469, 1386, 1, 0)]), (16, [(1469, 1387, 1, 0)]), (15, [(1469, 1388, 1, 0)]), (15, [(1469, 1389, 1, 0)]), (16, [(1469, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 118 40 [(15, [(1469, 1391, 1, 0)]), (16, [(1469, 1392, 1, 0)]), (16, [(1469, 1393, 1, 0)]), (15, [(1469, 1394, 1, 0)]), (16, [(1469, 1395, 1, 0)]), (19, [(1469, 1396, 1, 0)]), (16, [(1469, 1397, 1, 0)]), (15, [(1469, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 50
    · exact range_good (L := 2)
        (show chk 118 48 [(15, [(1469, 1399, 1, 0)]), (16, [(1469, 1400, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 50 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
