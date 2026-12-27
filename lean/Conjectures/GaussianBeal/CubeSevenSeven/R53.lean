import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList53 : List Nat := [119, 120, 121]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK53 : ∀ t ∈ rowList53, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 119 at hy
    change 2 ≤ 119*119+y*y at hL
    change 119*119+y*y ≤ 16383 at hU
    change Good 7 119 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 119 0 [(17, [(1470, 1351, 1, 0)]), (15, [(1470, 1352, 1, 0)]), (16, [(1470, 1353, 1, 0)]), (16, [(1470, 1354, 1, 0)]), (14, [(1470, 1355, 1, 0)]), (17, [(1470, 1356, 1, 0)]), (16, [(1470, 1357, 1, 0)]), (15, [(1470, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 119 8 [(15, [(1470, 1359, 1, 0)]), (16, [(1470, 1360, 1, 0)]), (16, [(1470, 1361, 1, 0)]), (15, [(1470, 1362, 1, 0)]), (16, [(1470, 1363, 1, 0)]), (17, [(1470, 1364, 1, 0)]), (17, [(1470, 1365, 1, 0)]), (16, [(1470, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 119 16 [(16, [(1470, 1367, 1, 0)]), (15, [(1470, 1368, 1, 0)]), (16, [(1470, 1369, 1, 0)]), (15, [(1470, 1370, 1, 0)]), (15, [(1470, 1371, 1, 0)]), (16, [(1470, 1372, 1, 0)]), (15, [(1470, 1373, 1, 0)]), (15, [(1470, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 119 24 [(15, [(1470, 1375, 1, 0)]), (16, [(1470, 1376, 1, 0)]), (15, [(1470, 1377, 1, 0)]), (16, [(1470, 1378, 1, 0)]), (16, [(1470, 1379, 1, 0)]), (16, [(1470, 1380, 1, 0)]), (17, [(1470, 1381, 1, 0)]), (18, [(1470, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 119 32 [(15, [(1470, 1383, 1, 0)]), (15, [(1470, 1384, 1, 0)]), (16, [(1470, 1385, 1, 0)]), (17, [(1470, 1386, 1, 0)]), (14, [(1470, 1387, 1, 0)]), (15, [(1470, 1388, 1, 0)]), (16, [(1470, 1389, 1, 0)]), (18, [(1470, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 119 40 [(16, [(1470, 1391, 1, 0)]), (15, [(1470, 1392, 1, 0)]), (17, [(1470, 1393, 1, 0)]), (18, [(1470, 1394, 1, 0)]), (16, [(1470, 1395, 1, 0)]), (17, [(1470, 1396, 1, 0)]), (15, [(1470, 1397, 1, 0)]), (15, [(1470, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 48 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 120 at hy
    change 2 ≤ 120*120+y*y at hL
    change 120*120+y*y ≤ 16383 at hU
    change Good 7 120 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 120 0 [(15, [(1471, 1351, 1, 0)]), (18, [(1471, 1352, 1, 0)]), (15, [(1471, 1353, 1, 0)]), (19, [(1471, 1354, 1, 0)]), (15, [(1471, 1355, 1, 0)]), (15, [(1471, 1356, 1, 0)]), (15, [(1471, 1357, 1, 0)]), (15, [(1471, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 120 8 [(17, [(1471, 1359, 1, 0)]), (19, [(1471, 1360, 1, 0)]), (16, [(1471, 1361, 1, 0)]), (14, [(1471, 1362, 1, 0)]), (14, [(1471, 1363, 1, 0)]), (16, [(1471, 1364, 1, 0)]), (16, [(1471, 1365, 1, 0)]), (15, [(1471, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 120 16 [(16, [(1471, 1367, 1, 0)]), (17, [(1471, 1368, 1, 0)]), (14, [(1471, 1369, 1, 0)]), (15, [(1471, 1370, 1, 0)]), (15, [(1471, 1371, 1, 0)]), (14, [(1471, 1372, 1, 0)]), (15, [(1471, 1373, 1, 0)]), (15, [(1471, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 120 24 [(16, [(1471, 1375, 1, 0)]), (16, [(1471, 1376, 1, 0)]), (15, [(1471, 1377, 1, 0)]), (16, [(1471, 1378, 1, 0)]), (16, [(1471, 1379, 1, 0)]), (15, [(1471, 1380, 1, 0)]), (17, [(1471, 1381, 1, 0)]), (16, [(1471, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 120 32 [(16, [(1471, 1383, 1, 0)]), (16, [(1471, 1384, 1, 0)]), (17, [(1471, 1385, 1, 0)]), (16, [(1471, 1386, 1, 0)]), (17, [(1471, 1387, 1, 0)]), (16, [(1471, 1388, 1, 0)]), (15, [(1471, 1389, 1, 0)]), (17, [(1471, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 45
    · exact range_good (L := 5)
        (show chk 120 40 [(17, [(1471, 1391, 1, 0)]), (16, [(1471, 1392, 1, 0)]), (16, [(1471, 1393, 1, 0)]), (16, [(1471, 1394, 1, 0)]), (16, [(1471, 1395, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 45 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega
  · intro y hy hL hU
    change y ≤ 121 at hy
    change 2 ≤ 121*121+y*y at hL
    change 121*121+y*y ≤ 16383 at hU
    change Good 7 121 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 121 0 [(16, [(1472, 1351, 1, 0)]), (15, [(1472, 1352, 1, 0)]), (14, [(1472, 1353, 1, 0)]), (16, [(1472, 1354, 1, 0)]), (15, [(1472, 1355, 1, 0)]), (16, [(1472, 1356, 1, 0)]), (14, [(1472, 1357, 1, 0)]), (17, [(1472, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 121 8 [(17, [(1472, 1359, 1, 0)]), (18, [(1472, 1360, 1, 0)]), (16, [(1472, 1361, 1, 0)]), (17, [(1472, 1362, 1, 0)]), (15, [(1472, 1363, 1, 0)]), (16, [(1472, 1364, 1, 0)]), (15, [(1472, 1365, 1, 0)]), (15, [(1472, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 121 16 [(16, [(1472, 1367, 1, 0)]), (17, [(1472, 1368, 1, 0)]), (16, [(1472, 1369, 1, 0)]), (16, [(1472, 1370, 1, 0)]), (15, [(1472, 1371, 1, 0)]), (21, [(1472, 1372, 1, 0)]), (15, [(1472, 1373, 1, 0)]), (15, [(1472, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 121 24 [(16, [(1472, 1375, 1, 0)]), (16, [(1472, 1376, 1, 0)]), (16, [(1472, 1377, 1, 0)]), (14, [(1472, 1378, 1, 0)]), (16, [(1472, 1379, 1, 0)]), (18, [(1472, 1380, 1, 0)]), (16, [(1472, 1381, 1, 0)]), (15, [(1472, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 121 32 [(16, [(1472, 1383, 1, 0)]), (17, [(1472, 1384, 1, 0)]), (18, [(1472, 1385, 1, 0)]), (16, [(1472, 1386, 1, 0)]), (16, [(1472, 1387, 1, 0)]), (17, [(1472, 1388, 1, 0)]), (15, [(1472, 1389, 1, 0)]), (18, [(1472, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 42
    · exact range_good (L := 2)
        (show chk 121 40 [(16, [(1472, 1391, 1, 0)]), (15, [(1472, 1392, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 42 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
