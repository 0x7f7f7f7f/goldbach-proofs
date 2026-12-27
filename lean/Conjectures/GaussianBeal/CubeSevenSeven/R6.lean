import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList6 : List Nat := [41, 42, 43]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK6 : ∀ t ∈ rowList6, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 41 at hy
    change 2 ≤ 41*41+y*y at hL
    change 41*41+y*y ≤ 16383 at hU
    change Good 7 41 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 41 0 [(17, [(1392, 1351, 1, 0)]), (15, [(1392, 1352, 1, 0)]), (17, [(1392, 1353, 1, 0)]), (16, [(1392, 1354, 1, 0)]), (15, [(1392, 1355, 1, 0)]), (15, [(1392, 1356, 1, 0)]), (15, [(1392, 1357, 1, 0)]), (15, [(1392, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 41 8 [(15, [(1392, 1359, 1, 0)]), (16, [(1392, 1360, 1, 0)]), (17, [(1392, 1361, 1, 0)]), (17, [(1392, 1362, 1, 0)]), (16, [(1392, 1363, 1, 0)]), (17, [(1392, 1364, 1, 0)]), (16, [(1392, 1365, 1, 0)]), (15, [(1392, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 41 16 [(16, [(1392, 1367, 1, 0)]), (17, [(1392, 1368, 1, 0)]), (19, [(1392, 1369, 1, 0)]), (16, [(1392, 1370, 1, 0)]), (15, [(1392, 1371, 1, 0)]), (15, [(1392, 1372, 1, 0)]), (16, [(1392, 1373, 1, 0)]), (16, [(1392, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 41 24 [(16, [(1392, 1375, 1, 0)]), (18, [(1392, 1376, 1, 0)]), (15, [(1392, 1377, 1, 0)]), (15, [(1392, 1378, 1, 0)]), (17, [(1392, 1379, 1, 0)]), (17, [(1392, 1380, 1, 0)]), (18, [(1392, 1381, 1, 0)]), (17, [(1392, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 41 32 [(16, [(1392, 1383, 1, 0)]), (18, [(1392, 1384, 1, 0)]), (17, [(1392, 1385, 1, 0)]), (18, [(1392, 1386, 1, 0)]), (16, [(1392, 1387, 1, 0)]), (15, [(1392, 1388, 1, 0)]), (17, [(1392, 1389, 1, 0)]), (17, [(1392, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 42
    · exact range_good (L := 2)
        (show chk 41 40 [(15, [(1392, 1391, 1, 0)]), (17, [(1392, 1392, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 42 at hy
    change 2 ≤ 42*42+y*y at hL
    change 42*42+y*y ≤ 16383 at hU
    change Good 7 42 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 42 0 [(16, [(1393, 1351, 1, 0)]), (15, [(1393, 1352, 1, 0)]), (16, [(1393, 1353, 1, 0)]), (18, [(1393, 1354, 1, 0)]), (16, [(1393, 1355, 1, 0)]), (15, [(1393, 1356, 1, 0)]), (17, [(1393, 1357, 1, 0)]), (15, [(1393, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 42 8 [(16, [(1393, 1359, 1, 0)]), (16, [(1393, 1360, 1, 0)]), (15, [(1393, 1361, 1, 0)]), (16, [(1393, 1362, 1, 0)]), (15, [(1393, 1363, 1, 0)]), (16, [(1393, 1364, 1, 0)]), (17, [(1393, 1365, 1, 0)]), (17, [(1393, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 42 16 [(16, [(1393, 1367, 1, 0)]), (16, [(1393, 1368, 1, 0)]), (17, [(1393, 1369, 1, 0)]), (16, [(1393, 1370, 1, 0)]), (17, [(1393, 1371, 1, 0)]), (15, [(1393, 1372, 1, 0)]), (16, [(1393, 1373, 1, 0)]), (15, [(1393, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 42 24 [(16, [(1393, 1375, 1, 0)]), (18, [(1393, 1376, 1, 0)]), (15, [(1393, 1377, 1, 0)]), (15, [(1393, 1378, 1, 0)]), (15, [(1393, 1379, 1, 0)]), (17, [(1393, 1380, 1, 0)]), (15, [(1393, 1381, 1, 0)]), (16, [(1393, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 42 32 [(15, [(1393, 1383, 1, 0)]), (16, [(1393, 1384, 1, 0)]), (18, [(1393, 1385, 1, 0)]), (16, [(1393, 1386, 1, 0)]), (16, [(1393, 1387, 1, 0)]), (15, [(1393, 1388, 1, 0)]), (15, [(1393, 1389, 1, 0)]), (17, [(1393, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 43
    · exact range_good (L := 3)
        (show chk 42 40 [(15, [(1393, 1391, 1, 0)]), (15, [(1393, 1392, 1, 0)]), (15, [(1393, 1393, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 43 at hy
    change 2 ≤ 43*43+y*y at hL
    change 43*43+y*y ≤ 16383 at hU
    change Good 7 43 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 43 0 [(18, [(1394, 1351, 1, 0)]), (18, [(1394, 1352, 1, 0)]), (16, [(1394, 1353, 1, 0)]), (16, [(1394, 1354, 1, 0)]), (16, [(1394, 1355, 1, 0)]), (17, [(1394, 1356, 1, 0)]), (15, [(1394, 1357, 1, 0)]), (15, [(1394, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 43 8 [(15, [(1394, 1359, 1, 0)]), (17, [(1394, 1360, 1, 0)]), (16, [(1394, 1361, 1, 0)]), (16, [(1394, 1362, 1, 0)]), (15, [(1394, 1363, 1, 0)]), (15, [(1394, 1364, 1, 0)]), (16, [(1394, 1365, 1, 0)]), (16, [(1394, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 43 16 [(18, [(1394, 1367, 1, 0)]), (15, [(1394, 1368, 1, 0)]), (16, [(1394, 1369, 1, 0)]), (16, [(1394, 1370, 1, 0)]), (15, [(1394, 1371, 1, 0)]), (14, [(1394, 1372, 1, 0)]), (16, [(1394, 1373, 1, 0)]), (16, [(1394, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 43 24 [(14, [(1394, 1375, 1, 0)]), (16, [(1394, 1376, 1, 0)]), (16, [(1394, 1377, 1, 0)]), (16, [(1394, 1378, 1, 0)]), (18, [(1394, 1379, 1, 0)]), (15, [(1394, 1380, 1, 0)]), (15, [(1394, 1381, 1, 0)]), (14, [(1394, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 43 32 [(15, [(1394, 1383, 1, 0)]), (18, [(1394, 1384, 1, 0)]), (17, [(1394, 1385, 1, 0)]), (15, [(1394, 1386, 1, 0)]), (16, [(1394, 1387, 1, 0)]), (16, [(1394, 1388, 1, 0)]), (16, [(1394, 1389, 1, 0)]), (16, [(1394, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 44
    · exact range_good (L := 4)
        (show chk 43 40 [(15, [(1394, 1391, 1, 0)]), (15, [(1394, 1392, 1, 0)]), (17, [(1394, 1393, 1, 0)]), (14, [(1394, 1394, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
