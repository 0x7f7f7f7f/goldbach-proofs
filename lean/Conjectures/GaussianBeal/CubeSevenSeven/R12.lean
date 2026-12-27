import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList12 : List Nat := [57, 58]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK12 : ∀ t ∈ rowList12, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 57 at hy
    change 2 ≤ 57*57+y*y at hL
    change 57*57+y*y ≤ 16383 at hU
    change Good 7 57 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 57 0 [(17, [(1408, 1351, 1, 0)]), (15, [(1408, 1352, 1, 0)]), (16, [(1408, 1353, 1, 0)]), (16, [(1408, 1354, 1, 0)]), (16, [(1408, 1355, 1, 0)]), (16, [(1408, 1356, 1, 0)]), (16, [(1408, 1357, 1, 0)]), (16, [(1408, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 57 8 [(15, [(1408, 1359, 1, 0)]), (18, [(1408, 1360, 1, 0)]), (20, [(1408, 1361, 1, 0)]), (15, [(1408, 1362, 1, 0)]), (18, [(1408, 1363, 1, 0)]), (15, [(1408, 1364, 1, 0)]), (16, [(1408, 1365, 1, 0)]), (16, [(1408, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 57 16 [(15, [(1408, 1367, 1, 0)]), (15, [(1408, 1368, 1, 0)]), (16, [(1408, 1369, 1, 0)]), (17, [(1408, 1370, 1, 0)]), (15, [(1408, 1371, 1, 0)]), (16, [(1408, 1372, 1, 0)]), (15, [(1408, 1373, 1, 0)]), (15, [(1408, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 57 24 [(16, [(1408, 1375, 1, 0)]), (15, [(1408, 1376, 1, 0)]), (17, [(1408, 1377, 1, 0)]), (14, [(1408, 1378, 1, 0)]), (15, [(1408, 1379, 1, 0)]), (18, [(1408, 1380, 1, 0)]), (17, [(1408, 1381, 1, 0)]), (15, [(1408, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 57 32 [(16, [(1408, 1383, 1, 0)]), (15, [(1408, 1384, 1, 0)]), (16, [(1408, 1385, 1, 0)]), (15, [(1408, 1386, 1, 0)]), (16, [(1408, 1387, 1, 0)]), (15, [(1408, 1388, 1, 0)]), (16, [(1408, 1389, 1, 0)]), (16, [(1408, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 57 40 [(15, [(1408, 1391, 1, 0)]), (17, [(1408, 1392, 1, 0)]), (17, [(1408, 1393, 1, 0)]), (18, [(1408, 1394, 1, 0)]), (16, [(1408, 1395, 1, 0)]), (17, [(1408, 1396, 1, 0)]), (15, [(1408, 1397, 1, 0)]), (14, [(1408, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 57 48 [(14, [(1408, 1399, 1, 0)]), (16, [(1408, 1400, 1, 0)]), (15, [(1408, 1401, 1, 0)]), (17, [(1408, 1402, 1, 0)]), (19, [(1408, 1403, 1, 0)]), (16, [(1408, 1404, 1, 0)]), (17, [(1408, 1405, 1, 0)]), (16, [(1408, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 58
    · exact range_good (L := 2)
        (show chk 57 56 [(16, [(1408, 1407, 1, 0)]), (16, [(1408, 1408, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 58 at hy
    change 2 ≤ 58*58+y*y at hL
    change 58*58+y*y ≤ 16383 at hU
    change Good 7 58 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 58 0 [(17, [(1409, 1351, 1, 0)]), (16, [(1409, 1352, 1, 0)]), (20, [(1409, 1353, 1, 0)]), (16, [(1409, 1354, 1, 0)]), (17, [(1409, 1355, 1, 0)]), (19, [(1409, 1356, 1, 0)]), (16, [(1409, 1357, 1, 0)]), (16, [(1409, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 58 8 [(15, [(1409, 1359, 1, 0)]), (15, [(1409, 1360, 1, 0)]), (16, [(1409, 1361, 1, 0)]), (15, [(1409, 1362, 1, 0)]), (16, [(1409, 1363, 1, 0)]), (17, [(1409, 1364, 1, 0)]), (17, [(1409, 1365, 1, 0)]), (17, [(1409, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 58 16 [(15, [(1409, 1367, 1, 0)]), (19, [(1409, 1368, 1, 0)]), (16, [(1409, 1369, 1, 0)]), (14, [(1409, 1370, 1, 0)]), (15, [(1409, 1371, 1, 0)]), (16, [(1409, 1372, 1, 0)]), (16, [(1409, 1373, 1, 0)]), (16, [(1409, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 58 24 [(15, [(1409, 1375, 1, 0)]), (15, [(1409, 1376, 1, 0)]), (16, [(1409, 1377, 1, 0)]), (15, [(1409, 1378, 1, 0)]), (16, [(1409, 1379, 1, 0)]), (16, [(1409, 1380, 1, 0)]), (16, [(1409, 1381, 1, 0)]), (18, [(1409, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 58 32 [(15, [(1409, 1383, 1, 0)]), (17, [(1409, 1384, 1, 0)]), (15, [(1409, 1385, 1, 0)]), (16, [(1409, 1386, 1, 0)]), (17, [(1409, 1387, 1, 0)]), (14, [(1409, 1388, 1, 0)]), (15, [(1409, 1389, 1, 0)]), (20, [(1409, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 58 40 [(15, [(1409, 1391, 1, 0)]), (18, [(1409, 1392, 1, 0)]), (15, [(1409, 1393, 1, 0)]), (17, [(1409, 1394, 1, 0)]), (17, [(1409, 1395, 1, 0)]), (16, [(1409, 1396, 1, 0)]), (17, [(1409, 1397, 1, 0)]), (19, [(1409, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 58 48 [(16, [(1409, 1399, 1, 0)]), (16, [(1409, 1400, 1, 0)]), (15, [(1409, 1401, 1, 0)]), (18, [(1409, 1402, 1, 0)]), (16, [(1409, 1403, 1, 0)]), (17, [(1409, 1404, 1, 0)]), (17, [(1409, 1405, 1, 0)]), (15, [(1409, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 59
    · exact range_good (L := 3)
        (show chk 58 56 [(15, [(1409, 1407, 1, 0)]), (17, [(1409, 1408, 1, 0)]), (17, [(1409, 1409, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
