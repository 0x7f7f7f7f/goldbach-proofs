import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList26 : List Nat := [82]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK26 : ∀ t ∈ rowList26, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 82 at hy
    change 2 ≤ 82*82+y*y at hL
    change 82*82+y*y ≤ 16383 at hU
    change Good 7 82 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 82 0 [(16, [(1433, 1351, 1, 0)]), (17, [(1433, 1352, 1, 0)]), (15, [(1433, 1353, 1, 0)]), (14, [(1433, 1354, 1, 0)]), (16, [(1433, 1355, 1, 0)]), (16, [(1433, 1356, 1, 0)]), (14, [(1433, 1357, 1, 0)]), (16, [(1433, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 82 8 [(16, [(1433, 1359, 1, 0)]), (15, [(1433, 1360, 1, 0)]), (16, [(1433, 1361, 1, 0)]), (15, [(1433, 1362, 1, 0)]), (16, [(1433, 1363, 1, 0)]), (17, [(1433, 1364, 1, 0)]), (15, [(1433, 1365, 1, 0)]), (15, [(1433, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 82 16 [(17, [(1433, 1367, 1, 0)]), (14, [(1433, 1368, 1, 0)]), (15, [(1433, 1369, 1, 0)]), (16, [(1433, 1370, 1, 0)]), (18, [(1433, 1371, 1, 0)]), (16, [(1433, 1372, 1, 0)]), (16, [(1433, 1373, 1, 0)]), (18, [(1433, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 82 24 [(15, [(1433, 1375, 1, 0)]), (18, [(1433, 1376, 1, 0)]), (16, [(1433, 1377, 1, 0)]), (17, [(1433, 1378, 1, 0)]), (19, [(1433, 1379, 1, 0)]), (16, [(1433, 1380, 1, 0)]), (16, [(1433, 1381, 1, 0)]), (16, [(1433, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 82 32 [(15, [(1433, 1383, 1, 0)]), (15, [(1433, 1384, 1, 0)]), (17, [(1433, 1385, 1, 0)]), (18, [(1433, 1386, 1, 0)]), (16, [(1433, 1387, 1, 0)]), (16, [(1433, 1388, 1, 0)]), (16, [(1433, 1389, 1, 0)]), (15, [(1433, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 82 40 [(17, [(1433, 1391, 1, 0)]), (15, [(1433, 1392, 1, 0)]), (17, [(1433, 1393, 1, 0)]), (15, [(1433, 1394, 1, 0)]), (17, [(1433, 1395, 1, 0)]), (17, [(1433, 1396, 1, 0)]), (18, [(1433, 1397, 1, 0)]), (15, [(1433, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 82 48 [(17, [(1433, 1399, 1, 0)]), (16, [(1433, 1400, 1, 0)]), (17, [(1433, 1401, 1, 0)]), (15, [(1433, 1402, 1, 0)]), (16, [(1433, 1403, 1, 0)]), (16, [(1433, 1404, 1, 0)]), (17, [(1433, 1405, 1, 0)]), (16, [(1433, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 82 56 [(16, [(1433, 1407, 1, 0)]), (15, [(1433, 1408, 1, 0)]), (16, [(1433, 1409, 1, 0)]), (17, [(1433, 1410, 1, 0)]), (17, [(1433, 1411, 1, 0)]), (16, [(1433, 1412, 1, 0)]), (17, [(1433, 1413, 1, 0)]), (16, [(1433, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 82 64 [(16, [(1433, 1415, 1, 0)]), (14, [(1433, 1416, 1, 0)]), (18, [(1433, 1417, 1, 0)]), (15, [(1433, 1418, 1, 0)]), (16, [(1433, 1419, 1, 0)]), (15, [(1433, 1420, 1, 0)]), (15, [(1433, 1421, 1, 0)]), (15, [(1433, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 82 72 [(15, [(1433, 1423, 1, 0)]), (15, [(1433, 1424, 1, 0)]), (15, [(1433, 1425, 1, 0)]), (15, [(1433, 1426, 1, 0)]), (17, [(1433, 1427, 1, 0)]), (16, [(1433, 1428, 1, 0)]), (16, [(1433, 1429, 1, 0)]), (15, [(1433, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 83
    · exact range_good (L := 3)
        (show chk 82 80 [(16, [(1433, 1431, 1, 0)]), (15, [(1433, 1432, 1, 0)]), (17, [(1433, 1433, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
