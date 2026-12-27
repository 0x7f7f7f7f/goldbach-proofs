import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList25 : List Nat := [81]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK25 : ∀ t ∈ rowList25, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 81 at hy
    change 2 ≤ 81*81+y*y at hL
    change 81*81+y*y ≤ 16383 at hU
    change Good 7 81 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 81 0 [(16, [(1432, 1351, 1, 0)]), (15, [(1432, 1352, 1, 0)]), (16, [(1432, 1353, 1, 0)]), (15, [(1432, 1354, 1, 0)]), (15, [(1432, 1355, 1, 0)]), (16, [(1432, 1356, 1, 0)]), (18, [(1432, 1357, 1, 0)]), (18, [(1432, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 81 8 [(16, [(1432, 1359, 1, 0)]), (16, [(1432, 1360, 1, 0)]), (17, [(1432, 1361, 1, 0)]), (16, [(1432, 1362, 1, 0)]), (18, [(1432, 1363, 1, 0)]), (15, [(1432, 1364, 1, 0)]), (15, [(1432, 1365, 1, 0)]), (16, [(1432, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 81 16 [(15, [(1432, 1367, 1, 0)]), (14, [(1432, 1368, 1, 0)]), (16, [(1432, 1369, 1, 0)]), (15, [(1432, 1370, 1, 0)]), (15, [(1432, 1371, 1, 0)]), (16, [(1432, 1372, 1, 0)]), (19, [(1432, 1373, 1, 0)]), (15, [(1432, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 81 24 [(15, [(1432, 1375, 1, 0)]), (15, [(1432, 1376, 1, 0)]), (17, [(1432, 1377, 1, 0)]), (15, [(1432, 1378, 1, 0)]), (16, [(1432, 1379, 1, 0)]), (16, [(1432, 1380, 1, 0)]), (17, [(1432, 1381, 1, 0)]), (16, [(1432, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 81 32 [(17, [(1432, 1383, 1, 0)]), (15, [(1432, 1384, 1, 0)]), (17, [(1432, 1385, 1, 0)]), (15, [(1432, 1386, 1, 0)]), (16, [(1432, 1387, 1, 0)]), (16, [(1432, 1388, 1, 0)]), (18, [(1432, 1389, 1, 0)]), (15, [(1432, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 81 40 [(17, [(1432, 1391, 1, 0)]), (16, [(1432, 1392, 1, 0)]), (15, [(1432, 1393, 1, 0)]), (16, [(1432, 1394, 1, 0)]), (16, [(1432, 1395, 1, 0)]), (17, [(1432, 1396, 1, 0)]), (14, [(1432, 1397, 1, 0)]), (17, [(1432, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 81 48 [(16, [(1432, 1399, 1, 0)]), (17, [(1432, 1400, 1, 0)]), (14, [(1432, 1401, 1, 0)]), (16, [(1432, 1402, 1, 0)]), (17, [(1432, 1403, 1, 0)]), (15, [(1432, 1404, 1, 0)]), (17, [(1432, 1405, 1, 0)]), (15, [(1432, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 81 56 [(16, [(1432, 1407, 1, 0)]), (17, [(1432, 1408, 1, 0)]), (16, [(1432, 1409, 1, 0)]), (15, [(1432, 1410, 1, 0)]), (15, [(1432, 1411, 1, 0)]), (16, [(1432, 1412, 1, 0)]), (17, [(1432, 1413, 1, 0)]), (15, [(1432, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 81 64 [(16, [(1432, 1415, 1, 0)]), (16, [(1432, 1416, 1, 0)]), (20, [(1432, 1417, 1, 0)]), (16, [(1432, 1418, 1, 0)]), (18, [(1432, 1419, 1, 0)]), (15, [(1432, 1420, 1, 0)]), (15, [(1432, 1421, 1, 0)]), (15, [(1432, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 81 72 [(14, [(1432, 1423, 1, 0)]), (20, [(1432, 1424, 1, 0)]), (17, [(1432, 1425, 1, 0)]), (16, [(1432, 1426, 1, 0)]), (15, [(1432, 1427, 1, 0)]), (17, [(1432, 1428, 1, 0)]), (15, [(1432, 1429, 1, 0)]), (15, [(1432, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 82
    · exact range_good (L := 2)
        (show chk 81 80 [(16, [(1432, 1431, 1, 0)]), (16, [(1432, 1432, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
