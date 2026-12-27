import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList27 : List Nat := [83]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK27 : ∀ t ∈ rowList27, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 83 at hy
    change 2 ≤ 83*83+y*y at hL
    change 83*83+y*y ≤ 16383 at hU
    change Good 7 83 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 83 0 [(16, [(1434, 1351, 1, 0)]), (16, [(1434, 1352, 1, 0)]), (16, [(1434, 1353, 1, 0)]), (18, [(1434, 1354, 1, 0)]), (16, [(1434, 1355, 1, 0)]), (20, [(1434, 1356, 1, 0)]), (15, [(1434, 1357, 1, 0)]), (17, [(1434, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 83 8 [(15, [(1434, 1359, 1, 0)]), (17, [(1434, 1360, 1, 0)]), (15, [(1434, 1361, 1, 0)]), (15, [(1434, 1362, 1, 0)]), (17, [(1434, 1363, 1, 0)]), (14, [(1434, 1364, 1, 0)]), (18, [(1434, 1365, 1, 0)]), (16, [(1434, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 83 16 [(17, [(1434, 1367, 1, 0)]), (17, [(1434, 1368, 1, 0)]), (17, [(1434, 1369, 1, 0)]), (17, [(1434, 1370, 1, 0)]), (18, [(1434, 1371, 1, 0)]), (14, [(1434, 1372, 1, 0)]), (18, [(1434, 1373, 1, 0)]), (17, [(1434, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 83 24 [(15, [(1434, 1375, 1, 0)]), (15, [(1434, 1376, 1, 0)]), (17, [(1434, 1377, 1, 0)]), (16, [(1434, 1378, 1, 0)]), (18, [(1434, 1379, 1, 0)]), (17, [(1434, 1380, 1, 0)]), (17, [(1434, 1381, 1, 0)]), (16, [(1434, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 83 32 [(15, [(1434, 1383, 1, 0)]), (18, [(1434, 1384, 1, 0)]), (16, [(1434, 1385, 1, 0)]), (16, [(1434, 1386, 1, 0)]), (15, [(1434, 1387, 1, 0)]), (17, [(1434, 1388, 1, 0)]), (17, [(1434, 1389, 1, 0)]), (17, [(1434, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 83 40 [(15, [(1434, 1391, 1, 0)]), (15, [(1434, 1392, 1, 0)]), (15, [(1434, 1393, 1, 0)]), (16, [(1434, 1394, 1, 0)]), (15, [(1434, 1395, 1, 0)]), (15, [(1434, 1396, 1, 0)]), (16, [(1434, 1397, 1, 0)]), (16, [(1434, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 83 48 [(17, [(1434, 1399, 1, 0)]), (16, [(1434, 1400, 1, 0)]), (16, [(1434, 1401, 1, 0)]), (15, [(1434, 1402, 1, 0)]), (16, [(1434, 1403, 1, 0)]), (16, [(1434, 1404, 1, 0)]), (15, [(1434, 1405, 1, 0)]), (16, [(1434, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 83 56 [(14, [(1434, 1407, 1, 0)]), (17, [(1434, 1408, 1, 0)]), (17, [(1434, 1409, 1, 0)]), (17, [(1434, 1410, 1, 0)]), (16, [(1434, 1411, 1, 0)]), (14, [(1434, 1412, 1, 0)]), (15, [(1434, 1413, 1, 0)]), (15, [(1434, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 83 64 [(17, [(1434, 1415, 1, 0)]), (16, [(1434, 1416, 1, 0)]), (16, [(1434, 1417, 1, 0)]), (17, [(1434, 1418, 1, 0)]), (16, [(1434, 1419, 1, 0)]), (15, [(1434, 1420, 1, 0)]), (18, [(1434, 1421, 1, 0)]), (19, [(1434, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 83 72 [(16, [(1434, 1423, 1, 0)]), (18, [(1434, 1424, 1, 0)]), (15, [(1434, 1425, 1, 0)]), (16, [(1434, 1426, 1, 0)]), (15, [(1434, 1427, 1, 0)]), (15, [(1434, 1428, 1, 0)]), (15, [(1434, 1429, 1, 0)]), (17, [(1434, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 84
    · exact range_good (L := 4)
        (show chk 83 80 [(17, [(1434, 1431, 1, 0)]), (17, [(1434, 1432, 1, 0)]), (17, [(1434, 1433, 1, 0)]), (17, [(1434, 1434, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
