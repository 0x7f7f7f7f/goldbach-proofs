import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList33 : List Nat := [89]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK33 : ∀ t ∈ rowList33, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 89 at hy
    change 2 ≤ 89*89+y*y at hL
    change 89*89+y*y ≤ 16383 at hU
    change Good 7 89 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 89 0 [(17, [(1440, 1351, 1, 0)]), (16, [(1440, 1352, 1, 0)]), (16, [(1440, 1353, 1, 0)]), (16, [(1440, 1354, 1, 0)]), (15, [(1440, 1355, 1, 0)]), (18, [(1440, 1356, 1, 0)]), (16, [(1440, 1357, 1, 0)]), (15, [(1440, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 89 8 [(16, [(1440, 1359, 1, 0)]), (15, [(1440, 1360, 1, 0)]), (17, [(1440, 1361, 1, 0)]), (18, [(1440, 1362, 1, 0)]), (16, [(1440, 1363, 1, 0)]), (15, [(1440, 1364, 1, 0)]), (16, [(1440, 1365, 1, 0)]), (16, [(1440, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 89 16 [(15, [(1440, 1367, 1, 0)]), (16, [(1440, 1368, 1, 0)]), (17, [(1440, 1369, 1, 0)]), (15, [(1440, 1370, 1, 0)]), (16, [(1440, 1371, 1, 0)]), (16, [(1440, 1372, 1, 0)]), (15, [(1440, 1373, 1, 0)]), (15, [(1440, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 89 24 [(16, [(1440, 1375, 1, 0)]), (16, [(1440, 1376, 1, 0)]), (16, [(1440, 1377, 1, 0)]), (14, [(1440, 1378, 1, 0)]), (19, [(1440, 1379, 1, 0)]), (14, [(1440, 1380, 1, 0)]), (16, [(1440, 1381, 1, 0)]), (16, [(1440, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 89 32 [(15, [(1440, 1383, 1, 0)]), (16, [(1440, 1384, 1, 0)]), (15, [(1440, 1385, 1, 0)]), (17, [(1440, 1386, 1, 0)]), (15, [(1440, 1387, 1, 0)]), (17, [(1440, 1388, 1, 0)]), (17, [(1440, 1389, 1, 0)]), (16, [(1440, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 89 40 [(16, [(1440, 1391, 1, 0)]), (15, [(1440, 1392, 1, 0)]), (15, [(1440, 1393, 1, 0)]), (17, [(1440, 1394, 1, 0)]), (17, [(1440, 1395, 1, 0)]), (14, [(1440, 1396, 1, 0)]), (16, [(1440, 1397, 1, 0)]), (16, [(1440, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 89 48 [(17, [(1440, 1399, 1, 0)]), (15, [(1440, 1400, 1, 0)]), (16, [(1440, 1401, 1, 0)]), (16, [(1440, 1402, 1, 0)]), (16, [(1440, 1403, 1, 0)]), (16, [(1440, 1404, 1, 0)]), (17, [(1440, 1405, 1, 0)]), (15, [(1440, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 89 56 [(15, [(1440, 1407, 1, 0)]), (15, [(1440, 1408, 1, 0)]), (16, [(1440, 1409, 1, 0)]), (17, [(1440, 1410, 1, 0)]), (15, [(1440, 1411, 1, 0)]), (17, [(1440, 1412, 1, 0)]), (15, [(1440, 1413, 1, 0)]), (18, [(1440, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 89 64 [(16, [(1440, 1415, 1, 0)]), (18, [(1440, 1416, 1, 0)]), (15, [(1440, 1417, 1, 0)]), (17, [(1440, 1418, 1, 0)]), (17, [(1440, 1419, 1, 0)]), (16, [(1440, 1420, 1, 0)]), (14, [(1440, 1421, 1, 0)]), (15, [(1440, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 89 72 [(19, [(1440, 1423, 1, 0)]), (16, [(1440, 1424, 1, 0)]), (16, [(1440, 1425, 1, 0)]), (16, [(1440, 1426, 1, 0)]), (15, [(1440, 1427, 1, 0)]), (16, [(1440, 1428, 1, 0)]), (15, [(1440, 1429, 1, 0)]), (16, [(1440, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 88
    · exact range_good (L := 8)
        (show chk 89 80 [(18, [(1440, 1431, 1, 0)]), (18, [(1440, 1432, 1, 0)]), (15, [(1440, 1433, 1, 0)]), (17, [(1440, 1434, 1, 0)]), (15, [(1440, 1435, 1, 0)]), (16, [(1440, 1436, 1, 0)]), (16, [(1440, 1437, 1, 0)]), (16, [(1440, 1438, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 90
    · exact range_good (L := 2)
        (show chk 89 88 [(18, [(1440, 1439, 1, 0)]), (17, [(1440, 1440, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
