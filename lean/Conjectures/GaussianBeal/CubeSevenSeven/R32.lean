import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList32 : List Nat := [88]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK32 : ∀ t ∈ rowList32, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 88 at hy
    change 2 ≤ 88*88+y*y at hL
    change 88*88+y*y ≤ 16383 at hU
    change Good 7 88 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 88 0 [(15, [(1439, 1351, 1, 0)]), (15, [(1439, 1352, 1, 0)]), (17, [(1439, 1353, 1, 0)]), (15, [(1439, 1354, 1, 0)]), (17, [(1439, 1355, 1, 0)]), (14, [(1439, 1356, 1, 0)]), (17, [(1439, 1357, 1, 0)]), (16, [(1439, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 88 8 [(15, [(1439, 1359, 1, 0)]), (17, [(1439, 1360, 1, 0)]), (15, [(1439, 1361, 1, 0)]), (14, [(1439, 1362, 1, 0)]), (15, [(1439, 1363, 1, 0)]), (15, [(1439, 1364, 1, 0)]), (17, [(1439, 1365, 1, 0)]), (16, [(1439, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 88 16 [(17, [(1351, 1351, 0, 0), (1439, 1367, 1, 0)]), (16, [(1439, 1368, 1, 0)]), (17, [(1439, 1369, 1, 0)]), (16, [(1439, 1370, 1, 0)]), (16, [(1439, 1371, 1, 0)]), (18, [(1439, 1372, 1, 0)]), (16, [(1439, 1373, 1, 0)]), (16, [(1439, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 88 24 [(14, [(1439, 1375, 1, 0)]), (16, [(1439, 1376, 1, 0)]), (17, [(1439, 1377, 1, 0)]), (18, [(1439, 1378, 1, 0)]), (17, [(1439, 1379, 1, 0)]), (14, [(1439, 1380, 1, 0)]), (15, [(1439, 1381, 1, 0)]), (16, [(1439, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 88 32 [(15, [(1439, 1383, 1, 0)]), (17, [(1439, 1384, 1, 0)]), (17, [(1439, 1385, 1, 0)]), (16, [(1439, 1386, 1, 0)]), (16, [(1439, 1387, 1, 0)]), (17, [(1439, 1388, 1, 0)]), (15, [(1439, 1389, 1, 0)]), (19, [(1439, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 88 40 [(15, [(1439, 1391, 1, 0)]), (16, [(1439, 1392, 1, 0)]), (16, [(1439, 1393, 1, 0)]), (15, [(1439, 1394, 1, 0)]), (16, [(1439, 1395, 1, 0)]), (15, [(1439, 1396, 1, 0)]), (19, [(1439, 1397, 1, 0)]), (16, [(1439, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 88 48 [(16, [(1439, 1399, 1, 0)]), (15, [(1439, 1400, 1, 0)]), (14, [(1439, 1401, 1, 0)]), (15, [(1439, 1402, 1, 0)]), (15, [(1439, 1403, 1, 0)]), (15, [(1439, 1404, 1, 0)]), (19, [(1439, 1405, 1, 0)]), (15, [(1439, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 88 56 [(17, [(1439, 1407, 1, 0)]), (17, [(1439, 1408, 1, 0)]), (16, [(1439, 1409, 1, 0)]), (16, [(1439, 1410, 1, 0)]), (16, [(1439, 1411, 1, 0)]), (15, [(1439, 1412, 1, 0)]), (15, [(1439, 1413, 1, 0)]), (15, [(1439, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 88 64 [(16, [(1439, 1415, 1, 0)]), (16, [(1439, 1416, 1, 0)]), (16, [(1439, 1417, 1, 0)]), (14, [(1439, 1418, 1, 0)]), (17, [(1439, 1419, 1, 0)]), (16, [(1439, 1420, 1, 0)]), (15, [(1439, 1421, 1, 0)]), (16, [(1439, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 88 72 [(17, [(1439, 1423, 1, 0)]), (15, [(1439, 1424, 1, 0)]), (16, [(1439, 1425, 1, 0)]), (15, [(1439, 1426, 1, 0)]), (15, [(1439, 1427, 1, 0)]), (14, [(1439, 1428, 1, 0)]), (17, [(1439, 1429, 1, 0)]), (18, [(1439, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 88
    · exact range_good (L := 8)
        (show chk 88 80 [(17, [(1439, 1431, 1, 0)]), (15, [(1439, 1432, 1, 0)]), (17, [(1439, 1433, 1, 0)]), (15, [(1439, 1434, 1, 0)]), (17, [(1439, 1435, 1, 0)]), (15, [(1439, 1436, 1, 0)]), (15, [(1439, 1437, 1, 0)]), (16, [(1439, 1438, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 89
    · exact range_good (L := 1)
        (show chk 88 88 [(19, [(1439, 1439, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
