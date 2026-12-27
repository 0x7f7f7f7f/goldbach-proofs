import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList24 : List Nat := [80]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK24 : ∀ t ∈ rowList24, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 80 at hy
    change 2 ≤ 80*80+y*y at hL
    change 80*80+y*y ≤ 16383 at hU
    change Good 7 80 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 80 0 [(16, [(1431, 1351, 1, 0)]), (16, [(1431, 1352, 1, 0)]), (16, [(1431, 1353, 1, 0)]), (15, [(1431, 1354, 1, 0)]), (16, [(1431, 1355, 1, 0)]), (18, [(1431, 1356, 1, 0)]), (15, [(1431, 1357, 1, 0)]), (16, [(1431, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 80 8 [(16, [(1431, 1359, 1, 0)]), (15, [(1431, 1360, 1, 0)]), (17, [(1431, 1361, 1, 0)]), (16, [(1431, 1362, 1, 0)]), (15, [(1431, 1363, 1, 0)]), (16, [(1431, 1364, 1, 0)]), (15, [(1431, 1365, 1, 0)]), (15, [(1431, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 80 16 [(18, [(1431, 1367, 1, 0)]), (15, [(1431, 1368, 1, 0)]), (16, [(1431, 1369, 1, 0)]), (17, [(1431, 1370, 1, 0)]), (15, [(1431, 1371, 1, 0)]), (21, [(1431, 1372, 1, 0)]), (16, [(1431, 1373, 1, 0)]), (15, [(1431, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 80 24 [(15, [(1431, 1375, 1, 0)]), (15, [(1431, 1376, 1, 0)]), (16, [(1431, 1377, 1, 0)]), (16, [(1431, 1378, 1, 0)]), (16, [(1431, 1379, 1, 0)]), (16, [(1431, 1380, 1, 0)]), (14, [(1431, 1381, 1, 0)]), (15, [(1431, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 80 32 [(14, [(1431, 1383, 1, 0)]), (16, [(1431, 1384, 1, 0)]), (16, [(1431, 1385, 1, 0)]), (15, [(1431, 1386, 1, 0)]), (15, [(1431, 1387, 1, 0)]), (16, [(1431, 1388, 1, 0)]), (15, [(1431, 1389, 1, 0)]), (15, [(1431, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 80 40 [(15, [(1431, 1391, 1, 0)]), (16, [(1431, 1392, 1, 0)]), (15, [(1431, 1393, 1, 0)]), (16, [(1431, 1394, 1, 0)]), (19, [(1431, 1395, 1, 0)]), (16, [(1431, 1396, 1, 0)]), (16, [(1431, 1397, 1, 0)]), (17, [(1431, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 56
    · exact range_good (L := 8)
        (show chk 80 48 [(16, [(1431, 1399, 1, 0)]), (15, [(1431, 1400, 1, 0)]), (15, [(1431, 1401, 1, 0)]), (16, [(1431, 1402, 1, 0)]), (16, [(1431, 1403, 1, 0)]), (15, [(1431, 1404, 1, 0)]), (16, [(1431, 1405, 1, 0)]), (15, [(1431, 1406, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 64
    · exact range_good (L := 8)
        (show chk 80 56 [(15, [(1431, 1407, 1, 0)]), (15, [(1431, 1408, 1, 0)]), (15, [(1431, 1409, 1, 0)]), (16, [(1431, 1410, 1, 0)]), (16, [(1431, 1411, 1, 0)]), (16, [(1431, 1412, 1, 0)]), (17, [(1431, 1413, 1, 0)]), (15, [(1431, 1414, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 72
    · exact range_good (L := 8)
        (show chk 80 64 [(18, [(1431, 1415, 1, 0)]), (15, [(1431, 1416, 1, 0)]), (18, [(1431, 1417, 1, 0)]), (15, [(1431, 1418, 1, 0)]), (17, [(1431, 1419, 1, 0)]), (16, [(1431, 1420, 1, 0)]), (17, [(1431, 1421, 1, 0)]), (16, [(1431, 1422, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 80
    · exact range_good (L := 8)
        (show chk 80 72 [(15, [(1431, 1423, 1, 0)]), (18, [(1431, 1424, 1, 0)]), (16, [(1431, 1425, 1, 0)]), (16, [(1431, 1426, 1, 0)]), (15, [(1431, 1427, 1, 0)]), (14, [(1431, 1428, 1, 0)]), (14, [(1431, 1429, 1, 0)]), (16, [(1431, 1430, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 81
    · exact range_good (L := 1)
        (show chk 80 80 [(19, [(1431, 1431, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
