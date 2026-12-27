import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList8 : List Nat := [47, 48, 49]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK8 : ∀ t ∈ rowList8, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 47 at hy
    change 2 ≤ 47*47+y*y at hL
    change 47*47+y*y ≤ 16383 at hU
    change Good 7 47 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 47 0 [(16, [(1398, 1351, 1, 0)]), (15, [(1398, 1352, 1, 0)]), (16, [(1398, 1353, 1, 0)]), (18, [(1398, 1354, 1, 0)]), (18, [(1398, 1355, 1, 0)]), (15, [(1398, 1356, 1, 0)]), (14, [(1398, 1357, 1, 0)]), (16, [(1398, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 47 8 [(19, [(1398, 1359, 1, 0)]), (16, [(1398, 1360, 1, 0)]), (16, [(1398, 1361, 1, 0)]), (16, [(1398, 1362, 1, 0)]), (14, [(1398, 1363, 1, 0)]), (15, [(1398, 1364, 1, 0)]), (16, [(1398, 1365, 1, 0)]), (14, [(1398, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 47 16 [(17, [(1398, 1367, 1, 0)]), (17, [(1398, 1368, 1, 0)]), (17, [(1398, 1369, 1, 0)]), (15, [(1398, 1370, 1, 0)]), (15, [(1398, 1371, 1, 0)]), (16, [(1398, 1372, 1, 0)]), (17, [(1398, 1373, 1, 0)]), (18, [(1398, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 47 24 [(18, [(1398, 1375, 1, 0)]), (16, [(1398, 1376, 1, 0)]), (18, [(1398, 1377, 1, 0)]), (15, [(1398, 1378, 1, 0)]), (16, [(1398, 1379, 1, 0)]), (16, [(1398, 1380, 1, 0)]), (15, [(1398, 1381, 1, 0)]), (18, [(1398, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 47 32 [(19, [(1398, 1383, 1, 0)]), (16, [(1398, 1384, 1, 0)]), (15, [(1398, 1385, 1, 0)]), (15, [(1398, 1386, 1, 0)]), (18, [(1398, 1387, 1, 0)]), (16, [(1398, 1388, 1, 0)]), (16, [(1398, 1389, 1, 0)]), (16, [(1398, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 47 40 [(17, [(1398, 1391, 1, 0)]), (16, [(1398, 1392, 1, 0)]), (16, [(1398, 1393, 1, 0)]), (17, [(1398, 1394, 1, 0)]), (15, [(1398, 1395, 1, 0)]), (15, [(1398, 1396, 1, 0)]), (18, [(1398, 1397, 1, 0)]), (17, [(1398, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 48 at hy
    change 2 ≤ 48*48+y*y at hL
    change 48*48+y*y ≤ 16383 at hU
    change Good 7 48 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 48 0 [(16, [(1399, 1351, 1, 0)]), (17, [(1399, 1352, 1, 0)]), (16, [(1399, 1353, 1, 0)]), (15, [(1399, 1354, 1, 0)]), (16, [(1399, 1355, 1, 0)]), (15, [(1399, 1356, 1, 0)]), (16, [(1399, 1357, 1, 0)]), (18, [(1399, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 48 8 [(16, [(1399, 1359, 1, 0)]), (16, [(1399, 1360, 1, 0)]), (15, [(1399, 1361, 1, 0)]), (15, [(1399, 1362, 1, 0)]), (16, [(1399, 1363, 1, 0)]), (16, [(1399, 1364, 1, 0)]), (17, [(1399, 1365, 1, 0)]), (15, [(1399, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 48 16 [(14, [(1399, 1367, 1, 0)]), (17, [(1399, 1368, 1, 0)]), (14, [(1399, 1369, 1, 0)]), (15, [(1399, 1370, 1, 0)]), (15, [(1399, 1371, 1, 0)]), (15, [(1399, 1372, 1, 0)]), (17, [(1399, 1373, 1, 0)]), (18, [(1399, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 48 24 [(15, [(1399, 1375, 1, 0)]), (16, [(1399, 1376, 1, 0)]), (16, [(1399, 1377, 1, 0)]), (15, [(1399, 1378, 1, 0)]), (16, [(1399, 1379, 1, 0)]), (17, [(1399, 1380, 1, 0)]), (15, [(1399, 1381, 1, 0)]), (14, [(1399, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 48 32 [(17, [(1399, 1383, 1, 0)]), (15, [(1399, 1384, 1, 0)]), (17, [(1399, 1385, 1, 0)]), (17, [(1399, 1386, 1, 0)]), (15, [(1399, 1387, 1, 0)]), (15, [(1399, 1388, 1, 0)]), (17, [(1399, 1389, 1, 0)]), (17, [(1399, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 48 40 [(16, [(1399, 1391, 1, 0)]), (15, [(1399, 1392, 1, 0)]), (18, [(1399, 1393, 1, 0)]), (14, [(1399, 1394, 1, 0)]), (16, [(1399, 1395, 1, 0)]), (15, [(1399, 1396, 1, 0)]), (15, [(1399, 1397, 1, 0)]), (16, [(1399, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 49
    · exact range_good (L := 1)
        (show chk 48 48 [(19, [(1399, 1399, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 49 at hy
    change 2 ≤ 49*49+y*y at hL
    change 49*49+y*y ≤ 16383 at hU
    change Good 7 49 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 49 0 [(16, [(1400, 1351, 1, 0)]), (14, [(1400, 1352, 1, 0)]), (16, [(1400, 1353, 1, 0)]), (15, [(1400, 1354, 1, 0)]), (16, [(1400, 1355, 1, 0)]), (17, [(1400, 1356, 1, 0)]), (15, [(1400, 1357, 1, 0)]), (15, [(1400, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 49 8 [(14, [(1400, 1359, 1, 0)]), (15, [(1400, 1360, 1, 0)]), (17, [(1400, 1361, 1, 0)]), (15, [(1400, 1362, 1, 0)]), (16, [(1400, 1363, 1, 0)]), (18, [(1400, 1364, 1, 0)]), (16, [(1400, 1365, 1, 0)]), (16, [(1400, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 49 16 [(20, [(1400, 1367, 1, 0)]), (17, [(1400, 1368, 1, 0)]), (16, [(1400, 1369, 1, 0)]), (14, [(1400, 1370, 1, 0)]), (16, [(1400, 1371, 1, 0)]), (15, [(1400, 1372, 1, 0)]), (18, [(1400, 1373, 1, 0)]), (16, [(1400, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 49 24 [(16, [(1400, 1375, 1, 0)]), (14, [(1400, 1376, 1, 0)]), (19, [(1400, 1377, 1, 0)]), (16, [(1400, 1378, 1, 0)]), (15, [(1400, 1379, 1, 0)]), (17, [(1400, 1380, 1, 0)]), (15, [(1400, 1381, 1, 0)]), (16, [(1400, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 49 32 [(16, [(1400, 1383, 1, 0)]), (15, [(1400, 1384, 1, 0)]), (17, [(1400, 1385, 1, 0)]), (16, [(1400, 1386, 1, 0)]), (19, [(1400, 1387, 1, 0)]), (17, [(1400, 1388, 1, 0)]), (17, [(1400, 1389, 1, 0)]), (14, [(1400, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact range_good (L := 8)
        (show chk 49 40 [(16, [(1400, 1391, 1, 0)]), (14, [(1400, 1392, 1, 0)]), (16, [(1400, 1393, 1, 0)]), (16, [(1400, 1394, 1, 0)]), (17, [(1400, 1395, 1, 0)]), (21, [(1400, 1396, 1, 0)]), (15, [(1400, 1397, 1, 0)]), (16, [(1400, 1398, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 50
    · exact range_good (L := 2)
        (show chk 49 48 [(15, [(1400, 1399, 1, 0)]), (17, [(1400, 1400, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
