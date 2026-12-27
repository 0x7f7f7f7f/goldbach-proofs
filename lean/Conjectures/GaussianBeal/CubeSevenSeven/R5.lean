import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList5 : List Nat := [38, 39, 40]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK5 : ∀ t ∈ rowList5, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 38 at hy
    change 2 ≤ 38*38+y*y at hL
    change 38*38+y*y ≤ 16383 at hU
    change Good 7 38 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 38 0 [(19, [(1389, 1351, 1, 0)]), (17, [(1389, 1352, 1, 0)]), (16, [(1389, 1353, 1, 0)]), (15, [(1389, 1354, 1, 0)]), (14, [(1389, 1355, 1, 0)]), (15, [(1389, 1356, 1, 0)]), (16, [(1389, 1357, 1, 0)]), (16, [(1389, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 38 8 [(15, [(1389, 1359, 1, 0)]), (15, [(1389, 1360, 1, 0)]), (15, [(1389, 1361, 1, 0)]), (15, [(1389, 1362, 1, 0)]), (15, [(1389, 1363, 1, 0)]), (14, [(1389, 1364, 1, 0)]), (16, [(1389, 1365, 1, 0)]), (15, [(1389, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 38 16 [(16, [(1389, 1367, 1, 0)]), (16, [(1389, 1368, 1, 0)]), (15, [(1389, 1369, 1, 0)]), (16, [(1389, 1370, 1, 0)]), (17, [(1389, 1371, 1, 0)]), (16, [(1389, 1372, 1, 0)]), (16, [(1389, 1373, 1, 0)]), (15, [(1389, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 38 24 [(15, [(1389, 1375, 1, 0)]), (16, [(1389, 1376, 1, 0)]), (17, [(1389, 1377, 1, 0)]), (16, [(1389, 1378, 1, 0)]), (20, [(1389, 1379, 1, 0)]), (14, [(1389, 1380, 1, 0)]), (14, [(1389, 1381, 1, 0)]), (15, [(1389, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 39
    · exact range_good (L := 7)
        (show chk 38 32 [(15, [(1389, 1383, 1, 0)]), (15, [(1389, 1384, 1, 0)]), (17, [(1389, 1385, 1, 0)]), (15, [(1389, 1386, 1, 0)]), (14, [(1389, 1387, 1, 0)]), (16, [(1389, 1388, 1, 0)]), (21, [(1389, 1389, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 39 at hy
    change 2 ≤ 39*39+y*y at hL
    change 39*39+y*y ≤ 16383 at hU
    change Good 7 39 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 39 0 [(19, [(1390, 1351, 1, 0)]), (16, [(1390, 1352, 1, 0)]), (15, [(1390, 1353, 1, 0)]), (16, [(1390, 1354, 1, 0)]), (16, [(1390, 1355, 1, 0)]), (16, [(1390, 1356, 1, 0)]), (15, [(1390, 1357, 1, 0)]), (18, [(1390, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 39 8 [(15, [(1390, 1359, 1, 0)]), (16, [(1390, 1360, 1, 0)]), (16, [(1390, 1361, 1, 0)]), (15, [(1390, 1362, 1, 0)]), (17, [(1390, 1363, 1, 0)]), (16, [(1390, 1364, 1, 0)]), (16, [(1390, 1365, 1, 0)]), (17, [(1390, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 39 16 [(16, [(1390, 1367, 1, 0)]), (16, [(1390, 1368, 1, 0)]), (18, [(1390, 1369, 1, 0)]), (17, [(1390, 1370, 1, 0)]), (16, [(1390, 1371, 1, 0)]), (15, [(1390, 1372, 1, 0)]), (15, [(1390, 1373, 1, 0)]), (17, [(1390, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 39 24 [(15, [(1390, 1375, 1, 0)]), (16, [(1390, 1376, 1, 0)]), (15, [(1390, 1377, 1, 0)]), (15, [(1390, 1378, 1, 0)]), (17, [(1390, 1379, 1, 0)]), (16, [(1390, 1380, 1, 0)]), (17, [(1390, 1381, 1, 0)]), (17, [(1390, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 39 32 [(14, [(1390, 1383, 1, 0)]), (16, [(1390, 1384, 1, 0)]), (17, [(1390, 1385, 1, 0)]), (17, [(1390, 1386, 1, 0)]), (17, [(1390, 1387, 1, 0)]), (16, [(1390, 1388, 1, 0)]), (15, [(1390, 1389, 1, 0)]), (16, [(1390, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 40 at hy
    change 2 ≤ 40*40+y*y at hL
    change 40*40+y*y ≤ 16383 at hU
    change Good 7 40 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 40 0 [(17, [(1391, 1351, 1, 0)]), (17, [(1391, 1352, 1, 0)]), (16, [(1391, 1353, 1, 0)]), (17, [(1391, 1354, 1, 0)]), (17, [(1391, 1355, 1, 0)]), (16, [(1391, 1356, 1, 0)]), (17, [(1391, 1357, 1, 0)]), (16, [(1391, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 40 8 [(16, [(1391, 1359, 1, 0)]), (16, [(1391, 1360, 1, 0)]), (17, [(1391, 1361, 1, 0)]), (21, [(1391, 1362, 1, 0)]), (15, [(1391, 1363, 1, 0)]), (16, [(1391, 1364, 1, 0)]), (15, [(1391, 1365, 1, 0)]), (15, [(1391, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 40 16 [(15, [(1391, 1367, 1, 0)]), (15, [(1391, 1368, 1, 0)]), (16, [(1391, 1369, 1, 0)]), (15, [(1391, 1370, 1, 0)]), (16, [(1391, 1371, 1, 0)]), (15, [(1391, 1372, 1, 0)]), (17, [(1391, 1373, 1, 0)]), (18, [(1391, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 40 24 [(16, [(1391, 1375, 1, 0)]), (17, [(1391, 1376, 1, 0)]), (15, [(1391, 1377, 1, 0)]), (15, [(1391, 1378, 1, 0)]), (16, [(1391, 1379, 1, 0)]), (16, [(1391, 1380, 1, 0)]), (18, [(1391, 1381, 1, 0)]), (15, [(1391, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 40
    · exact range_good (L := 8)
        (show chk 40 32 [(15, [(1391, 1383, 1, 0)]), (17, [(1391, 1384, 1, 0)]), (15, [(1391, 1385, 1, 0)]), (16, [(1391, 1386, 1, 0)]), (16, [(1391, 1387, 1, 0)]), (17, [(1391, 1388, 1, 0)]), (15, [(1391, 1389, 1, 0)]), (15, [(1391, 1390, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 41
    · exact range_good (L := 1)
        (show chk 40 40 [(15, [(1391, 1391, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
