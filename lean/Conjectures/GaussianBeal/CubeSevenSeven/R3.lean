import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList3 : List Nat := [29, 30, 31, 32, 33]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK3 : ∀ t ∈ rowList3, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 29 at hy
    change 2 ≤ 29*29+y*y at hL
    change 29*29+y*y ≤ 16383 at hU
    change Good 7 29 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 29 0 [(14, [(1380, 1351, 1, 0)]), (16, [(1380, 1352, 1, 0)]), (16, [(1380, 1353, 1, 0)]), (18, [(1380, 1354, 1, 0)]), (17, [(1380, 1355, 1, 0)]), (16, [(1380, 1356, 1, 0)]), (16, [(1380, 1357, 1, 0)]), (16, [(1380, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 29 8 [(17, [(1380, 1359, 1, 0)]), (18, [(1380, 1360, 1, 0)]), (15, [(1380, 1361, 1, 0)]), (16, [(1380, 1362, 1, 0)]), (17, [(1380, 1363, 1, 0)]), (15, [(1380, 1364, 1, 0)]), (16, [(1380, 1365, 1, 0)]), (15, [(1380, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 29 16 [(17, [(1380, 1367, 1, 0)]), (15, [(1380, 1368, 1, 0)]), (17, [(1380, 1369, 1, 0)]), (17, [(1380, 1370, 1, 0)]), (15, [(1380, 1371, 1, 0)]), (16, [(1380, 1372, 1, 0)]), (17, [(1380, 1373, 1, 0)]), (16, [(1380, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 30
    · exact range_good (L := 6)
        (show chk 29 24 [(16, [(1380, 1375, 1, 0)]), (16, [(1380, 1376, 1, 0)]), (16, [(1380, 1377, 1, 0)]), (15, [(1380, 1378, 1, 0)]), (16, [(1380, 1379, 1, 0)]), (16, [(1380, 1380, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 30 at hy
    change 2 ≤ 30*30+y*y at hL
    change 30*30+y*y ≤ 16383 at hU
    change Good 7 30 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 30 0 [(17, [(1381, 1351, 1, 0)]), (19, [(1381, 1352, 1, 0)]), (18, [(1381, 1353, 1, 0)]), (15, [(1381, 1354, 1, 0)]), (18, [(1381, 1355, 1, 0)]), (15, [(1381, 1356, 1, 0)]), (18, [(1381, 1357, 1, 0)]), (14, [(1381, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 30 8 [(17, [(1381, 1359, 1, 0)]), (15, [(1381, 1360, 1, 0)]), (16, [(1381, 1361, 1, 0)]), (15, [(1381, 1362, 1, 0)]), (16, [(1381, 1363, 1, 0)]), (16, [(1381, 1364, 1, 0)]), (16, [(1381, 1365, 1, 0)]), (15, [(1381, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 30 16 [(15, [(1381, 1367, 1, 0)]), (14, [(1381, 1368, 1, 0)]), (21, [(1381, 1369, 1, 0)]), (15, [(1381, 1370, 1, 0)]), (17, [(1381, 1371, 1, 0)]), (17, [(1381, 1372, 1, 0)]), (18, [(1381, 1373, 1, 0)]), (16, [(1381, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 31
    · exact range_good (L := 7)
        (show chk 30 24 [(16, [(1381, 1375, 1, 0)]), (15, [(1381, 1376, 1, 0)]), (15, [(1381, 1377, 1, 0)]), (15, [(1381, 1378, 1, 0)]), (15, [(1381, 1379, 1, 0)]), (15, [(1381, 1380, 1, 0)]), (16, [(1381, 1381, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 31 at hy
    change 2 ≤ 31*31+y*y at hL
    change 31*31+y*y ≤ 16383 at hU
    change Good 7 31 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 31 0 [(15, [(1382, 1351, 1, 0)]), (19, [(1382, 1352, 1, 0)]), (15, [(1382, 1353, 1, 0)]), (15, [(1382, 1354, 1, 0)]), (15, [(1382, 1355, 1, 0)]), (16, [(1382, 1356, 1, 0)]), (19, [(1382, 1357, 1, 0)]), (15, [(1382, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 31 8 [(16, [(1382, 1359, 1, 0)]), (16, [(1382, 1360, 1, 0)]), (15, [(1382, 1361, 1, 0)]), (15, [(1382, 1362, 1, 0)]), (17, [(1382, 1363, 1, 0)]), (16, [(1382, 1364, 1, 0)]), (16, [(1382, 1365, 1, 0)]), (15, [(1382, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 31 16 [(15, [(1382, 1367, 1, 0)]), (16, [(1382, 1368, 1, 0)]), (16, [(1382, 1369, 1, 0)]), (16, [(1382, 1370, 1, 0)]), (17, [(1382, 1371, 1, 0)]), (16, [(1382, 1372, 1, 0)]), (16, [(1382, 1373, 1, 0)]), (17, [(1382, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 31 24 [(17, [(1382, 1375, 1, 0)]), (16, [(1382, 1376, 1, 0)]), (16, [(1382, 1377, 1, 0)]), (15, [(1382, 1378, 1, 0)]), (17, [(1382, 1379, 1, 0)]), (17, [(1382, 1380, 1, 0)]), (17, [(1382, 1381, 1, 0)]), (19, [(1382, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 32 at hy
    change 2 ≤ 32*32+y*y at hL
    change 32*32+y*y ≤ 16383 at hU
    change Good 7 32 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 32 0 [(21, [(1319, 1351, -1, 0), (1383, 1351, 1, 0)]), (16, [(1383, 1352, 1, 0)]), (15, [(1383, 1353, 1, 0)]), (19, [(1383, 1354, 1, 0)]), (16, [(1383, 1355, 1, 0)]), (21, [(1383, 1356, 1, 0)]), (15, [(1383, 1357, 1, 0)]), (16, [(1383, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 32 8 [(14, [(1383, 1359, 1, 0)]), (14, [(1383, 1360, 1, 0)]), (14, [(1383, 1361, 1, 0)]), (16, [(1383, 1362, 1, 0)]), (16, [(1383, 1363, 1, 0)]), (16, [(1383, 1364, 1, 0)]), (15, [(1383, 1365, 1, 0)]), (17, [(1383, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 32 16 [(15, [(1383, 1367, 1, 0)]), (15, [(1383, 1368, 1, 0)]), (16, [(1383, 1369, 1, 0)]), (16, [(1383, 1370, 1, 0)]), (18, [(1383, 1371, 1, 0)]), (15, [(1383, 1372, 1, 0)]), (16, [(1383, 1373, 1, 0)]), (16, [(1383, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 32 24 [(16, [(1383, 1375, 1, 0)]), (15, [(1383, 1376, 1, 0)]), (16, [(1383, 1377, 1, 0)]), (24, [(1383, 1378, 1, 0)]), (16, [(1383, 1379, 1, 0)]), (16, [(1383, 1380, 1, 0)]), (18, [(1383, 1381, 1, 0)]), (14, [(1383, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 33
    · exact range_good (L := 1)
        (show chk 32 32 [(14, [(1383, 1319, 0, -1), (1319, 1383, 0, 1), (1383, 1383, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 33 at hy
    change 2 ≤ 33*33+y*y at hL
    change 33*33+y*y ≤ 16383 at hU
    change Good 7 33 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 33 0 [(16, [(1384, 1351, 1, 0)]), (16, [(1384, 1352, 1, 0)]), (16, [(1384, 1353, 1, 0)]), (17, [(1384, 1354, 1, 0)]), (17, [(1384, 1355, 1, 0)]), (15, [(1384, 1356, 1, 0)]), (17, [(1384, 1357, 1, 0)]), (17, [(1384, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 33 8 [(16, [(1384, 1359, 1, 0)]), (17, [(1384, 1360, 1, 0)]), (17, [(1384, 1361, 1, 0)]), (17, [(1384, 1362, 1, 0)]), (15, [(1384, 1363, 1, 0)]), (14, [(1384, 1364, 1, 0)]), (15, [(1384, 1365, 1, 0)]), (19, [(1384, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 33 16 [(16, [(1384, 1367, 1, 0)]), (16, [(1384, 1368, 1, 0)]), (15, [(1384, 1369, 1, 0)]), (15, [(1384, 1370, 1, 0)]), (19, [(1384, 1371, 1, 0)]), (16, [(1384, 1372, 1, 0)]), (18, [(1384, 1373, 1, 0)]), (15, [(1384, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 33 24 [(18, [(1384, 1375, 1, 0)]), (15, [(1384, 1376, 1, 0)]), (15, [(1384, 1377, 1, 0)]), (15, [(1384, 1378, 1, 0)]), (18, [(1384, 1379, 1, 0)]), (17, [(1384, 1380, 1, 0)]), (16, [(1384, 1381, 1, 0)]), (15, [(1384, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 34
    · exact range_good (L := 2)
        (show chk 33 32 [(17, [(1384, 1383, 1, 0)]), (17, [(1384, 1384, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
