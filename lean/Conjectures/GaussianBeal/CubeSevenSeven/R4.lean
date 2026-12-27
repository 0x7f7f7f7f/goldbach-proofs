import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList4 : List Nat := [34, 35, 36, 37]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK4 : ∀ t ∈ rowList4, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 34 at hy
    change 2 ≤ 34*34+y*y at hL
    change 34*34+y*y ≤ 16383 at hU
    change Good 7 34 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 34 0 [(19, [(1385, 1351, 1, 0)]), (15, [(1385, 1352, 1, 0)]), (16, [(1385, 1353, 1, 0)]), (16, [(1385, 1354, 1, 0)]), (15, [(1385, 1355, 1, 0)]), (15, [(1385, 1356, 1, 0)]), (18, [(1385, 1357, 1, 0)]), (14, [(1385, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 34 8 [(16, [(1385, 1359, 1, 0)]), (15, [(1385, 1360, 1, 0)]), (16, [(1385, 1361, 1, 0)]), (16, [(1385, 1362, 1, 0)]), (16, [(1385, 1363, 1, 0)]), (16, [(1385, 1364, 1, 0)]), (15, [(1385, 1365, 1, 0)]), (17, [(1385, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 34 16 [(15, [(1385, 1367, 1, 0)]), (17, [(1385, 1368, 1, 0)]), (16, [(1385, 1369, 1, 0)]), (17, [(1385, 1370, 1, 0)]), (17, [(1385, 1371, 1, 0)]), (18, [(1385, 1372, 1, 0)]), (16, [(1385, 1373, 1, 0)]), (18, [(1385, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 34 24 [(15, [(1385, 1375, 1, 0)]), (17, [(1385, 1376, 1, 0)]), (16, [(1385, 1377, 1, 0)]), (16, [(1385, 1378, 1, 0)]), (17, [(1385, 1379, 1, 0)]), (18, [(1385, 1380, 1, 0)]), (18, [(1385, 1381, 1, 0)]), (15, [(1385, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 35
    · exact range_good (L := 3)
        (show chk 34 32 [(19, [(1385, 1383, 1, 0)]), (15, [(1385, 1384, 1, 0)]), (18, [(1385, 1385, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 35 at hy
    change 2 ≤ 35*35+y*y at hL
    change 35*35+y*y ≤ 16383 at hU
    change Good 7 35 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 35 0 [(19, [(1386, 1351, 1, 0)]), (17, [(1386, 1352, 1, 0)]), (16, [(1386, 1353, 1, 0)]), (16, [(1386, 1354, 1, 0)]), (15, [(1386, 1355, 1, 0)]), (14, [(1386, 1356, 1, 0)]), (17, [(1386, 1357, 1, 0)]), (16, [(1386, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 35 8 [(14, [(1386, 1359, 1, 0)]), (16, [(1386, 1360, 1, 0)]), (14, [(1386, 1361, 1, 0)]), (18, [(1386, 1362, 1, 0)]), (17, [(1386, 1363, 1, 0)]), (16, [(1386, 1364, 1, 0)]), (15, [(1386, 1365, 1, 0)]), (17, [(1386, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 35 16 [(15, [(1386, 1367, 1, 0)]), (15, [(1386, 1368, 1, 0)]), (15, [(1386, 1369, 1, 0)]), (16, [(1386, 1370, 1, 0)]), (15, [(1386, 1371, 1, 0)]), (16, [(1386, 1372, 1, 0)]), (17, [(1386, 1373, 1, 0)]), (15, [(1386, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 35 24 [(15, [(1386, 1375, 1, 0)]), (20, [(1386, 1376, 1, 0)]), (15, [(1386, 1377, 1, 0)]), (18, [(1386, 1378, 1, 0)]), (17, [(1386, 1379, 1, 0)]), (18, [(1386, 1380, 1, 0)]), (15, [(1386, 1381, 1, 0)]), (15, [(1386, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 36
    · exact range_good (L := 4)
        (show chk 35 32 [(14, [(1386, 1383, 1, 0)]), (17, [(1386, 1384, 1, 0)]), (16, [(1386, 1385, 1, 0)]), (14, [(1386, 1386, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 36 at hy
    change 2 ≤ 36*36+y*y at hL
    change 36*36+y*y ≤ 16383 at hU
    change Good 7 36 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 36 0 [(16, [(1387, 1351, 1, 0)]), (17, [(1387, 1352, 1, 0)]), (15, [(1387, 1353, 1, 0)]), (15, [(1387, 1354, 1, 0)]), (17, [(1387, 1355, 1, 0)]), (17, [(1387, 1356, 1, 0)]), (15, [(1387, 1357, 1, 0)]), (14, [(1387, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 36 8 [(17, [(1387, 1359, 1, 0)]), (15, [(1387, 1360, 1, 0)]), (15, [(1387, 1361, 1, 0)]), (16, [(1387, 1362, 1, 0)]), (18, [(1387, 1363, 1, 0)]), (14, [(1387, 1364, 1, 0)]), (16, [(1387, 1365, 1, 0)]), (15, [(1387, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 36 16 [(16, [(1387, 1367, 1, 0)]), (15, [(1387, 1368, 1, 0)]), (16, [(1387, 1369, 1, 0)]), (16, [(1387, 1370, 1, 0)]), (15, [(1387, 1371, 1, 0)]), (19, [(1387, 1372, 1, 0)]), (16, [(1387, 1373, 1, 0)]), (16, [(1387, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 36 24 [(15, [(1387, 1375, 1, 0)]), (15, [(1387, 1376, 1, 0)]), (15, [(1387, 1377, 1, 0)]), (17, [(1387, 1378, 1, 0)]), (16, [(1387, 1379, 1, 0)]), (15, [(1387, 1380, 1, 0)]), (17, [(1387, 1381, 1, 0)]), (19, [(1387, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 37
    · exact range_good (L := 5)
        (show chk 36 32 [(15, [(1387, 1383, 1, 0)]), (16, [(1387, 1384, 1, 0)]), (14, [(1387, 1385, 1, 0)]), (15, [(1387, 1386, 1, 0)]), (16, [(1387, 1387, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 37 at hy
    change 2 ≤ 37*37+y*y at hL
    change 37*37+y*y ≤ 16383 at hU
    change Good 7 37 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 37 0 [(17, [(1388, 1351, 1, 0)]), (15, [(1388, 1352, 1, 0)]), (16, [(1388, 1353, 1, 0)]), (17, [(1388, 1354, 1, 0)]), (15, [(1388, 1355, 1, 0)]), (16, [(1388, 1356, 1, 0)]), (17, [(1388, 1357, 1, 0)]), (17, [(1388, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 37 8 [(17, [(1388, 1359, 1, 0)]), (15, [(1388, 1360, 1, 0)]), (15, [(1388, 1361, 1, 0)]), (18, [(1388, 1362, 1, 0)]), (17, [(1388, 1363, 1, 0)]), (16, [(1388, 1364, 1, 0)]), (15, [(1388, 1365, 1, 0)]), (15, [(1388, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 37 16 [(16, [(1388, 1367, 1, 0)]), (17, [(1388, 1368, 1, 0)]), (16, [(1388, 1369, 1, 0)]), (17, [(1388, 1370, 1, 0)]), (16, [(1388, 1371, 1, 0)]), (15, [(1388, 1372, 1, 0)]), (15, [(1388, 1373, 1, 0)]), (16, [(1388, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact range_good (L := 8)
        (show chk 37 24 [(16, [(1388, 1375, 1, 0)]), (18, [(1388, 1376, 1, 0)]), (16, [(1388, 1377, 1, 0)]), (15, [(1388, 1378, 1, 0)]), (16, [(1388, 1379, 1, 0)]), (15, [(1388, 1380, 1, 0)]), (15, [(1388, 1381, 1, 0)]), (17, [(1388, 1382, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 38
    · exact range_good (L := 6)
        (show chk 37 32 [(15, [(1388, 1383, 1, 0)]), (15, [(1388, 1384, 1, 0)]), (17, [(1388, 1385, 1, 0)]), (14, [(1388, 1386, 1, 0)]), (14, [(1388, 1387, 1, 0)]), (21, [(1388, 1388, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
