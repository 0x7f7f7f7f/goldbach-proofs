import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList2 : List Nat := [24, 25, 26, 27, 28]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK2 : ∀ t ∈ rowList2, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 24 at hy
    change 2 ≤ 24*24+y*y at hL
    change 24*24+y*y ≤ 16383 at hU
    change Good 7 24 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 24 0 [(17, [(1375, 1351, 1, 0)]), (15, [(1375, 1352, 1, 0)]), (16, [(1375, 1353, 1, 0)]), (17, [(1375, 1354, 1, 0)]), (15, [(1375, 1355, 1, 0)]), (16, [(1375, 1356, 1, 0)]), (15, [(1375, 1357, 1, 0)]), (15, [(1375, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 24 8 [(15, [(1375, 1359, 1, 0)]), (15, [(1375, 1360, 1, 0)]), (17, [(1375, 1361, 1, 0)]), (19, [(1375, 1362, 1, 0)]), (15, [(1375, 1363, 1, 0)]), (15, [(1375, 1364, 1, 0)]), (15, [(1375, 1365, 1, 0)]), (16, [(1375, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 24 16 [(15, [(1375, 1367, 1, 0)]), (15, [(1375, 1368, 1, 0)]), (15, [(1375, 1369, 1, 0)]), (19, [(1375, 1370, 1, 0)]), (17, [(1375, 1371, 1, 0)]), (15, [(1375, 1372, 1, 0)]), (16, [(1375, 1373, 1, 0)]), (15, [(1375, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 25
    · exact range_good (L := 1)
        (show chk 24 24 [(19, [(1375, 1375, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 25 at hy
    change 2 ≤ 25*25+y*y at hL
    change 25*25+y*y ≤ 16383 at hU
    change Good 7 25 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 25 0 [(16, [(1376, 1351, 1, 0)]), (15, [(1376, 1352, 1, 0)]), (15, [(1376, 1353, 1, 0)]), (15, [(1376, 1354, 1, 0)]), (17, [(1376, 1355, 1, 0)]), (17, [(1376, 1356, 1, 0)]), (15, [(1376, 1357, 1, 0)]), (15, [(1376, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 25 8 [(15, [(1376, 1359, 1, 0)]), (15, [(1376, 1360, 1, 0)]), (15, [(1376, 1361, 1, 0)]), (14, [(1376, 1362, 1, 0)]), (16, [(1376, 1363, 1, 0)]), (15, [(1376, 1364, 1, 0)]), (18, [(1376, 1365, 1, 0)]), (15, [(1376, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 25 16 [(15, [(1376, 1367, 1, 0)]), (15, [(1376, 1368, 1, 0)]), (15, [(1376, 1369, 1, 0)]), (16, [(1376, 1370, 1, 0)]), (15, [(1376, 1371, 1, 0)]), (15, [(1376, 1372, 1, 0)]), (17, [(1376, 1373, 1, 0)]), (15, [(1376, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 26
    · exact range_good (L := 2)
        (show chk 25 24 [(16, [(1376, 1375, 1, 0)]), (15, [(1376, 1376, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 26 at hy
    change 2 ≤ 26*26+y*y at hL
    change 26*26+y*y ≤ 16383 at hU
    change Good 7 26 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 26 0 [(15, [(1377, 1351, 1, 0)]), (15, [(1377, 1352, 1, 0)]), (15, [(1377, 1353, 1, 0)]), (15, [(1377, 1354, 1, 0)]), (15, [(1377, 1355, 1, 0)]), (15, [(1377, 1356, 1, 0)]), (15, [(1377, 1357, 1, 0)]), (15, [(1377, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 26 8 [(14, [(1377, 1359, 1, 0)]), (16, [(1377, 1360, 1, 0)]), (17, [(1377, 1361, 1, 0)]), (17, [(1377, 1362, 1, 0)]), (18, [(1377, 1363, 1, 0)]), (17, [(1377, 1364, 1, 0)]), (14, [(1377, 1365, 1, 0)]), (15, [(1377, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 26 16 [(16, [(1377, 1367, 1, 0)]), (15, [(1377, 1368, 1, 0)]), (16, [(1351, 1351, 0, 0), (1377, 1369, 1, 0)]), (15, [(1377, 1370, 1, 0)]), (15, [(1377, 1371, 1, 0)]), (17, [(1377, 1372, 1, 0)]), (16, [(1377, 1373, 1, 0)]), (16, [(1377, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 27
    · exact range_good (L := 3)
        (show chk 26 24 [(16, [(1377, 1375, 1, 0)]), (15, [(1377, 1376, 1, 0)]), (19, [(1377, 1377, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 27 at hy
    change 2 ≤ 27*27+y*y at hL
    change 27*27+y*y ≤ 16383 at hU
    change Good 7 27 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 27 0 [(17, [(1351, 1351, 0, 0), (1378, 1351, 1, 0)]), (15, [(1378, 1352, 1, 0)]), (18, [(1378, 1353, 1, 0)]), (16, [(1378, 1354, 1, 0)]), (15, [(1378, 1355, 1, 0)]), (15, [(1378, 1356, 1, 0)]), (15, [(1378, 1357, 1, 0)]), (15, [(1378, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 27 8 [(16, [(1378, 1359, 1, 0)]), (15, [(1378, 1360, 1, 0)]), (17, [(1378, 1361, 1, 0)]), (15, [(1378, 1362, 1, 0)]), (16, [(1378, 1363, 1, 0)]), (15, [(1378, 1364, 1, 0)]), (17, [(1378, 1365, 1, 0)]), (17, [(1378, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 27 16 [(16, [(1378, 1367, 1, 0)]), (16, [(1378, 1368, 1, 0)]), (16, [(1378, 1369, 1, 0)]), (16, [(1378, 1370, 1, 0)]), (15, [(1378, 1371, 1, 0)]), (18, [(1378, 1372, 1, 0)]), (15, [(1378, 1373, 1, 0)]), (16, [(1378, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 28
    · exact range_good (L := 4)
        (show chk 27 24 [(16, [(1378, 1375, 1, 0)]), (16, [(1378, 1376, 1, 0)]), (15, [(1378, 1377, 1, 0)]), (15, [(1324, 1324, -1, 0), (1378, 1378, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 28 at hy
    change 2 ≤ 28*28+y*y at hL
    change 28*28+y*y ≤ 16383 at hU
    change Good 7 28 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 28 0 [(17, [(1379, 1351, 1, 0)]), (15, [(1379, 1352, 1, 0)]), (16, [(1379, 1353, 1, 0)]), (15, [(1379, 1354, 1, 0)]), (18, [(1379, 1355, 1, 0)]), (15, [(1379, 1356, 1, 0)]), (16, [(1379, 1357, 1, 0)]), (17, [(1379, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 28 8 [(16, [(1379, 1359, 1, 0)]), (16, [(1379, 1360, 1, 0)]), (15, [(1379, 1361, 1, 0)]), (16, [(1379, 1362, 1, 0)]), (18, [(1379, 1363, 1, 0)]), (15, [(1379, 1364, 1, 0)]), (15, [(1379, 1365, 1, 0)]), (14, [(1379, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 28 16 [(16, [(1379, 1367, 1, 0)]), (16, [(1379, 1368, 1, 0)]), (17, [(1379, 1369, 1, 0)]), (16, [(1379, 1370, 1, 0)]), (15, [(1379, 1371, 1, 0)]), (18, [(1379, 1372, 1, 0)]), (16, [(1379, 1373, 1, 0)]), (16, [(1379, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 29
    · exact range_good (L := 5)
        (show chk 28 24 [(15, [(1379, 1375, 1, 0)]), (15, [(1379, 1376, 1, 0)]), (15, [(1379, 1377, 1, 0)]), (17, [(1379, 1378, 1, 0)]), (16, [(1379, 1379, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
