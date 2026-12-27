import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList1 : List Nat := [17, 18, 19, 20, 21, 22, 23]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK1 : ∀ t ∈ rowList1, RowGood t := by
  refine QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 17 at hy
    change 2 ≤ 17*17+y*y at hL
    change 17*17+y*y ≤ 16383 at hU
    change Good 7 17 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 17 0 [(16, [(1368, 1351, 1, 0)]), (15, [(1368, 1352, 1, 0)]), (17, [(1368, 1353, 1, 0)]), (17, [(1368, 1354, 1, 0)]), (17, [(1368, 1355, 1, 0)]), (17, [(1368, 1356, 1, 0)]), (16, [(1368, 1357, 1, 0)]), (15, [(1368, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 17 8 [(15, [(1368, 1359, 1, 0)]), (17, [(1368, 1360, 1, 0)]), (16, [(1368, 1361, 1, 0)]), (15, [(1368, 1362, 1, 0)]), (15, [(1368, 1363, 1, 0)]), (17, [(1368, 1364, 1, 0)]), (16, [(1368, 1365, 1, 0)]), (15, [(1368, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 18
    · exact range_good (L := 2)
        (show chk 17 16 [(18, [(1368, 1367, 1, 0)]), (15, [(1368, 1368, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 18 at hy
    change 2 ≤ 18*18+y*y at hL
    change 18*18+y*y ≤ 16383 at hU
    change Good 7 18 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 18 0 [(15, [(1369, 1351, 1, 0)]), (15, [(1369, 1352, 1, 0)]), (15, [(1369, 1353, 1, 0)]), (15, [(1369, 1354, 1, 0)]), (15, [(1369, 1355, 1, 0)]), (20, [(1369, 1356, 1, 0)]), (13, [(1369, 1357, 1, 0)]), (16, [(1369, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 18 8 [(16, [(1369, 1359, 1, 0)]), (16, [(1369, 1360, 1, 0)]), (16, [(1369, 1361, 1, 0)]), (16, [(1369, 1362, 1, 0)]), (15, [(1369, 1363, 1, 0)]), (16, [(1369, 1364, 1, 0)]), (16, [(1369, 1365, 1, 0)]), (16, [(1369, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 19
    · exact range_good (L := 3)
        (show chk 18 16 [(15, [(1369, 1367, 1, 0)]), (19, [(1369, 1368, 1, 0)]), (17, [(1369, 1369, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 19 at hy
    change 2 ≤ 19*19+y*y at hL
    change 19*19+y*y ≤ 16383 at hU
    change Good 7 19 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 19 0 [(21, [(1370, 1351, 1, 0)]), (14, [(1370, 1352, 1, 0)]), (16, [(1370, 1353, 1, 0)]), (15, [(1370, 1354, 1, 0)]), (14, [(1370, 1355, 1, 0)]), (15, [(1370, 1356, 1, 0)]), (16, [(1370, 1357, 1, 0)]), (19, [(1370, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 19 8 [(16, [(1370, 1359, 1, 0)]), (16, [(1370, 1360, 1, 0)]), (16, [(1370, 1361, 1, 0)]), (16, [(1370, 1362, 1, 0)]), (16, [(1370, 1363, 1, 0)]), (16, [(1370, 1364, 1, 0)]), (16, [(1370, 1365, 1, 0)]), (14, [(1370, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 20
    · exact range_good (L := 4)
        (show chk 19 16 [(16, [(1370, 1367, 1, 0)]), (16, [(1370, 1368, 1, 0)]), (14, [(1370, 1369, 1, 0)]), (16, [(1370, 1370, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 20 at hy
    change 2 ≤ 20*20+y*y at hL
    change 20*20+y*y ≤ 16383 at hU
    change Good 7 20 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 20 0 [(15, [(1371, 1351, 1, 0)]), (15, [(1371, 1352, 1, 0)]), (16, [(1371, 1353, 1, 0)]), (16, [(1371, 1354, 1, 0)]), (21, [(1371, 1355, 1, 0)]), (16, [(1371, 1356, 1, 0)]), (15, [(1371, 1357, 1, 0)]), (16, [(1371, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 20 8 [(15, [(1371, 1359, 1, 0)]), (20, [(1371, 1360, 1, 0)]), (16, [(1371, 1361, 1, 0)]), (15, [(1371, 1362, 1, 0)]), (17, [(1371, 1363, 1, 0)]), (17, [(1371, 1364, 1, 0)]), (16, [(1371, 1365, 1, 0)]), (18, [(1371, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 21
    · exact range_good (L := 5)
        (show chk 20 16 [(16, [(1371, 1367, 1, 0)]), (16, [(1371, 1368, 1, 0)]), (18, [(1371, 1369, 1, 0)]), (16, [(1371, 1370, 1, 0)]), (15, [(1371, 1371, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 21 at hy
    change 2 ≤ 21*21+y*y at hL
    change 21*21+y*y ≤ 16383 at hU
    change Good 7 21 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 21 0 [(21, [(1372, 1351, 1, 0)]), (16, [(1372, 1352, 1, 0)]), (15, [(1372, 1353, 1, 0)]), (21, [(1372, 1354, 1, 0)]), (16, [(1372, 1355, 1, 0)]), (15, [(1372, 1356, 1, 0)]), (15, [(1372, 1357, 1, 0)]), (20, [(1372, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 21 8 [(16, [(1372, 1359, 1, 0)]), (19, [(1372, 1360, 1, 0)]), (16, [(1372, 1361, 1, 0)]), (15, [(1372, 1362, 1, 0)]), (18, [(1372, 1363, 1, 0)]), (18, [(1372, 1364, 1, 0)]), (16, [(1372, 1365, 1, 0)]), (20, [(1372, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 22
    · exact range_good (L := 6)
        (show chk 21 16 [(18, [(1372, 1367, 1, 0)]), (16, [(1372, 1368, 1, 0)]), (15, [(1372, 1369, 1, 0)]), (16, [(1372, 1370, 1, 0)]), (15, [(1372, 1371, 1, 0)]), (15, [(1372, 1372, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 22 at hy
    change 2 ≤ 22*22+y*y at hL
    change 22*22+y*y ≤ 16383 at hU
    change Good 7 22 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 22 0 [(15, [(1373, 1351, 1, 0)]), (15, [(1373, 1352, 1, 0)]), (16, [(1373, 1353, 1, 0)]), (16, [(1373, 1354, 1, 0)]), (16, [(1355, 1329, 0, -1), (1373, 1355, 1, 0), (1347, 1373, 0, 1)]), (15, [(1373, 1356, 1, 0)]), (17, [(1373, 1357, 1, 0)]), (16, [(1373, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 22 8 [(16, [(1373, 1359, 1, 0)]), (16, [(1373, 1360, 1, 0)]), (15, [(1373, 1361, 1, 0)]), (17, [(1373, 1362, 1, 0)]), (15, [(1373, 1363, 1, 0)]), (15, [(1373, 1364, 1, 0)]), (16, [(1373, 1365, 1, 0)]), (18, [(1373, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 23
    · exact range_good (L := 7)
        (show chk 22 16 [(16, [(1373, 1367, 1, 0)]), (16, [(1373, 1368, 1, 0)]), (16, [(1373, 1369, 1, 0)]), (16, [(1373, 1370, 1, 0)]), (17, [(1373, 1371, 1, 0)]), (16, [(1373, 1372, 1, 0)]), (16, [(1373, 1373, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 23 at hy
    change 2 ≤ 23*23+y*y at hL
    change 23*23+y*y ≤ 16383 at hU
    change Good 7 23 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 23 0 [(15, [(1374, 1351, 1, 0)]), (16, [(1374, 1352, 1, 0)]), (18, [(1374, 1353, 1, 0)]), (15, [(1374, 1354, 1, 0)]), (16, [(1374, 1355, 1, 0)]), (16, [(1374, 1356, 1, 0)]), (18, [(1374, 1357, 1, 0)]), (17, [(1374, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 23 8 [(18, [(1374, 1359, 1, 0)]), (15, [(1374, 1360, 1, 0)]), (15, [(1374, 1361, 1, 0)]), (16, [(1374, 1362, 1, 0)]), (16, [(1374, 1363, 1, 0)]), (16, [(1374, 1364, 1, 0)]), (16, [(1374, 1365, 1, 0)]), (15, [(1374, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 24
    · exact range_good (L := 8)
        (show chk 23 16 [(16, [(1374, 1367, 1, 0)]), (15, [(1374, 1368, 1, 0)]), (16, [(1374, 1369, 1, 0)]), (16, [(1374, 1370, 1, 0)]), (14, [(1374, 1371, 1, 0)]), (16, [(1374, 1372, 1, 0)]), (17, [(1374, 1373, 1, 0)]), (19, [(1374, 1374, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G377
