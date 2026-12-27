import Conjectures.GaussianBeal.CubeSevenSeven.Sieve

namespace G377
open GCL (Good)

def rowList55 : List Nat := [127]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK55 : ∀ t ∈ rowList55, RowGood t := by
  refine QSI.fc ?_ <| QSI.fa0
  · intro y hy hL hU
    change y ≤ 127 at hy
    change 2 ≤ 127*127+y*y at hL
    change 127*127+y*y ≤ 16383 at hU
    change Good 7 127 y
    by_cases h0 : y < 8
    · exact range_good (L := 8)
        (show chk 127 0 [(17, [(1478, 1351, 1, 0)]), (15, [(1478, 1352, 1, 0)]), (17, [(1478, 1353, 1, 0)]), (15, [(1478, 1354, 1, 0)]), (16, [(1478, 1355, 1, 0)]), (16, [(1478, 1356, 1, 0)]), (17, [(1478, 1357, 1, 0)]), (16, [(1478, 1358, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 16
    · exact range_good (L := 8)
        (show chk 127 8 [(16, [(1478, 1359, 1, 0)]), (15, [(1478, 1360, 1, 0)]), (15, [(1478, 1361, 1, 0)]), (15, [(1478, 1362, 1, 0)]), (18, [(1478, 1363, 1, 0)]), (16, [(1478, 1364, 1, 0)]), (15, [(1478, 1365, 1, 0)]), (17, [(1478, 1366, 1, 0)])] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hylo : 16 ≤ y := by omega
    have hm := Nat.mul_le_mul hylo hylo
    omega

end G377
