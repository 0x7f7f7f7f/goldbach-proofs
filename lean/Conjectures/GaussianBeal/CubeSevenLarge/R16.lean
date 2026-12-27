import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList16 : List (Nat × Nat) := [(11, 64), (11, 65), (11, 66)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK16 : ∀ t ∈ rowList16, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 64 at hy
    change 2 ≤ 64*64+y*y at hL
    change 64*64+y*y ≤ 5612 at hU
    change Good 11 64 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1863, 839, 8, -8), (1351, 1351, 0, 0), (1863, 1863, 8, 8)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 13
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 64 1 [16, 18, 15, 15, 17, 15, 15, 15, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h13 : y < 25
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 64 13 [17, 15, 16, 16, 18, 16, 17, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 37
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 64 25 [14, 17, 17, 16, 18, 16, 16, 15, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 39
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 64 37 [15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 39 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 65 at hy
    change 2 ≤ 65*65+y*y at hL
    change 65*65+y*y ≤ 5612 at hU
    change Good 11 65 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 65 0 [16, 15, 16, 20, 15, 15, 16, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 65 12 [18, 17, 16, 15, 15, 15, 16, 17, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 65 24 [15, 22, 16, 15, 18, 17, 16, 15, 16, 15, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 38
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 65 36 [15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 38 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 66 at hy
    change 2 ≤ 66*66+y*y at hL
    change 66*66+y*y ≤ 5612 at hU
    change Good 11 66 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 66 0 [17, 15, 16, 15, 17, 15, 16, 16, 15, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 66 12 [17, 17, 15, 15, 18, 19, 16, 14, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 66 24 [15, 14, 16, 15, 17, 21, 17, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 36 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
