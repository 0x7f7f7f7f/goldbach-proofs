import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList9 : List (Nat × Nat) := [(11, 48), (11, 49)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK9 : ∀ t ∈ rowList9, RowGood t := by
  refine fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 48 at hy
    change 2 ≤ 48*48+y*y at hL
    change 48*48+y*y ≤ 5612 at hU
    change Good 11 48 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 48 0 [17, 15, 16, 19, 15, 15, 15, 18, 17, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 48 12 [16, 15, 16, 17, 18, 16, 15, 15, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 48 24 [15, 16, 16, 18, 17, 17, 15, 16, 20, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 48 36 [15, 14, 19, 15, 16, 15, 16, 16, 15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 49
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 48 48 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 49 at hy
    change 2 ≤ 49*49+y*y at hL
    change 49*49+y*y ≤ 5612 at hU
    change Good 11 49 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1008, 1351, -7, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 13
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 49 1 [15, 18, 17, 17, 16, 17, 15, 21, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h13 : y < 25
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 49 13 [16, 17, 19, 16, 17, 16, 16, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 37
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 49 25 [16, 17, 16, 15, 16, 16, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 49
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 49 37 [14, 16, 15, 15, 14, 15, 15, 17, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 50
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 49 49 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
