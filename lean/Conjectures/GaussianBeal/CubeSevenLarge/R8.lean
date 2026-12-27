import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList8 : List (Nat × Nat) := [(11, 45), (11, 46), (11, 47)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK8 : ∀ t ∈ rowList8, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 45 at hy
    change 2 ≤ 45*45+y*y at hL
    change 45*45+y*y ≤ 5612 at hU
    change Good 11 45 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 45 0 [15, 16, 17, 16, 15, 16, 15, 14, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 45 12 [20, 16, 15, 16, 17, 16, 15, 16, 16, 24, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 45 24 [16, 16, 17, 17, 16, 16, 18, 17, 19, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 46
    · exact chkR_good' (L := 10) gsOK
        (show chkR 11 gs 45 36 [17, 20, 17, 17, 15, 15, 17, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 46 at hy
    change 2 ≤ 46*46+y*y at hL
    change 46*46+y*y ≤ 5612 at hU
    change Good 11 46 y
    by_cases h0 : y < 9
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 46 0 [17, 15, 19, 19, 18, 16, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h9 : y < 10
    · obtain rfl : y = 9 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h10 : y < 22
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 46 10 [16, 16, 18, 19, 19, 17, 19, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h22 : y < 34
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 46 22 [15, 15, 16, 17, 17, 18, 16, 15, 17, 16, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h34 : y < 46
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 46 34 [17, 15, 17, 15, 17, 16, 17, 18, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h46 : y < 47
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 46 46 [21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 47 at hy
    change 2 ≤ 47*47+y*y at hL
    change 47*47+y*y ≤ 5612 at hU
    change Good 11 47 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 47 0 [16, 18, 14, 16, 17, 16, 15, 14, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 47 12 [15, 16, 15, 14, 14, 14, 15, 17, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 47 24 [15, 15, 16, 16, 18, 14, 16, 15, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 47 36 [16, 17, 15, 15, 14, 16, 17, 15, 15, 14, 21, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
