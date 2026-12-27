import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList10 : List (Nat × Nat) := [(11, 50), (11, 51)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK10 : ∀ t ∈ rowList10, RowGood t := by
  refine fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 50 at hy
    change 2 ≤ 50*50+y*y at hL
    change 50*50+y*y ≤ 5612 at hU
    change Good 11 50 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 50 0 [16, 15, 16, 17, 16, 16, 16, 17, 17, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 50 12 [16, 14, 16, 14, 15, 16, 16, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 25
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 50 24 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 26
    · obtain rfl : y = 25 := by omega
      exact good_of_flags (n := 28) gsOK [(851, 1726, -5, 10)]
        (by decide +kernel) (by decide +kernel)
    by_cases h26 : y < 38
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 50 26 [16, 15, 16, 15, 17, 15, 17, 15, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h38 : y < 50
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 50 38 [17, 15, 19, 19, 17, 14, 15, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 51
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 50 50 [19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 51 at hy
    change 2 ≤ 51*51+y*y at hL
    change 51*51+y*y ≤ 5612 at hU
    change Good 11 51 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 51 0 [16, 15, 15, 16, 15, 15, 16, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 51 12 [15, 15, 15, 16, 15, 15, 17, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 51 24 [15, 17, 15, 17, 17, 16, 15, 17, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 51 36 [16, 19, 15, 19, 19, 15, 15, 16, 17, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 52
    · exact chkR_good' (L := 4) gsOK
        (show chkR 11 gs 51 48 [15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
