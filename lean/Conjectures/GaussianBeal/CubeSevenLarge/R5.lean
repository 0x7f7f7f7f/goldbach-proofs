import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList5 : List (Nat × Nat) := [(11, 36), (11, 37), (11, 38)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK5 : ∀ t ∈ rowList5, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 36 at hy
    change 2 ≤ 36*36+y*y at hL
    change 36*36+y*y ≤ 5612 at hU
    change Good 11 36 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 36 0 [17, 17, 16, 15, 16, 16, 16, 14, 17, 15, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 36 12 [18, 16, 16, 16, 16, 16, 15, 16, 17, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 27
    · exact chkR_good' (L := 3) gsOK
        (show chkR 11 gs 36 24 [19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 28
    · obtain rfl : y = 27 := by omega
      exact good_of_flags (n := 28) gsOK [(1702, 1108, 3, -9)]
        (by decide +kernel) (by decide +kernel)
    by_cases h28 : y < 37
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 36 28 [17, 18, 16, 18, 21, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 37 at hy
    change 2 ≤ 37*37+y*y at hL
    change 37*37+y*y ≤ 5612 at hU
    change Good 11 37 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 37 0 [15, 15, 16, 15, 17, 17, 15, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 37 12 [17, 15, 16, 17, 18, 15, 17, 16, 17, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 37 24 [16, 17, 17, 15, 15, 15, 18, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 38
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 37 36 [15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 38 at hy
    change 2 ≤ 38*38+y*y at hL
    change 38*38+y*y ≤ 5612 at hU
    change Good 11 38 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 38 0 [18, 16, 16, 15, 17, 16, 17, 15, 14, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 38 12 [16, 15, 20, 16, 17, 15, 15, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 38 24 [15, 16, 16, 17, 16, 16, 14, 19, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 39
    · exact chkR_good' (L := 3) gsOK
        (show chkR 11 gs 38 36 [16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
