import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList7 : List (Nat × Nat) := [(11, 42), (11, 43), (11, 44)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK7 : ∀ t ∈ rowList7, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 42 at hy
    change 2 ≤ 42*42+y*y at hL
    change 42*42+y*y ≤ 5612 at hU
    change Good 11 42 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 42 0 [17, 16, 16, 17, 17, 15, 17, 18, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 42 12 [15, 16, 15, 15, 16, 15, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 42 24 [15, 15, 15, 16, 18, 16, 16, 15, 16, 19, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 43
    · exact chkR_good' (L := 7) gsOK
        (show chkR 11 gs 42 36 [17, 16, 15, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 43 at hy
    change 2 ≤ 43*43+y*y at hL
    change 43*43+y*y ≤ 5612 at hU
    change Good 11 43 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 43 0 [19, 16, 15, 15, 15, 17, 14, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 43 12 [16, 16, 16, 16, 15, 16, 18, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 43 24 [16, 15, 17, 15, 17, 15, 15, 16, 15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 44
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 43 36 [18, 18, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 44 at hy
    change 2 ≤ 44*44+y*y at hL
    change 44*44+y*y ≤ 5612 at hU
    change Good 11 44 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 44 0 [15, 16, 16, 16, 15, 16, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 44 12 [15, 15, 18, 16, 14, 16, 16, 18, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 44 24 [15, 15, 16, 16, 16, 15, 17, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 45
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 44 36 [17, 17, 16, 15, 15, 17, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
