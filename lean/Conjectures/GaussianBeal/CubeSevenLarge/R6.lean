import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList6 : List (Nat × Nat) := [(11, 39), (11, 40), (11, 41)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK6 : ∀ t ∈ rowList6, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 39 at hy
    change 2 ≤ 39*39+y*y at hL
    change 39*39+y*y ≤ 5612 at hU
    change Good 11 39 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 39 0 [15, 17, 18, 18, 15, 17, 15, 15, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 39 12 [18, 18, 17, 16, 16, 16, 16, 15, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 39 24 [15, 15, 15, 16, 16, 16, 14, 15, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 40
    · exact chkR_good' (L := 4) gsOK
        (show chkR 11 gs 39 36 [15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 40 at hy
    change 2 ≤ 40*40+y*y at hL
    change 40*40+y*y ≤ 5612 at hU
    change Good 11 40 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 40 0 [17, 16, 15, 16, 16, 16, 15, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 40 12 [18, 16, 18, 16, 16, 20, 16, 17, 18, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 40 24 [15, 16, 15, 15, 17, 15, 18, 17, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 41
    · exact chkR_good' (L := 5) gsOK
        (show chkR 11 gs 40 36 [15, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 41 at hy
    change 2 ≤ 41*41+y*y at hL
    change 41*41+y*y ≤ 5612 at hU
    change Good 11 41 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 41 0 [17, 17, 15, 16, 15, 14, 18, 17, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 41 12 [15, 16, 17, 16, 14, 16, 17, 16, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 41 24 [15, 16, 15, 19, 17, 18, 18, 15, 15, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 42
    · exact chkR_good' (L := 6) gsOK
        (show chkR 11 gs 41 36 [15, 17, 15, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
