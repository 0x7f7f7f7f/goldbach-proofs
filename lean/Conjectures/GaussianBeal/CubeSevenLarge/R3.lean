import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList3 : List (Nat × Nat) := [(11, 28), (11, 29), (11, 30), (11, 31)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK3 : ∀ t ∈ rowList3, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 28 at hy
    change 2 ≤ 28*28+y*y at hL
    change 28*28+y*y ≤ 5612 at hU
    change Good 11 28 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 28 0 [15, 17, 17, 16, 15, 18, 15, 17, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 28 12 [18, 16, 15, 16, 17, 15, 15, 16, 15, 16, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 29
    · exact chkR_good' (L := 5) gsOK
        (show chkR 11 gs 28 24 [19, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 29 at hy
    change 2 ≤ 29*29+y*y at hL
    change 29*29+y*y ≤ 5612 at hU
    change Good 11 29 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 29 0 [17, 15, 16, 15, 15, 16, 16, 17, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 29 12 [15, 15, 16, 16, 17, 14, 16, 16, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 30
    · exact chkR_good' (L := 6) gsOK
        (show chkR 11 gs 29 24 [15, 17, 16, 20, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 30 at hy
    change 2 ≤ 30*30+y*y at hL
    change 30*30+y*y ≤ 5612 at hU
    change Good 11 30 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 30 0 [15, 17, 17, 18, 19, 15, 15, 16, 17, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 30 12 [16, 15, 17, 16, 16, 17, 17, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 31
    · exact chkR_good' (L := 7) gsOK
        (show chkR 11 gs 30 24 [18, 16, 16, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 31 at hy
    change 2 ≤ 31*31+y*y at hL
    change 31*31+y*y ≤ 5612 at hU
    change Good 11 31 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 31 0 [15, 16, 18, 17, 17, 14, 19, 15, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 31 12 [16, 17, 18, 17, 15, 16, 15, 16, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 31 24 [17, 15, 15, 16, 14, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
