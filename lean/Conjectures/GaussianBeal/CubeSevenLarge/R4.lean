import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList4 : List (Nat × Nat) := [(11, 32), (11, 33), (11, 34), (11, 35)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK4 : ∀ t ∈ rowList4, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 32 at hy
    change 2 ≤ 32*32+y*y at hL
    change 32*32+y*y ≤ 5612 at hU
    change Good 11 32 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 32 0 [15, 15, 16, 15, 16, 17, 16, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 32 12 [17, 15, 15, 14, 15, 16, 17, 16, 15, 23, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 33
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 32 24 [16, 18, 17, 15, 15, 17, 15, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 33 at hy
    change 2 ≤ 33*33+y*y at hL
    change 33*33+y*y ≤ 5612 at hU
    change Good 11 33 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 33 0 [17, 15, 16, 16, 17, 16, 15, 16, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 33 12 [16, 14, 15, 14, 18, 18, 15, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 34
    · exact chkR_good' (L := 10) gsOK
        (show chkR 11 gs 33 24 [18, 14, 18, 18, 15, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 34 at hy
    change 2 ≤ 34*34+y*y at hL
    change 34*34+y*y ≤ 5612 at hU
    change Good 11 34 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 34 0 [17, 14, 16, 16, 16, 15, 20, 16, 14, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 34 12 [15, 16, 17, 16, 18, 15, 17, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 35
    · exact chkR_good' (L := 11) gsOK
        (show chkR 11 gs 34 24 [15, 15, 20, 17, 16, 16, 18, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 35 at hy
    change 2 ≤ 35*35+y*y at hL
    change 35*35+y*y ≤ 5612 at hU
    change Good 11 35 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 35 0 [21, 15, 16, 16, 14, 17, 15, 16, 16, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 35 12 [18, 15, 14, 17, 14, 15, 15, 17, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 35 24 [18, 14, 18, 17, 17, 15, 14, 16, 15, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
