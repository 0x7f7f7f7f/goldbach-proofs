import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList20 : List (Nat × Nat) := [(13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 25)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK20 : ∀ t ∈ rowList20, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 20 at hy
    change 2 ≤ 20*20+y*y at hL
    change 20*20+y*y ≤ 1487 at hU
    change Good 13 20 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 20 0 [16, 16, 16, 15, 15, 18, 16, 17, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 21
    · exact chkR_good' (L := 9) gsOK
        (show chkR 13 gs 20 12 [16, 16, 15, 15, 18, 16, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 21 at hy
    change 2 ≤ 21*21+y*y at hL
    change 21*21+y*y ≤ 1487 at hU
    change Good 13 21 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 21 0 [15, 17, 17, 17, 17, 16, 16, 16, 17, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 22
    · exact chkR_good' (L := 10) gsOK
        (show chkR 13 gs 21 12 [17, 18, 16, 18, 15, 16, 16, 18, 14, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 22 at hy
    change 2 ≤ 22*22+y*y at hL
    change 22*22+y*y ≤ 1487 at hU
    change Good 13 22 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 22 0 [15, 16, 16, 15, 17, 15, 14, 16, 14, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 23
    · exact chkR_good' (L := 11) gsOK
        (show chkR 13 gs 22 12 [15, 15, 17, 16, 14, 17, 16, 19, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 23 at hy
    change 2 ≤ 23*23+y*y at hL
    change 23*23+y*y ≤ 1487 at hU
    change Good 13 23 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 23 0 [17, 15, 15, 17, 16, 15, 16, 15, 16, 18, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 23 12 [17, 16, 15, 16, 15, 15, 16, 14, 18, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 24 at hy
    change 2 ≤ 24*24+y*y at hL
    change 24*24+y*y ≤ 1487 at hU
    change Good 13 24 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 24 0 [17, 16, 17, 15, 17, 15, 17, 14, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 24 12 [15, 18, 17, 14, 16, 15, 16, 15, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 25
    · exact chkR_good' (L := 1) gsOK
        (show chkR 13 gs 24 24 [18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 25 at hy
    change 2 ≤ 25*25+y*y at hL
    change 25*25+y*y ≤ 1487 at hU
    change Good 13 25 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 25 0 [15, 15, 18, 14, 15, 17, 17, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 25 12 [18, 17, 15, 15, 15, 15, 15, 17, 15, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 26
    · exact chkR_good' (L := 2) gsOK
        (show chkR 13 gs 25 24 [17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
