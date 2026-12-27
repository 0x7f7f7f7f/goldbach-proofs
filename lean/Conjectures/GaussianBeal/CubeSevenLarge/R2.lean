import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList2 : List (Nat × Nat) := [(11, 23), (11, 24), (11, 25), (11, 26), (11, 27)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK2 : ∀ t ∈ rowList2, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 23 at hy
    change 2 ≤ 23*23+y*y at hL
    change 23*23+y*y ≤ 5612 at hU
    change Good 11 23 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 23 0 [17, 15, 15, 16, 16, 16, 17, 15, 14, 17, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 23 12 [17, 15, 19, 16, 16, 15, 15, 14, 16, 17, 20, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 24 at hy
    change 2 ≤ 24*24+y*y at hL
    change 24*24+y*y ≤ 5612 at hU
    change Good 11 24 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 24 0 [19, 17, 16, 15, 15, 15, 17, 19, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 24 12 [16, 16, 16, 17, 15, 18, 15, 17, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 25
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 24 24 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 25 at hy
    change 2 ≤ 25*25+y*y at hL
    change 25*25+y*y ≤ 5612 at hU
    change Good 11 25 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 25 0 [25, 19, 16, 15, 14, 14, 14, 17, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 25 12 [15, 16, 19, 15, 14, 15, 15, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 26
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 25 24 [16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 26 at hy
    change 2 ≤ 26*26+y*y at hL
    change 26*26+y*y ≤ 5612 at hU
    change Good 11 26 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 26 0 [19, 16, 15, 16, 16, 15, 14, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 18
    · exact chkR_good' (L := 6) gsOK
        (show chkR 11 gs 26 12 [17, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h18 : y < 19
    · obtain rfl : y = 18 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h19 : y < 27
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 26 19 [17, 17, 15, 16, 15, 15, 18, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 27 at hy
    change 2 ≤ 27*27+y*y at hL
    change 27*27+y*y ≤ 5612 at hU
    change Good 11 27 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0), (1594, 1351, 9, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 13
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 27 1 [15, 15, 18, 18, 16, 17, 20, 15, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h13 : y < 25
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 27 13 [16, 15, 15, 16, 15, 17, 19, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 28
    · exact chkR_good' (L := 3) gsOK
        (show chkR 11 gs 27 25 [15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
