import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList1 : List (Nat × Nat) := [(11, 16), (11, 17), (11, 18), (11, 19), (11, 20), (11, 21), (11, 22)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK1 : ∀ t ∈ rowList1, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 16 at hy
    change 2 ≤ 16*16+y*y at hL
    change 16*16+y*y ≤ 5612 at hU
    change Good 11 16 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 16 0 [16, 19, 15, 16, 16, 16, 15, 16, 17, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 16
    · exact chkR_good' (L := 4) gsOK
        (show chkR 11 gs 16 12 [15, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 17
    · obtain rfl : y = 16 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 17 at hy
    change 2 ≤ 17*17+y*y at hL
    change 17*17+y*y ≤ 5612 at hU
    change Good 11 17 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 17 0 [16, 16, 16, 15, 15, 14, 15, 14, 17, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 18
    · exact chkR_good' (L := 6) gsOK
        (show chkR 11 gs 17 12 [18, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 18 at hy
    change 2 ≤ 18*18+y*y at hL
    change 18*18+y*y ≤ 5612 at hU
    change Good 11 18 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 18 0 [14, 17, 15, 17, 16, 17, 18, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 18
    · exact chkR_good' (L := 6) gsOK
        (show chkR 11 gs 18 12 [15, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h18 : y < 19
    · obtain rfl : y = 18 := by omega
      exact good_of_flags (n := 28) gsOK [(1243, 1243, -6, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 19 at hy
    change 2 ≤ 19*19+y*y at hL
    change 19*19+y*y ≤ 5612 at hU
    change Good 11 19 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 19 0 [17, 17, 16, 17, 16, 16, 15, 15, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 20
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 19 12 [15, 15, 17, 16, 18, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 20 at hy
    change 2 ≤ 20*20+y*y at hL
    change 20*20+y*y ≤ 5612 at hU
    change Good 11 20 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 20 0 [15, 17, 17, 15, 16, 16, 15, 14, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 21
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 20 12 [16, 19, 16, 15, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 21 at hy
    change 2 ≤ 21*21+y*y at hL
    change 21*21+y*y ≤ 5612 at hU
    change Good 11 21 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 21 0 [15, 16, 17, 15, 16, 16, 17, 15, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 22
    · exact chkR_good' (L := 10) gsOK
        (show chkR 11 gs 21 12 [16, 15, 14, 15, 18, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 22 at hy
    change 2 ≤ 22*22+y*y at hL
    change 22*22+y*y ≤ 5612 at hU
    change Good 11 22 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 22 0 [15, 17, 16, 14, 15, 19, 15, 16, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 23
    · exact chkR_good' (L := 11) gsOK
        (show chkR 11 gs 22 12 [17, 15, 15, 16, 15, 15, 15, 17, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
