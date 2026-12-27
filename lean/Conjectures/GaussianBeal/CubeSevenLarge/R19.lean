import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList19 : List (Nat × Nat) := [(13, 11), (13, 12), (13, 13), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK19 : ∀ t ∈ rowList19, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 11 at hy
    change 2 ≤ 11*11+y*y at hL
    change 11*11+y*y ≤ 1487 at hU
    change Good 13 11 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 13 gs 11 0 [15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h3 : y < 12
    · exact chkR_good' (L := 9) gsOK
        (show chkR 13 gs 11 3 [15, 15, 15, 16, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 12 at hy
    change 2 ≤ 12*12+y*y at hL
    change 12*12+y*y ≤ 1487 at hU
    change Good 13 12 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 12 0 [19, 17, 15, 15, 15, 16, 17, 16, 15, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 13
    · exact chkR_good' (L := 1) gsOK
        (show chkR 13 gs 12 12 [19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 13 at hy
    change 2 ≤ 13*13+y*y at hL
    change 13*13+y*y ≤ 1487 at hU
    change Good 13 13 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 13 0 [15, 16, 15, 15, 16, 16, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 14
    · exact chkR_good' (L := 2) gsOK
        (show chkR 13 gs 13 12 [16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 14 at hy
    change 2 ≤ 14*14+y*y at hL
    change 14*14+y*y ≤ 1487 at hU
    change Good 13 14 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 14 0 [15, 15, 16, 16, 20, 15, 16, 16, 19, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 15
    · exact chkR_good' (L := 3) gsOK
        (show chkR 13 gs 14 12 [15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 15 at hy
    change 2 ≤ 15*15+y*y at hL
    change 15*15+y*y ≤ 1487 at hU
    change Good 13 15 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 15 0 [14, 15, 15, 16, 18, 15, 17, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 16
    · exact chkR_good' (L := 4) gsOK
        (show chkR 13 gs 15 12 [17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 16 at hy
    change 2 ≤ 16*16+y*y at hL
    change 16*16+y*y ≤ 1487 at hU
    change Good 13 16 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 16 0 [15, 15, 15, 16, 16, 15, 15, 16, 15, 18, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 16
    · exact chkR_good' (L := 4) gsOK
        (show chkR 13 gs 16 12 [18, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 17
    · obtain rfl : y = 16 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0), (1095, 1607, 0, 16)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 17 at hy
    change 2 ≤ 17*17+y*y at hL
    change 17*17+y*y ≤ 1487 at hU
    change Good 13 17 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 17 0 [17, 15, 17, 16, 17, 15, 15, 15, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 18
    · exact chkR_good' (L := 6) gsOK
        (show chkR 13 gs 17 12 [20, 15, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 18 at hy
    change 2 ≤ 18*18+y*y at hL
    change 18*18+y*y ≤ 1487 at hU
    change Good 13 18 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 18 0 [16, 16, 17, 16, 15, 16, 16, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 19
    · exact chkR_good' (L := 7) gsOK
        (show chkR 13 gs 18 12 [16, 16, 16, 16, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 19 at hy
    change 2 ≤ 19*19+y*y at hL
    change 19*19+y*y ≤ 1487 at hU
    change Good 13 19 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 19 0 [16, 15, 15, 16, 16, 17, 17, 16, 15, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 20
    · exact chkR_good' (L := 8) gsOK
        (show chkR 13 gs 19 12 [15, 16, 15, 15, 17, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
