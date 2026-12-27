import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList21 : List (Nat × Nat) := [(13, 26), (13, 27), (13, 28), (13, 29), (13, 30)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK21 : ∀ t ∈ rowList21, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 26 at hy
    change 2 ≤ 26*26+y*y at hL
    change 26*26+y*y ≤ 1487 at hU
    change Good 13 26 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 26 0 [15, 16, 15, 18, 15, 15, 15, 15, 16, 17, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 18
    · exact chkR_good' (L := 6) gsOK
        (show chkR 13 gs 26 12 [18, 16, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h18 : y < 19
    · obtain rfl : y = 18 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h19 : y < 27
    · exact chkR_good' (L := 8) gsOK
        (show chkR 13 gs 26 19 [16, 15, 15, 17, 14, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 27 at hy
    change 2 ≤ 27*27+y*y at hL
    change 27*27+y*y ≤ 1487 at hU
    change Good 13 27 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 13
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 27 1 [17, 17, 16, 16, 16, 16, 15, 14, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h13 : y < 25
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 27 13 [17, 20, 14, 16, 15, 20, 17, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 28
    · exact chkR_good' (L := 3) gsOK
        (show chkR 13 gs 27 25 [16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 28 at hy
    change 2 ≤ 28*28+y*y at hL
    change 28*28+y*y ≤ 1487 at hU
    change Good 13 28 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 28 0 [17, 16, 15, 17, 16, 16, 17, 20, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 28 12 [15, 19, 17, 17, 17, 16, 16, 15, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 27
    · exact chkR_good' (L := 3) gsOK
        (show chkR 13 gs 28 24 [16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 27 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 29 at hy
    change 2 ≤ 29*29+y*y at hL
    change 29*29+y*y ≤ 1487 at hU
    change Good 13 29 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 29 0 [15, 16, 17, 17, 15, 16, 15, 15, 15, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 29 12 [15, 14, 14, 16, 17, 14, 18, 17, 14, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 26
    · exact chkR_good' (L := 2) gsOK
        (show chkR 13 gs 29 24 [16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 26 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 30 at hy
    change 2 ≤ 30*30+y*y at hL
    change 30*30+y*y ≤ 1487 at hU
    change Good 13 30 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 30 0 [16, 15, 15, 14, 15, 18, 16, 16, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 30 12 [18, 18, 15, 15, 17, 17, 14, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 25
    · exact chkR_good' (L := 1) gsOK
        (show chkR 13 gs 30 24 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 25 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
