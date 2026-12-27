import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList15 : List (Nat × Nat) := [(11, 61), (11, 62), (11, 63)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK15 : ∀ t ∈ rowList15, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 61 at hy
    change 2 ≤ 61*61+y*y at hL
    change 61*61+y*y ≤ 5612 at hU
    change Good 11 61 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 61 0 [15, 18, 16, 16, 15, 15, 16, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 61 12 [15, 15, 15, 16, 16, 16, 15, 14, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 61 24 [15, 16, 15, 16, 15, 15, 15, 16, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 44
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 61 36 [17, 16, 15, 16, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 44 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 62 at hy
    change 2 ≤ 62*62+y*y at hL
    change 62*62+y*y ≤ 5612 at hU
    change Good 11 62 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 62 0 [19, 16, 15, 14, 15, 18, 16, 15, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 62 12 [16, 16, 16, 15, 15, 16, 17, 17, 14, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 62 24 [17, 14, 16, 16, 16, 16, 15, 17, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 43
    · exact chkR_good' (L := 7) gsOK
        (show chkR 11 gs 62 36 [19, 15, 17, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 43 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 63 at hy
    change 2 ≤ 63*63+y*y at hL
    change 63*63+y*y ≤ 5612 at hU
    change Good 11 63 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 63 0 [16, 17, 15, 15, 17, 17, 17, 15, 17, 18, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 16
    · exact chkR_good' (L := 4) gsOK
        (show chkR 11 gs 63 12 [15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 17
    · obtain rfl : y = 16 := by omega
      exact good_of_flags (n := 28) gsOK [(1542, 863, 1, -8)]
        (by decide +kernel) (by decide +kernel)
    by_cases h17 : y < 29
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 63 17 [17, 17, 16, 19, 15, 17, 17, 15, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 41
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 63 29 [17, 15, 15, 15, 16, 15, 17, 16, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 41 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
