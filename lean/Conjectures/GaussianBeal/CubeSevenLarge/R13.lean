import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList13 : List (Nat × Nat) := [(11, 56), (11, 57)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK13 : ∀ t ∈ rowList13, RowGood t := by
  refine fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 56 at hy
    change 2 ≤ 56*56+y*y at hL
    change 56*56+y*y ≤ 5612 at hU
    change Good 11 56 y
    by_cases h0 : y < 8
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 56 0 [16, 16, 15, 18, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 9
    · obtain rfl : y = 8 := by omega
      exact good_of_flags (n := 28) gsOK [(935, 1063, -8, -4)]
        (by decide +kernel) (by decide +kernel)
    by_cases h9 : y < 21
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 56 9 [16, 15, 16, 16, 15, 15, 16, 16, 17, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h21 : y < 33
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 56 21 [15, 16, 15, 16, 15, 15, 16, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h33 : y < 45
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 56 33 [15, 17, 15, 20, 15, 16, 17, 16, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h45 : y < 50
    · exact chkR_good' (L := 5) gsOK
        (show chkR 11 gs 56 45 [14, 19, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 50 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 57 at hy
    change 2 ≤ 57*57+y*y at hL
    change 57*57+y*y ≤ 5612 at hU
    change Good 11 57 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 57 0 [15, 15, 16, 16, 17, 16, 16, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 57 12 [15, 15, 15, 17, 15, 16, 16, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 57 24 [18, 19, 16, 15, 16, 15, 14, 16, 15, 21, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 57 36 [17, 16, 16, 16, 16, 15, 17, 16, 17, 16, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 49
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 57 48 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 49 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
