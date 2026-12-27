import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList12 : List (Nat × Nat) := [(11, 54), (11, 55)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK12 : ∀ t ∈ rowList12, RowGood t := by
  refine fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 54 at hy
    change 2 ≤ 54*54+y*y at hL
    change 54*54+y*y ≤ 5612 at hU
    change Good 11 54 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 54 0 [16, 19, 18, 16, 16, 16, 17, 15, 15, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 54 12 [15, 16, 15, 15, 16, 15, 15, 16, 16, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 54 24 [17, 15, 14, 15, 16, 16, 17, 16, 17, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 54 36 [17, 16, 16, 15, 17, 15, 15, 16, 15, 16, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 52
    · exact chkR_good' (L := 4) gsOK
        (show chkR 11 gs 54 48 [17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 52 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 55 at hy
    change 2 ≤ 55*55+y*y at hL
    change 55*55+y*y ≤ 5612 at hU
    change Good 11 55 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 55 0 [19, 16, 19, 14, 18, 16, 16, 16, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 55 12 [17, 18, 16, 16, 16, 19, 15, 15, 19, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 55 24 [16, 15, 19, 16, 16, 17, 16, 18, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 55 36 [17, 18, 15, 17, 16, 17, 14, 16, 17, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 51
    · exact chkR_good' (L := 3) gsOK
        (show chkR 11 gs 55 48 [17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 51 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
