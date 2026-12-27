import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList17 : List (Nat × Nat) := [(11, 67), (11, 68), (11, 69), (11, 70)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK17 : ∀ t ∈ rowList17, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 67 at hy
    change 2 ≤ 67*67+y*y at hL
    change 67*67+y*y ≤ 5612 at hU
    change Good 11 67 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 67 0 [16, 16, 17, 14, 14, 14, 15, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 67 12 [16, 15, 15, 15, 17, 17, 16, 16, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 34
    · exact chkR_good' (L := 10) gsOK
        (show chkR 11 gs 67 24 [15, 16, 14, 17, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 34 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 68 at hy
    change 2 ≤ 68*68+y*y at hL
    change 68*68+y*y ≤ 5612 at hU
    change Good 11 68 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 68 0 [17, 14, 15, 16, 16, 16, 15, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 68 12 [15, 18, 18, 16, 16, 16, 17, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 32
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 68 24 [17, 15, 15, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 32 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 69 at hy
    change 2 ≤ 69*69+y*y at hL
    change 69*69+y*y ≤ 5612 at hU
    change Good 11 69 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 69 0 [18, 15, 19, 16, 16, 17, 16, 17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 69 12 [16, 15, 15, 16, 17, 16, 16, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 30
    · exact chkR_good' (L := 6) gsOK
        (show chkR 11 gs 69 24 [18, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 30 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 70 at hy
    change 2 ≤ 70*70+y*y at hL
    change 70*70+y*y ≤ 5612 at hU
    change Good 11 70 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 70 0 [17, 15, 16, 16, 16, 15, 17, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 70 12 [15, 16, 16, 15, 17, 15, 16, 16, 14, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 27
    · exact chkR_good' (L := 3) gsOK
        (show chkR 11 gs 70 24 [17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 27 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
