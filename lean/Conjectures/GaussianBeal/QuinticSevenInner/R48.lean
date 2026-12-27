import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL48 : List Nat := [701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724]

set_option maxHeartbeats 0 in
theorem rowsOK48 : ∀ t ∈ rowsL48, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 701
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 701 0 [17, 15, 16, 15, 17, 18, 15, 16, 15, 16, 16, 16, 16, 16, 15, 16, 15, 14, 16, 14, 14, 18, 16, 17, 14, 16, 15, 15, 17, 16, 14, 16, 13, 15, 16, 14, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 701 40 [18, 16, 14, 15, 17, 16, 18, 16, 16, 15, 17, 15, 14, 15, 16, 14, 17, 16, 16, 16, 14, 17, 15, 14, 17, 17, 16, 15, 20, 15, 13, 17, 16, 16, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 701 80 [15, 14, 16, 17, 16, 17, 15, 15, 18, 16, 14, 14, 17, 14, 17, 17, 16, 16, 15, 16, 19, 18, 15, 14, 17, 18, 16, 16, 16, 16, 15, 18, 17, 15, 16, 19, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 701 120 [19, 15, 17, 15, 16, 17, 17, 17, 15, 16, 17, 14, 16, 17, 17, 16, 15, 15, 16, 18, 15, 15, 19, 16, 17, 15, 16, 14, 16, 15, 20, 16, 16, 14, 14, 16, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 182
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 701 160 [16, 17, 16, 15, 16, 17, 14, 15, 15, 18, 18, 16, 15, 15, 15, 15, 16, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 182 * 182 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 702
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 702 0 [21, 15, 15, 17, 16, 15, 18, 15, 16, 14, 19, 15, 16, 15, 15, 15, 15, 15, 16, 16, 13, 17, 15, 16, 16, 16, 17, 16, 15, 16, 16, 14, 15, 15, 17, 15, 18, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 702 40 [15, 15, 16, 15, 16, 19, 15, 20, 16, 17, 15, 16, 14, 16, 18, 15, 16, 16, 16, 16, 14, 18, 14, 17, 15, 16, 15, 16, 15, 15, 14, 15, 16, 14, 17, 17, 15, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 702 80 [15, 15, 15, 16, 18, 14, 15, 14, 15, 15, 16, 15, 15, 15, 18, 18, 15, 14, 16, 15, 16, 17, 18, 16, 15, 17, 16, 15, 16, 16, 15, 18, 17, 17, 14, 17, 18, 14, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 702 120 [18, 15, 15, 14, 15, 15, 15, 15, 15, 17, 18, 16, 15, 16, 16, 18, 14, 17, 16, 16, 15, 14, 14, 16, 17, 16, 15, 15, 15, 16, 17, 15, 15, 15, 15, 15, 16, 13, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 178
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 702 160 [18, 18, 15, 14, 16, 14, 17, 15, 20, 16, 16, 17, 18, 19, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 178 * 178 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 703
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 703 0 [16, 17, 15, 15, 15, 17, 16, 14, 16, 16, 16, 15, 16, 15, 16, 18, 15, 16, 15, 15, 16, 15, 17, 15, 16, 17, 15, 16, 15, 22, 14, 18, 18, 15, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 703 40 [16, 15, 17, 16, 17, 17, 21, 18, 16, 16, 15, 16, 15, 15, 15, 17, 17, 15, 14, 15, 17, 16, 16, 16, 16, 15, 16, 17, 15, 19, 16, 15, 15, 14, 15, 17, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 703 80 [17, 15, 13, 16, 17, 17, 15, 15, 15, 14, 17, 13, 15, 16, 17, 16, 17, 16, 17, 15, 16, 17, 15, 16, 15, 15, 16, 15, 16, 15, 15, 16, 15, 17, 15, 15, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 703 120 [15, 16, 15, 16, 15, 14, 16, 15, 16, 16, 16, 16, 15, 16, 15, 15, 16, 16, 16, 16, 16, 16, 17, 15, 15, 19, 16, 15, 16, 16, 15, 15, 16, 16, 17, 16, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 174
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 703 160 [15, 17, 16, 14, 15, 15, 17, 16, 16, 15, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 174 * 174 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 704
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 704 0 [18, 15, 16, 14, 15, 17, 15, 15, 17, 16, 15, 16, 15, 15, 17, 15, 16, 17, 17, 14, 17, 16, 16, 15, 15, 14, 17, 16, 18, 15, 15, 18, 14, 17, 16, 17, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 704 40 [18, 17, 15, 16, 15, 19, 17, 14, 15, 16, 15, 17, 15, 17, 13, 16, 15, 16, 16, 14, 15, 19, 15, 15, 15, 15, 15, 20, 14, 16, 14, 16, 15, 17, 14, 16, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 704 80 [15, 15, 17, 16, 14, 15, 16, 15, 17, 17, 18, 15, 16, 15, 16, 15, 16, 17, 14, 14, 15, 15, 16, 16, 18, 16, 16, 15, 14, 15, 15, 16, 19, 15, 16, 17, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 128
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 704 120 [16, 18, 18, 14, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 129
    · obtain rfl : y = 128 := by omega
      exact good_of_flags (n := 16) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h129 : y < 169
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 704 129 [15, 15, 14, 15, 15, 16, 17, 15, 16, 15, 15, 19, 16, 15, 16, 16, 15, 15, 15, 17, 19, 16, 18, 16, 15, 15, 16, 16, 15, 17, 16, 15, 21, 16, 17, 15, 17, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 170
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 704 169 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 170 * 170 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 705
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 705 0 [19, 16, 16, 14, 15, 16, 16, 14, 15, 14, 15, 18, 15, 16, 15, 16, 16, 19, 15, 17, 16, 15, 16, 16, 14, 14, 16, 14, 16, 16, 16, 15, 16, 16, 17, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 705 40 [18, 15, 17, 17, 15, 16, 17, 15, 14, 15, 15, 16, 15, 14, 17, 17, 16, 15, 15, 15, 17, 17, 15, 16, 14, 15, 16, 16, 15, 15, 14, 17, 16, 15, 16, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 705 80 [16, 15, 17, 16, 18, 17, 16, 16, 14, 15, 17, 15, 16, 17, 16, 14, 15, 16, 15, 17, 16, 17, 15, 14, 14, 18, 14, 18, 15, 17, 16, 15, 16, 15, 14, 16, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 705 120 [19, 16, 17, 14, 16, 15, 15, 16, 17, 15, 15, 16, 18, 17, 16, 14, 15, 16, 15, 18, 14, 17, 16, 16, 16, 16, 15, 15, 17, 16, 16, 18, 16, 15, 15, 16, 13, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 166
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 705 160 [16, 18, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 166 * 166 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 706
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 706 0 [19, 16, 15, 16, 16, 17, 16, 15, 14, 15, 17, 15, 17, 14, 16, 17, 16, 16, 14, 14, 17, 18, 17, 15, 18, 15, 13, 17, 17, 15, 16, 18, 14, 16, 15, 15, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 706 40 [18, 17, 16, 14, 15, 15, 15, 15, 18, 15, 15, 17, 16, 18, 18, 17, 17, 15, 16, 15, 16, 16, 15, 17, 14, 18, 16, 18, 14, 16, 19, 16, 18, 15, 18, 17, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 706 80 [15, 16, 15, 16, 14, 17, 18, 13, 15, 16, 16, 15, 14, 16, 16, 16, 14, 16, 17, 15, 16, 17, 19, 17, 16, 18, 15, 15, 15, 15, 15, 16, 18, 14, 16, 17, 18, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 706 120 [16, 18, 14, 16, 15, 14, 18, 16, 18, 17, 15, 15, 16, 15, 16, 15, 20, 13, 17, 16, 16, 16, 14, 19, 16, 16, 16, 16, 13, 16, 17, 15, 15, 16, 16, 17, 18, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 161
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 706 160 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 161 * 161 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 707
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 707 0 [19, 17, 17, 15, 19, 15, 17, 16, 17, 15, 15, 16, 16, 17, 15, 15, 18, 15, 16, 15, 15, 17, 15, 14, 14, 14, 15, 15, 15, 15, 15, 17, 14, 16, 15, 14, 16, 13, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 707 40 [17, 14, 16, 15, 17, 15, 16, 14, 17, 16, 15, 16, 15, 16, 19, 15, 18, 15, 15, 16, 16, 16, 16, 19, 16, 18, 15, 15, 17, 15, 15, 18, 15, 15, 17, 16, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 707 80 [14, 18, 17, 17, 13, 16, 14, 16, 15, 16, 14, 16, 16, 16, 17, 16, 15, 17, 15, 14, 14, 15, 17, 15, 17, 16, 17, 15, 15, 18, 15, 17, 15, 16, 16, 16, 17, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 157
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 707 120 [16, 15, 19, 16, 16, 14, 15, 17, 15, 15, 17, 15, 15, 16, 16, 19, 17, 17, 17, 16, 16, 17, 15, 16, 17, 15, 15, 15, 14, 18, 17, 15, 15, 16, 14, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 157 * 157 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 708
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 708 0 [19, 15, 16, 18, 14, 18, 17, 17, 16, 16, 16, 17, 14, 18, 15, 15, 16, 16, 19, 15, 17, 16, 16, 18, 15, 14, 16, 16, 16, 17, 16, 16, 15, 15, 15, 17, 14, 14, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 708 40 [16, 15, 14, 17, 14, 16, 15, 15, 15, 15, 16, 16, 15, 15, 16, 15, 16, 15, 16, 14, 15, 15, 14, 16, 17, 15, 16, 15, 15, 19, 15, 15, 16, 17, 15, 18, 19, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 708 80 [16, 16, 15, 15, 15, 15, 16, 17, 15, 16, 16, 17, 15, 16, 16, 15, 15, 14, 15, 18, 15, 20, 15, 16, 17, 17, 16, 15, 17, 18, 16, 16, 16, 16, 17, 15, 15, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 152
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 708 120 [16, 17, 18, 19, 16, 19, 14, 17, 15, 17, 16, 14, 16, 17, 15, 14, 15, 15, 16, 16, 15, 18, 15, 14, 15, 17, 16, 16, 17, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 152 * 152 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 709
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 709 0 [21, 14, 15, 15, 17, 16, 18, 15, 15, 16, 16, 18, 17, 17, 15, 16, 15, 15, 17, 16, 15, 17, 16, 16, 15, 14, 15, 19, 20, 15, 18, 16, 16, 18, 16, 16, 13, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 709 40 [15, 15, 15, 15, 16, 15, 14, 16, 16, 16, 14, 15, 16, 15, 14, 16, 16, 17, 15, 13, 14, 18, 14, 15, 16, 15, 17, 16, 16, 13, 16, 16, 15, 17, 14, 16, 17, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 709 80 [17, 17, 16, 16, 15, 16, 14, 15, 16, 17, 17, 18, 17, 17, 15, 18, 17, 15, 15, 15, 17, 15, 15, 15, 16, 15, 16, 15, 21, 15, 15, 16, 16, 17, 15, 17, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 147
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 709 120 [15, 15, 17, 15, 16, 15, 17, 18, 16, 15, 14, 16, 14, 15, 16, 15, 18, 14, 16, 18, 16, 14, 16, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 147 * 147 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 710
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 710 0 [15, 16, 16, 16, 15, 15, 14, 15, 18, 15, 16, 16, 15, 17, 13, 15, 17, 19, 14, 17, 15, 16, 15, 18, 17, 15, 15, 20, 16, 17, 14, 16, 18, 16, 17, 16, 16, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 710 40 [15, 14, 16, 14, 20, 16, 15, 14, 16, 14, 18, 16, 14, 16, 18, 17, 15, 15, 14, 16, 15, 18, 15, 15, 14, 16, 14, 14, 16, 17, 14, 14, 15, 16, 17, 14, 20, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 710 80 [15, 16, 15, 17, 17, 15, 15, 17, 16, 17, 16, 18, 17, 17, 16, 20, 15, 16, 16, 16, 14, 15, 16, 15, 14, 17, 15, 16, 15, 16, 16, 16, 14, 14, 14, 15, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 143
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 710 120 [16, 15, 16, 15, 15, 15, 15, 14, 13, 16, 14, 17, 15, 17, 17, 15, 14, 17, 15, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 143 * 143 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 711
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 711 0 [19, 14, 16, 14, 15, 16, 15, 16, 16, 17, 16, 16, 15, 15, 14, 16, 15, 17, 16, 15, 17, 16, 16, 15, 19, 15, 15, 16, 17, 15, 16, 18, 16, 15, 16, 16, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 711 40 [15, 15, 14, 15, 15, 18, 16, 15, 15, 16, 16, 16, 17, 15, 16, 15, 15, 15, 15, 15, 15, 15, 15, 16, 14, 17, 15, 16, 16, 15, 15, 16, 15, 16, 16, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 711 80 [18, 15, 14, 17, 17, 14, 17, 16, 16, 18, 19, 16, 15, 14, 15, 15, 19, 16, 15, 16, 16, 17, 15, 15, 16, 17, 16, 16, 15, 14, 16, 15, 16, 16, 16, 14, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 137
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 711 120 [16, 16, 16, 16, 15, 18, 16, 16, 15, 16, 16, 17, 17, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 137 * 137 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 712
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 712 0 [17, 18, 14, 17, 17, 15, 16, 15, 14, 15, 15, 17, 15, 14, 15, 18, 17, 15, 15, 16, 17, 16, 15, 18, 16, 15, 15, 16, 16, 19, 16, 15, 18, 14, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 712 40 [14, 18, 15, 16, 16, 15, 17, 20, 15, 18, 16, 15, 18, 17, 16, 16, 16, 15, 17, 15, 16, 17, 16, 15, 15, 16, 17, 18, 16, 18, 17, 16, 16, 17, 16, 14, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 712 80 [15, 15, 17, 16, 18, 18, 15, 15, 15, 17, 15, 15, 16, 18, 16, 15, 17, 15, 17, 17, 17, 15, 14, 16, 15, 18, 15, 16, 16, 16, 16, 15, 15, 15, 15, 16, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 132
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 712 120 [15, 16, 14, 17, 15, 16, 15, 16, 17, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 132 * 132 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 713
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 713 0 [14, 15, 15, 17, 17, 17, 15, 15, 14, 15, 15, 16, 16, 16, 16, 16, 14, 18, 14, 14, 18, 15, 15, 17, 16, 16, 16, 17, 14, 16, 18, 15, 19, 16, 15, 16, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 713 40 [15, 16, 14, 16, 16, 15, 17, 16, 17, 17, 17, 15, 14, 15, 16, 18, 16, 15, 16, 16, 15, 14, 15, 16, 16, 16, 17, 16, 16, 17, 14, 16, 17, 16, 16, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 713 80 [15, 15, 16, 15, 18, 16, 14, 18, 15, 17, 18, 16, 15, 16, 20, 16, 14, 16, 16, 14, 16, 16, 16, 15, 17, 18, 17, 17, 15, 16, 19, 15, 15, 15, 15, 17, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 127
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 713 120 [15, 16, 15, 20, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 127 * 127 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 714
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 714 0 [17, 16, 14, 16, 15, 17, 16, 18, 15, 15, 16, 14, 16, 18, 17, 16, 16, 14, 16, 15, 15, 16, 18, 15, 16, 17, 16, 14, 15, 16, 16, 15, 17, 17, 15, 16, 19, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 714 40 [15, 15, 16, 16, 17, 16, 19, 14, 16, 14, 14, 22, 16, 16, 15, 16, 16, 15, 15, 16, 16, 18, 15, 15, 15, 14, 14, 16, 16, 15, 17, 15, 14, 16, 17, 15, 16, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 714 80 [16, 17, 17, 14, 14, 17, 17, 15, 14, 16, 18, 15, 16, 15, 16, 16, 17, 17, 15, 16, 15, 17, 15, 15, 16, 15, 15, 16, 17, 16, 16, 18, 15, 19, 18, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 121
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 714 120 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 121 * 121 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 715
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 715 0 [15, 15, 16, 14, 17, 16, 17, 15, 15, 16, 15, 16, 14, 17, 15, 16, 14, 18, 15, 15, 15, 16, 18, 17, 15, 14, 17, 15, 17, 16, 14, 15, 17, 15, 17, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 715 40 [15, 14, 18, 14, 17, 14, 15, 15, 17, 16, 17, 14, 15, 16, 19, 15, 17, 17, 15, 16, 15, 16, 16, 19, 14, 17, 18, 14, 14, 16, 15, 15, 17, 16, 21, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 115
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 715 80 [16, 15, 15, 15, 15, 20, 18, 16, 17, 18, 16, 14, 16, 16, 18, 16, 16, 15, 17, 15, 17, 15, 15, 17, 14, 15, 17, 16, 18, 17, 17, 21, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 115 * 115 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 716
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 716 0 [17, 15, 15, 16, 17, 15, 16, 16, 17, 17, 16, 15, 16, 15, 16, 14, 18, 14, 17, 14, 19, 17, 17, 15, 17, 19, 16, 14, 16, 15, 15, 18, 17, 16, 16, 15, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 716 40 [15, 17, 17, 17, 14, 16, 15, 16, 15, 16, 15, 16, 15, 16, 16, 17, 18, 17, 16, 16, 14, 15, 16, 16, 15, 16, 15, 14, 15, 18, 16, 15, 16, 16, 16, 15, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 108
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 716 80 [16, 16, 16, 18, 15, 17, 16, 17, 19, 16, 15, 19, 17, 17, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 108 * 108 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 717
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 717 0 [19, 13, 14, 18, 18, 20, 14, 19, 14, 16, 15, 15, 18, 14, 15, 17, 14, 15, 17, 15, 16, 15, 15, 15, 14, 15, 15, 15, 14, 15, 16, 16, 18, 20, 16, 14, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 717 40 [15, 19, 17, 17, 15, 15, 16, 15, 15, 16, 14, 17, 15, 16, 15, 15, 17, 17, 18, 16, 16, 16, 16, 15, 16, 16, 16, 16, 19, 15, 15, 14, 16, 18, 19, 18, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 101
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 717 80 [16, 17, 15, 20, 15, 14, 17, 14, 17, 16, 15, 16, 15, 18, 16, 16, 14, 16, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 101 * 101 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 718
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 718 0 [16, 16, 15, 16, 16, 15, 16, 17, 17, 17, 15, 16, 17, 15, 16, 14, 16, 15, 15, 17, 16, 18, 15, 16, 16, 15, 15, 18, 17, 17, 14, 14, 16, 14, 14, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 718 40 [15, 15, 15, 16, 18, 16, 15, 16, 15, 14, 16, 16, 18, 16, 16, 15, 18, 17, 16, 15, 17, 18, 16, 15, 16, 16, 15, 17, 17, 16, 15, 16, 17, 16, 14, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 94
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 718 80 [15, 16, 14, 17, 16, 15, 15, 16, 15, 14, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 94 * 94 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 719
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 719 0 [16, 15, 15, 15, 16, 16, 15, 17, 18, 17, 16, 15, 17, 17, 16, 16, 18, 14, 16, 17, 16, 15, 16, 15, 16, 17, 15, 18, 14, 14, 15, 17, 15, 15, 17, 19, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 719 40 [17, 16, 18, 16, 15, 17, 16, 15, 17, 16, 15, 16, 17, 17, 17, 15, 14, 18, 16, 15, 16, 16, 16, 16, 14, 17, 17, 15, 15, 18, 16, 14, 15, 19, 15, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 86
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 719 80 [16, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 86 * 86 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 720
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 720 0 [19, 18, 16, 16, 15, 17, 16, 15, 17, 15, 16, 15, 15, 16, 14, 14, 14, 16, 17, 16, 15, 15, 15, 17, 17, 17, 15, 15, 16, 17, 16, 15, 19, 16, 15, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 77
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 720 40 [18, 17, 17, 17, 14, 15, 16, 16, 16, 15, 15, 14, 16, 17, 15, 15, 17, 16, 16, 16, 15, 15, 18, 15, 16, 16, 15, 18, 15, 18, 16, 15, 20, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 77 * 77 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 721
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 721 0 [16, 20, 15, 15, 16, 15, 16, 17, 17, 15, 15, 17, 19, 17, 16, 15, 16, 14, 16, 16, 16, 15, 18, 16, 16, 15, 14, 15, 14, 17, 17, 17, 16, 15, 15, 15, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 67
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 721 40 [17, 16, 16, 16, 15, 15, 14, 18, 15, 15, 16, 16, 15, 15, 15, 15, 17, 18, 17, 19, 18, 15, 15, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 67 * 67 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 722
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 722 0 [17, 15, 16, 15, 15, 14, 16, 18, 15, 17, 16, 16, 15, 15, 17, 15, 16, 16, 20, 15, 16, 16, 17, 15, 18, 18, 15, 17, 16, 16, 16, 15, 16, 19, 17, 16, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 55
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 722 40 [15, 17, 19, 17, 18, 15, 16, 16, 16, 17, 18, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 55 * 55 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 723
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 723 0 [18, 15, 16, 16, 15, 17, 16, 16, 18, 15, 17, 16, 16, 17, 18, 17, 14, 16, 14, 17, 16, 16, 15, 16, 18, 19, 14, 14, 14, 15, 15, 14, 18, 17, 15, 15, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 40 * 40 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 724
    intro y hy hN
    by_cases h0 : y < 11
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 724 0 [17, 17, 17, 17, 17, 17, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 11 * 11 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
