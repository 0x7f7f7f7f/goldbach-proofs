import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL47 : List Nat := [682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700]

set_option maxHeartbeats 0 in
theorem rowsOK47 : ∀ t ∈ rowsL47, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 682
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 682 0 [16, 15, 16, 16, 16, 15, 16, 16, 15, 16, 15, 15, 14, 15, 17, 15, 16, 15, 16, 15, 15, 15, 16, 15, 16, 15, 16, 17, 17, 16, 16, 18, 18, 17, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 682 40 [15, 15, 19, 16, 16, 15, 15, 17, 15, 15, 16, 18, 15, 15, 15, 16, 14, 15, 15, 18, 15, 15, 16, 14, 14, 17, 19, 18, 13, 17, 15, 16, 14, 15, 16, 15, 19, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 682 80 [15, 17, 15, 15, 15, 19, 15, 15, 17, 17, 15, 17, 16, 16, 17, 18, 15, 14, 16, 16, 17, 14, 17, 17, 15, 15, 17, 16, 16, 14, 15, 14, 17, 15, 15, 16, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 682 120 [16, 16, 16, 15, 15, 14, 16, 16, 14, 14, 15, 14, 16, 15, 15, 15, 18, 15, 16, 15, 17, 15, 16, 14, 16, 18, 17, 16, 17, 18, 15, 16, 16, 15, 15, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 682 160 [17, 17, 15, 16, 17, 16, 15, 16, 15, 16, 16, 17, 15, 17, 14, 15, 16, 14, 16, 16, 15, 15, 18, 14, 15, 16, 19, 15, 14, 15, 14, 16, 16, 16, 15, 15, 16, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 682 200 [15, 15, 15, 16, 15, 17, 15, 16, 16, 16, 16, 15, 15, 16, 18, 15, 17, 17, 17, 15, 15, 18, 17, 18, 16, 16, 18, 16, 15, 15, 16, 15, 15, 15, 16, 14, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 244
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 682 240 [15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 244 * 244 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 683
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 683 0 [14, 15, 15, 16, 14, 17, 14, 16, 16, 16, 17, 15, 15, 16, 15, 16, 17, 13, 16, 17, 15, 16, 14, 15, 16, 16, 17, 14, 17, 15, 14, 15, 15, 17, 16, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 683 40 [16, 17, 18, 15, 15, 16, 20, 16, 15, 16, 15, 16, 15, 17, 16, 20, 15, 16, 16, 15, 21, 15, 16, 14, 17, 17, 16, 17, 16, 15, 16, 14, 16, 15, 16, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 683 80 [17, 15, 18, 16, 18, 15, 16, 17, 17, 16, 15, 17, 15, 15, 17, 14, 16, 16, 16, 19, 16, 16, 14, 17, 17, 15, 17, 17, 14, 19, 15, 17, 15, 14, 16, 15, 14, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 683 120 [16, 16, 17, 15, 14, 17, 15, 16, 17, 16, 16, 15, 15, 16, 14, 16, 14, 15, 17, 15, 17, 16, 16, 16, 16, 15, 15, 20, 15, 16, 20, 16, 18, 16, 15, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 683 160 [17, 17, 15, 15, 16, 14, 15, 14, 18, 18, 15, 14, 18, 16, 14, 14, 15, 17, 16, 15, 15, 14, 17, 15, 15, 14, 16, 15, 17, 15, 16, 15, 16, 15, 15, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 683 200 [13, 17, 15, 15, 17, 16, 17, 16, 16, 14, 15, 19, 17, 17, 18, 15, 15, 16, 15, 17, 15, 15, 15, 16, 18, 15, 17, 13, 16, 15, 14, 17, 15, 15, 14, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 241
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 683 240 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 241 * 241 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 684
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 684 0 [17, 14, 16, 16, 20, 16, 16, 17, 19, 15, 17, 17, 17, 15, 20, 15, 15, 15, 15, 16, 16, 17, 15, 16, 15, 15, 14, 18, 16, 16, 16, 15, 16, 14, 15, 16, 18, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 684 40 [14, 17, 15, 15, 15, 15, 17, 15, 16, 18, 16, 16, 17, 15, 18, 17, 17, 16, 15, 17, 21, 16, 18, 18, 15, 16, 15, 15, 15, 18, 17, 16, 16, 16, 15, 13, 17, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 684 80 [16, 16, 15, 15, 17, 15, 17, 16, 15, 13, 15, 15, 15, 16, 15, 15, 17, 15, 16, 17, 18, 15, 15, 15, 15, 18, 15, 17, 15, 14, 19, 16, 15, 16, 15, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 684 120 [15, 16, 17, 15, 15, 16, 17, 16, 15, 17, 17, 15, 16, 14, 16, 16, 13, 15, 16, 16, 18, 17, 16, 17, 15, 15, 15, 20, 15, 16, 15, 16, 16, 17, 14, 14, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 684 160 [14, 15, 15, 16, 15, 14, 17, 16, 15, 15, 14, 15, 15, 15, 19, 15, 15, 15, 14, 15, 16, 17, 15, 16, 15, 18, 15, 16, 14, 16, 15, 16, 15, 17, 16, 15, 16, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 238
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 684 200 [14, 15, 16, 15, 16, 19, 15, 16, 16, 16, 15, 15, 16, 19, 16, 14, 14, 15, 14, 17, 16, 15, 16, 19, 17, 16, 16, 15, 16, 15, 14, 16, 19, 17, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 238 * 238 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 685
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 685 0 [17, 17, 16, 15, 17, 17, 15, 17, 16, 16, 17, 17, 14, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 16, 14, 15, 14, 15, 18, 16, 15, 14, 18, 15, 16, 14, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 685 40 [15, 15, 16, 14, 15, 15, 17, 19, 16, 15, 16, 16, 16, 15, 16, 16, 17, 17, 17, 16, 16, 15, 15, 16, 15, 16, 15, 16, 16, 18, 17, 17, 20, 15, 15, 16, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 685 80 [15, 16, 16, 15, 15, 15, 15, 16, 14, 13, 16, 14, 15, 17, 15, 15, 17, 14, 16, 17, 14, 15, 15, 22, 17, 16, 14, 14, 17, 14, 15, 16, 17, 18, 15, 16, 16, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 685 120 [15, 17, 17, 16, 16, 15, 16, 14, 15, 18, 15, 16, 15, 18, 17, 17, 17, 15, 16, 18, 15, 16, 15, 16, 15, 16, 16, 14, 18, 16, 15, 16, 15, 15, 15, 17, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 685 160 [15, 15, 19, 15, 15, 16, 16, 15, 15, 17, 17, 17, 16, 16, 15, 18, 16, 15, 14, 16, 18, 17, 16, 16, 16, 15, 17, 20, 15, 16, 16, 15, 19, 16, 16, 15, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 235
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 685 200 [17, 16, 17, 19, 16, 14, 15, 16, 18, 16, 17, 15, 16, 16, 15, 16, 16, 16, 17, 15, 15, 16, 16, 15, 16, 16, 16, 16, 16, 16, 18, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 235 * 235 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 686
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 686 0 [16, 15, 14, 16, 16, 16, 14, 15, 15, 19, 15, 15, 15, 17, 18, 15, 17, 18, 16, 15, 16, 15, 15, 15, 15, 15, 15, 15, 15, 17, 14, 15, 16, 15, 14, 16, 14, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 686 40 [16, 15, 16, 16, 18, 16, 18, 14, 17, 16, 15, 16, 17, 14, 16, 15, 18, 15, 16, 15, 14, 18, 14, 15, 16, 15, 16, 15, 17, 16, 17, 15, 15, 15, 16, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 686 80 [16, 16, 17, 16, 15, 14, 17, 15, 15, 14, 16, 17, 17, 16, 15, 14, 15, 15, 16, 15, 16, 16, 18, 16, 16, 17, 16, 17, 15, 15, 16, 14, 16, 15, 14, 17, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 686 120 [18, 15, 17, 16, 15, 16, 15, 19, 16, 15, 15, 17, 21, 15, 17, 16, 16, 16, 15, 16, 17, 15, 16, 17, 16, 15, 14, 16, 15, 15, 15, 15, 15, 15, 16, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 686 160 [16, 17, 18, 16, 19, 19, 16, 21, 16, 15, 17, 16, 15, 16, 16, 16, 15, 15, 17, 16, 17, 15, 15, 17, 17, 16, 15, 17, 18, 15, 17, 14, 15, 15, 16, 14, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 232
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 686 200 [16, 14, 15, 19, 15, 15, 15, 15, 15, 15, 16, 15, 15, 16, 15, 16, 16, 17, 14, 18, 15, 18, 17, 16, 17, 14, 16, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 232 * 232 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 687
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 687 0 [15, 14, 18, 15, 17, 16, 16, 16, 16, 14, 16, 17, 15, 15, 15, 16, 17, 15, 17, 17, 18, 16, 16, 14, 17, 17, 18, 17, 15, 16, 16, 15, 17, 16, 15, 20, 18, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 687 40 [17, 20, 17, 16, 14, 15, 16, 16, 14, 15, 15, 17, 14, 17, 15, 15, 16, 16, 14, 16, 14, 13, 15, 15, 15, 21, 16, 16, 16, 15, 14, 16, 16, 18, 15, 16, 15, 15, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 687 80 [15, 14, 15, 18, 15, 15, 17, 16, 16, 16, 15, 16, 16, 15, 16, 14, 17, 19, 19, 17, 16, 17, 18, 14, 16, 17, 15, 15, 15, 15, 18, 18, 15, 16, 16, 16, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 687 120 [15, 17, 14, 15, 15, 16, 16, 16, 16, 16, 17, 18, 17, 16, 14, 16, 17, 16, 17, 16, 16, 14, 19, 15, 15, 15, 16, 16, 16, 15, 17, 16, 14, 16, 16, 16, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 687 160 [16, 16, 15, 17, 14, 15, 15, 15, 15, 16, 14, 16, 16, 16, 15, 17, 14, 15, 15, 14, 17, 15, 14, 15, 17, 16, 14, 15, 15, 15, 15, 19, 16, 15, 16, 17, 15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 229
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 687 200 [15, 18, 16, 17, 19, 15, 15, 17, 16, 14, 15, 17, 16, 16, 16, 18, 17, 14, 17, 17, 17, 16, 17, 15, 15, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 229 * 229 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 688
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 688 0 [15, 14, 14, 15, 15, 17, 15, 15, 17, 16, 18, 15, 16, 15, 15, 15, 18, 16, 15, 16, 21, 15, 15, 16, 16, 17, 15, 15, 15, 16, 15, 14, 15, 16, 15, 16, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 688 40 [17, 15, 17, 16, 16, 16, 14, 17, 17, 17, 17, 16, 14, 15, 14, 15, 16, 15, 17, 18, 16, 15, 16, 15, 14, 15, 19, 15, 17, 17, 16, 17, 15, 15, 15, 15, 16, 14, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 688 80 [17, 16, 17, 17, 16, 15, 16, 16, 16, 17, 17, 17, 18, 16, 16, 17, 15, 15, 16, 15, 17, 16, 16, 18, 16, 16, 17, 15, 16, 15, 15, 16, 16, 15, 16, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 688 120 [16, 18, 15, 15, 15, 14, 14, 15, 16, 15, 14, 17, 15, 16, 14, 16, 18, 14, 15, 19, 17, 19, 15, 16, 16, 16, 15, 17, 18, 16, 15, 19, 15, 16, 17, 14, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 688 160 [15, 16, 16, 15, 17, 16, 16, 15, 16, 18, 16, 15, 15, 17, 16, 16, 18, 14, 16, 15, 17, 15, 15, 16, 15, 16, 19, 15, 16, 16, 16, 14, 17, 17, 15, 14, 17, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 226
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 688 200 [16, 15, 16, 14, 16, 14, 14, 16, 16, 15, 16, 14, 18, 15, 15, 16, 15, 17, 16, 16, 15, 14, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 226 * 226 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 689
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 689 0 [19, 14, 16, 16, 15, 17, 17, 15, 16, 16, 15, 15, 16, 17, 16, 17, 16, 16, 16, 15, 16, 16, 17, 18, 17, 16, 16, 15, 15, 15, 15, 16, 18, 16, 16, 14, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 689 40 [17, 17, 15, 16, 16, 17, 15, 15, 15, 17, 15, 16, 16, 17, 17, 17, 15, 14, 15, 15, 14, 15, 15, 17, 16, 17, 17, 17, 15, 16, 16, 17, 16, 17, 16, 16, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 689 80 [15, 17, 17, 14, 16, 16, 15, 18, 15, 15, 15, 16, 16, 15, 19, 16, 16, 15, 17, 16, 13, 15, 15, 16, 17, 15, 17, 16, 16, 18, 18, 16, 15, 15, 17, 19, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 689 120 [16, 16, 15, 16, 15, 14, 15, 15, 17, 14, 18, 15, 17, 14, 15, 16, 17, 15, 16, 17, 17, 14, 16, 15, 16, 19, 18, 14, 14, 15, 15, 16, 14, 15, 16, 16, 14, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 689 160 [18, 15, 16, 16, 17, 15, 15, 17, 16, 15, 16, 18, 15, 17, 14, 16, 17, 18, 18, 16, 17, 15, 14, 15, 15, 15, 15, 16, 16, 17, 18, 16, 21, 15, 15, 17, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 223
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 689 200 [16, 21, 15, 16, 16, 16, 17, 16, 18, 14, 16, 17, 17, 15, 15, 17, 15, 14, 15, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 223 * 223 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 690
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 690 0 [15, 15, 16, 16, 17, 17, 15, 14, 19, 15, 14, 17, 14, 18, 14, 15, 17, 18, 14, 14, 15, 18, 15, 16, 15, 14, 17, 18, 14, 16, 15, 15, 15, 14, 16, 16, 19, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 690 40 [17, 15, 14, 15, 16, 15, 16, 15, 19, 16, 16, 15, 16, 15, 19, 18, 18, 16, 19, 15, 16, 15, 16, 16, 17, 18, 16, 16, 14, 17, 15, 16, 17, 15, 17, 17, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 690 80 [14, 15, 17, 16, 15, 15, 16, 16, 15, 15, 19, 15, 16, 14, 16, 15, 17, 16, 15, 15, 16, 15, 15, 17, 16, 16, 16, 18, 19, 17, 15, 16, 14, 15, 17, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 690 120 [17, 16, 17, 17, 16, 19, 16, 16, 17, 15, 15, 15, 16, 16, 15, 16, 16, 15, 15, 15, 16, 16, 16, 17, 16, 15, 16, 16, 15, 16, 14, 16, 14, 19, 14, 14, 15, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 690 160 [16, 16, 15, 17, 16, 16, 16, 15, 16, 18, 15, 15, 15, 16, 16, 16, 15, 16, 18, 15, 15, 16, 16, 14, 15, 16, 16, 18, 17, 17, 16, 16, 16, 16, 17, 16, 17, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 220
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 690 200 [18, 16, 14, 16, 16, 14, 15, 17, 15, 18, 14, 16, 17, 14, 20, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 220 * 220 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 691
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 691 0 [15, 18, 16, 16, 15, 15, 15, 18, 15, 16, 16, 14, 16, 17, 17, 17, 17, 15, 14, 15, 15, 18, 16, 14, 17, 16, 15, 15, 15, 17, 16, 14, 16, 18, 16, 14, 17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 691 40 [15, 15, 16, 15, 13, 15, 16, 16, 15, 15, 17, 18, 19, 15, 17, 16, 14, 15, 19, 16, 15, 16, 16, 15, 17, 15, 17, 16, 16, 15, 16, 18, 16, 18, 18, 16, 15, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 691 80 [17, 16, 15, 16, 16, 16, 16, 16, 14, 16, 14, 15, 13, 14, 15, 19, 15, 14, 17, 15, 15, 15, 14, 17, 16, 15, 15, 16, 15, 17, 17, 15, 15, 17, 16, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 691 120 [16, 16, 15, 16, 16, 16, 16, 15, 18, 17, 19, 15, 17, 15, 15, 15, 16, 16, 18, 14, 16, 16, 17, 14, 16, 16, 16, 15, 15, 15, 16, 16, 13, 14, 15, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 691 160 [18, 19, 14, 14, 15, 14, 15, 17, 15, 17, 18, 17, 17, 19, 16, 15, 21, 18, 16, 18, 17, 15, 16, 15, 16, 14, 15, 15, 15, 17, 15, 13, 20, 17, 17, 19, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 217
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 691 200 [14, 15, 15, 17, 15, 16, 16, 16, 15, 15, 16, 16, 15, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 217 * 217 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 692
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 692 0 [15, 17, 15, 14, 16, 16, 14, 14, 15, 16, 17, 16, 17, 17, 16, 17, 17, 20, 15, 16, 16, 18, 18, 15, 15, 17, 17, 16, 16, 15, 19, 15, 14, 17, 17, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 692 40 [14, 15, 18, 16, 16, 15, 15, 16, 14, 16, 19, 16, 17, 15, 15, 16, 18, 16, 14, 15, 15, 16, 15, 18, 14, 15, 15, 13, 16, 15, 14, 15, 14, 17, 16, 14, 17, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 692 80 [17, 15, 15, 16, 16, 14, 16, 16, 16, 17, 15, 15, 14, 15, 15, 15, 16, 15, 15, 16, 18, 15, 14, 15, 17, 16, 16, 14, 16, 16, 15, 15, 17, 14, 18, 16, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 692 120 [15, 14, 16, 16, 17, 15, 14, 15, 14, 20, 17, 16, 17, 17, 17, 16, 16, 16, 17, 16, 16, 17, 14, 14, 21, 15, 16, 17, 16, 19, 18, 15, 15, 14, 14, 16, 17, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 692 160 [16, 15, 17, 14, 15, 15, 18, 15, 16, 15, 14, 16, 15, 15, 15, 17, 16, 15, 16, 16, 14, 18, 19, 16, 15, 15, 15, 18, 15, 16, 15, 15, 15, 16, 14, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 214
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 692 200 [16, 15, 15, 15, 21, 17, 16, 16, 15, 16, 16, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 214 * 214 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 693
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 693 0 [17, 14, 16, 14, 15, 17, 16, 16, 15, 15, 15, 17, 15, 18, 13, 19, 16, 15, 15, 17, 17, 14, 16, 20, 15, 15, 17, 18, 17, 16, 17, 16, 15, 16, 17, 16, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 693 40 [14, 18, 15, 14, 14, 15, 15, 14, 17, 16, 15, 14, 14, 14, 16, 15, 19, 15, 16, 18, 18, 15, 17, 15, 16, 16, 15, 15, 16, 19, 14, 18, 17, 15, 16, 18, 17, 16, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 693 80 [16, 15, 17, 16, 17, 15, 15, 18, 16, 17, 18, 15, 18, 16, 20, 18, 16, 17, 15, 17, 14, 15, 16, 16, 15, 17, 15, 15, 15, 16, 18, 17, 16, 17, 15, 17, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 693 120 [17, 17, 17, 16, 16, 14, 15, 15, 16, 17, 14, 13, 14, 19, 15, 16, 15, 17, 15, 17, 14, 16, 15, 16, 14, 18, 18, 14, 15, 16, 15, 16, 19, 16, 16, 16, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 693 160 [17, 15, 15, 14, 16, 17, 18, 17, 17, 17, 16, 15, 19, 15, 16, 15, 20, 16, 16, 15, 14, 16, 14, 16, 15, 16, 17, 16, 17, 15, 15, 14, 14, 15, 17, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 210
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 693 200 [16, 14, 15, 16, 17, 14, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 210 * 210 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 694
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 694 0 [17, 17, 14, 15, 18, 15, 16, 14, 15, 15, 14, 15, 17, 15, 17, 18, 15, 14, 14, 16, 16, 18, 16, 15, 15, 14, 15, 17, 15, 17, 16, 16, 15, 17, 17, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 694 40 [16, 16, 15, 17, 15, 17, 15, 15, 15, 16, 14, 17, 15, 17, 16, 17, 16, 17, 15, 15, 15, 16, 15, 16, 16, 15, 15, 20, 13, 15, 16, 17, 14, 16, 15, 15, 15, 20, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 694 80 [16, 15, 15, 15, 18, 16, 16, 15, 15, 16, 16, 15, 15, 18, 15, 19, 16, 15, 16, 15, 21, 15, 16, 17, 14, 14, 16, 15, 15, 16, 19, 15, 14, 18, 14, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 694 120 [15, 15, 18, 16, 17, 18, 15, 18, 17, 15, 16, 20, 16, 15, 16, 15, 17, 16, 17, 15, 15, 15, 15, 16, 16, 18, 17, 15, 15, 17, 16, 16, 16, 16, 15, 17, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 694 160 [16, 15, 15, 15, 15, 18, 15, 15, 14, 14, 17, 16, 16, 15, 18, 15, 18, 15, 16, 14, 15, 14, 16, 18, 15, 15, 14, 18, 15, 17, 16, 15, 17, 17, 16, 18, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 207
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 694 200 [14, 16, 18, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 207 * 207 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 695
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 695 0 [16, 16, 16, 15, 18, 20, 16, 16, 16, 17, 20, 15, 15, 16, 17, 14, 16, 17, 15, 15, 17, 16, 15, 16, 18, 14, 17, 17, 16, 15, 15, 15, 16, 15, 15, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 695 40 [16, 17, 15, 16, 15, 15, 15, 15, 16, 15, 17, 16, 15, 17, 15, 15, 16, 14, 15, 15, 15, 16, 15, 16, 15, 15, 18, 16, 17, 20, 15, 15, 16, 16, 19, 14, 13, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 695 80 [16, 17, 17, 18, 16, 15, 14, 16, 14, 18, 16, 18, 15, 16, 17, 15, 16, 17, 16, 17, 14, 16, 18, 17, 16, 17, 16, 15, 17, 16, 18, 16, 17, 14, 17, 16, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 695 120 [16, 19, 15, 15, 17, 17, 15, 16, 15, 16, 15, 14, 16, 15, 17, 18, 15, 16, 17, 15, 18, 17, 15, 17, 14, 18, 15, 13, 17, 15, 16, 15, 15, 15, 16, 15, 14, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 695 160 [15, 15, 15, 19, 15, 15, 16, 15, 15, 15, 18, 17, 16, 16, 16, 16, 16, 17, 17, 14, 15, 16, 16, 15, 14, 16, 16, 14, 19, 14, 15, 16, 16, 15, 16, 16, 17, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 204
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 695 200 [15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 204 * 204 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 696
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 696 0 [15, 15, 20, 16, 20, 17, 17, 17, 15, 16, 14, 16, 17, 15, 15, 17, 16, 17, 16, 15, 15, 16, 16, 16, 16, 13, 15, 16, 16, 15, 17, 15, 17, 15, 16, 15, 17, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 696 40 [15, 15, 15, 17, 16, 15, 16, 15, 15, 15, 16, 15, 16, 15, 17, 17, 17, 14, 16, 16, 18, 18, 16, 16, 19, 16, 17, 16, 15, 21, 16, 15, 17, 16, 15, 18, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 696 80 [15, 16, 15, 15, 15, 15, 20, 17, 16, 16, 15, 16, 15, 15, 14, 16, 15, 16, 14, 13, 16, 17, 15, 15, 16, 18, 19, 15, 15, 16, 15, 15, 17, 16, 15, 20, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 696 120 [16, 17, 16, 15, 18, 16, 18, 16, 15, 15, 15, 16, 17, 14, 15, 16, 14, 15, 16, 16, 15, 15, 17, 14, 16, 14, 16, 15, 15, 17, 15, 16, 15, 15, 16, 15, 16, 15, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 696 160 [15, 15, 15, 16, 14, 15, 15, 17, 16, 14, 16, 16, 14, 18, 18, 16, 17, 16, 15, 16, 16, 16, 17, 16, 18, 17, 17, 15, 17, 15, 16, 15, 16, 18, 16, 15, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 200 * 200 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 697
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 697 0 [19, 17, 19, 15, 16, 14, 17, 15, 15, 15, 17, 16, 16, 17, 18, 14, 15, 15, 15, 16, 15, 14, 14, 15, 14, 15, 14, 15, 19, 17, 15, 14, 17, 18, 17, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 697 40 [16, 17, 16, 17, 17, 16, 14, 16, 15, 15, 15, 15, 16, 15, 15, 17, 15, 16, 16, 15, 14, 15, 17, 17, 16, 20, 15, 16, 15, 15, 16, 18, 15, 16, 16, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 697 80 [17, 16, 17, 15, 16, 17, 14, 14, 16, 16, 17, 22, 18, 20, 16, 16, 14, 15, 16, 14, 16, 15, 17, 15, 17, 17, 18, 16, 16, 19, 16, 15, 16, 15, 16, 14, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 697 120 [18, 16, 16, 16, 16, 18, 15, 16, 17, 15, 16, 17, 16, 15, 14, 18, 16, 14, 16, 17, 15, 18, 16, 16, 17, 15, 15, 14, 14, 15, 15, 14, 16, 15, 15, 18, 17, 13, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 197
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 697 160 [16, 15, 15, 15, 15, 15, 17, 16, 14, 15, 16, 16, 18, 16, 16, 14, 17, 15, 15, 18, 16, 16, 15, 15, 18, 16, 15, 17, 16, 17, 15, 16, 17, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 197 * 197 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 698
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 698 0 [19, 17, 14, 14, 14, 15, 17, 16, 14, 14, 16, 19, 15, 17, 15, 15, 17, 18, 14, 15, 18, 18, 16, 18, 14, 15, 18, 14, 15, 16, 19, 17, 16, 18, 15, 17, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 698 40 [16, 16, 15, 15, 17, 14, 14, 14, 16, 15, 19, 17, 15, 15, 18, 18, 17, 15, 16, 14, 18, 15, 16, 15, 14, 18, 15, 14, 17, 15, 14, 17, 16, 15, 15, 16, 15, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 698 80 [17, 14, 15, 17, 19, 15, 16, 15, 14, 15, 15, 17, 17, 16, 16, 15, 15, 18, 16, 16, 15, 16, 15, 17, 14, 17, 17, 16, 16, 16, 17, 17, 16, 15, 16, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 698 120 [16, 17, 17, 14, 15, 15, 16, 16, 15, 16, 15, 14, 16, 15, 15, 16, 14, 15, 16, 17, 16, 15, 20, 17, 18, 16, 14, 16, 16, 17, 17, 15, 15, 16, 16, 15, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 193
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 698 160 [19, 18, 15, 18, 16, 14, 18, 18, 16, 16, 16, 16, 18, 15, 15, 16, 14, 18, 17, 14, 15, 14, 17, 15, 16, 16, 15, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 193 * 193 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 699
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 699 0 [17, 15, 16, 17, 16, 16, 17, 15, 17, 15, 15, 14, 18, 16, 16, 15, 16, 19, 19, 16, 17, 15, 15, 14, 17, 15, 18, 15, 17, 15, 19, 15, 15, 19, 18, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 699 40 [16, 19, 15, 17, 17, 15, 17, 15, 16, 18, 15, 16, 17, 14, 14, 19, 16, 15, 14, 15, 16, 17, 15, 16, 17, 15, 15, 17, 19, 17, 19, 15, 16, 16, 14, 14, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 699 80 [15, 14, 16, 16, 15, 15, 17, 18, 16, 15, 17, 16, 14, 16, 17, 17, 16, 17, 17, 15, 14, 15, 17, 17, 17, 15, 16, 15, 17, 15, 16, 16, 19, 16, 15, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 699 120 [15, 17, 16, 15, 15, 15, 15, 14, 15, 17, 15, 15, 14, 16, 16, 16, 15, 15, 17, 16, 16, 16, 16, 16, 16, 16, 16, 15, 16, 16, 17, 14, 15, 17, 16, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 189
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 699 160 [15, 18, 16, 16, 15, 18, 16, 17, 16, 17, 16, 15, 16, 16, 17, 23, 16, 17, 16, 14, 16, 16, 16, 17, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 189 * 189 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 700
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 700 0 [15, 17, 17, 15, 16, 15, 15, 15, 17, 18, 16, 16, 14, 15, 15, 14, 15, 17, 15, 15, 15, 15, 15, 18, 15, 15, 15, 17, 17, 20, 14, 15, 17, 14, 18, 16, 14, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 700 40 [13, 15, 15, 16, 16, 17, 16, 19, 17, 17, 17, 16, 17, 15, 15, 15, 16, 16, 15, 16, 16, 15, 15, 16, 15, 15, 15, 14, 18, 15, 15, 16, 17, 15, 16, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 700 80 [14, 17, 17, 17, 15, 15, 16, 17, 17, 18, 16, 14, 14, 17, 15, 16, 17, 17, 16, 19, 16, 14, 16, 16, 16, 18, 17, 15, 15, 16, 14, 19, 16, 16, 16, 18, 14, 14, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 700 120 [13, 15, 16, 14, 15, 16, 15, 14, 15, 16, 15, 16, 14, 15, 16, 16, 18, 15, 15, 17, 16, 16, 15, 13, 17, 19, 17, 17, 17, 15, 15, 15, 13, 15, 16, 15, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 186
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 700 160 [16, 16, 19, 17, 16, 15, 17, 15, 16, 15, 14, 17, 15, 14, 15, 15, 15, 15, 16, 15, 17, 15, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 186 * 186 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
