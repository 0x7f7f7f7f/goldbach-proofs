import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL3 : List Nat := [151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175]

set_option maxHeartbeats 0 in
theorem rowsOK3 : ∀ t ∈ rowsL3, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 151
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 151 0 [17, 17, 18, 15, 15, 18, 14, 15, 16, 19, 18, 16, 18, 14, 16, 16, 19, 16, 15, 16, 18, 19, 16, 17, 16, 19, 15, 14, 15, 17, 14, 15, 17, 15, 16, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 151 40 [15, 14, 15, 14, 16, 17, 16, 16, 14, 15, 15, 15, 16, 16, 15, 15, 16, 15, 15, 14, 16, 16, 15, 16, 14, 16, 14, 15, 17, 14, 17, 15, 16, 15, 17, 15, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 151 80 [16, 17, 16, 16, 15, 14, 16, 16, 17, 18, 18, 17, 15, 16, 15, 17, 17, 15, 16, 18, 15, 16, 14, 18, 17, 16, 17, 16, 16, 15, 16, 15, 15, 15, 15, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 152
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 151 120 [14, 18, 16, 18, 14, 17, 16, 16, 14, 15, 16, 16, 17, 17, 15, 16, 15, 15, 18, 17, 16, 15, 14, 17, 17, 16, 15, 15, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 152
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 152 0 [18, 15, 15, 15, 15, 16, 17, 16, 16, 15, 17, 16, 17, 15, 15, 18, 15, 17, 16, 14, 15, 16, 16, 15, 15, 16, 14, 15, 16, 15, 17, 16, 16, 17, 15, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 152 40 [15, 14, 15, 19, 14, 16, 15, 17, 16, 15, 16, 17, 14, 15, 16, 16, 16, 16, 15, 16, 16, 16, 14, 16, 16, 16, 15, 17, 18, 18, 15, 17, 16, 18, 16, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 152 80 [17, 14, 15, 15, 19, 16, 16, 15, 16, 16, 16, 16, 16, 15, 16, 15, 14, 16, 20, 15, 16, 16, 15, 15, 17, 16, 15, 16, 15, 16, 17, 15, 16, 15, 18, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 153
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 152 120 [15, 17, 17, 16, 15, 15, 16, 17, 15, 15, 15, 15, 16, 16, 16, 15, 15, 16, 17, 14, 14, 13, 15, 15, 17, 14, 15, 16, 16, 16, 16, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 153
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 153 0 [16, 15, 18, 18, 16, 16, 16, 16, 15, 15, 16, 16, 16, 15, 16, 17, 16, 16, 16, 14, 15, 16, 19, 16, 14, 15, 16, 15, 14, 14, 17, 15, 14, 16, 16, 16, 17, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 153 40 [15, 14, 15, 17, 17, 17, 14, 15, 18, 17, 17, 15, 15, 15, 16, 20, 17, 16, 16, 17, 16, 17, 15, 16, 15, 17, 16, 15, 15, 15, 16, 15, 16, 15, 15, 19, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 153 80 [14, 15, 15, 15, 17, 15, 16, 16, 17, 14, 15, 14, 15, 14, 15, 18, 15, 15, 15, 19, 16, 17, 14, 15, 16, 14, 17, 16, 16, 16, 17, 17, 16, 14, 17, 17, 14, 19, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 154
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 153 120 [15, 16, 15, 14, 15, 18, 16, 16, 16, 16, 16, 14, 15, 17, 16, 15, 15, 17, 16, 14, 16, 16, 13, 16, 15, 15, 15, 16, 14, 16, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 154
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 154 0 [17, 17, 15, 15, 15, 15, 15, 16, 15, 16, 14, 18, 16, 17, 15, 15, 15, 16, 15, 15, 16, 16, 16, 15, 17, 19, 16, 16, 15, 16, 16, 15, 15, 15, 15, 16, 16, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 154 40 [13, 16, 15, 14, 17, 17, 17, 16, 15, 15, 16, 15, 16, 16, 18, 15, 18, 15, 21, 15, 16, 15, 20, 15, 15, 16, 16, 15, 18, 15, 17, 16, 17, 14, 14, 17, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 154 80 [17, 16, 15, 17, 18, 17, 16, 17, 14, 16, 16, 15, 15, 15, 16, 16, 17, 15, 15, 15, 15, 14, 16, 15, 16, 18, 15, 16, 16, 15, 15, 17, 15, 17, 16, 15, 18, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 155
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 154 120 [20, 16, 17, 17, 14, 15, 16, 15, 14, 15, 15, 16, 16, 17, 16, 17, 16, 16, 16, 19, 15, 15, 15, 15, 15, 18, 17, 14, 16, 16, 15, 19, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 155
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 155 0 [17, 18, 14, 16, 14, 16, 17, 15, 15, 15, 16, 15, 15, 16, 15, 16, 16, 17, 19, 14, 16, 15, 17, 14, 16, 16, 16, 16, 16, 16, 15, 18, 17, 16, 15, 16, 19, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 155 40 [15, 16, 14, 16, 18, 15, 15, 14, 15, 17, 15, 19, 16, 16, 16, 16, 14, 14, 19, 14, 16, 15, 16, 17, 17, 14, 16, 17, 15, 13, 16, 14, 17, 17, 13, 15, 17, 19, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 155 80 [15, 18, 15, 16, 14, 17, 15, 17, 17, 20, 16, 15, 17, 15, 20, 16, 16, 16, 14, 16, 17, 16, 15, 17, 17, 16, 15, 14, 15, 16, 16, 18, 14, 16, 16, 14, 15, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 156
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 155 120 [15, 19, 16, 16, 15, 17, 14, 22, 17, 15, 16, 13, 16, 15, 18, 14, 15, 15, 16, 15, 16, 14, 17, 16, 16, 16, 17, 17, 15, 16, 18, 16, 15, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 156
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 156 0 [14, 16, 16, 15, 16, 17, 17, 16, 15, 15, 16, 15, 15, 15, 15, 15, 15, 16, 15, 15, 18, 16, 17, 17, 16, 17, 16, 16, 16, 15, 17, 15, 17, 15, 14, 16, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 156 40 [17, 16, 15, 16, 16, 14, 14, 15, 16, 17, 14, 16, 15, 15, 18, 16, 15, 14, 14, 16, 15, 18, 15, 14, 14, 14, 18, 15, 18, 16, 17, 15, 15, 16, 15, 17, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 156 80 [15, 16, 18, 19, 16, 15, 15, 16, 15, 14, 16, 15, 16, 15, 18, 15, 14, 15, 14, 19, 17, 17, 15, 16, 17, 16, 14, 15, 17, 15, 15, 16, 17, 15, 14, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 157
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 156 120 [17, 16, 16, 15, 15, 15, 16, 16, 15, 16, 16, 13, 16, 15, 15, 17, 16, 17, 15, 16, 16, 15, 21, 17, 28, 18, 15, 15, 15, 15, 17, 16, 18, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 157
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 157 0 [17, 16, 15, 15, 17, 15, 18, 17, 17, 15, 15, 18, 15, 17, 16, 14, 16, 18, 14, 16, 15, 16, 15, 16, 17, 17, 14, 17, 16, 15, 15, 15, 15, 18, 15, 14, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 157 40 [17, 16, 16, 17, 16, 16, 14, 15, 17, 16, 15, 15, 15, 14, 16, 19, 18, 16, 15, 17, 15, 16, 19, 16, 15, 16, 15, 16, 14, 15, 15, 16, 18, 16, 15, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 157 80 [17, 16, 17, 16, 15, 14, 14, 13, 16, 17, 16, 16, 16, 15, 16, 16, 16, 14, 16, 16, 16, 17, 16, 15, 15, 19, 14, 14, 17, 15, 15, 16, 16, 14, 16, 14, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 158
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 157 120 [16, 16, 14, 16, 15, 15, 15, 22, 17, 15, 15, 16, 17, 16, 16, 15, 15, 16, 16, 17, 16, 15, 16, 16, 15, 15, 17, 15, 15, 17, 16, 14, 17, 20, 16, 16, 17, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 158
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 158 0 [19, 18, 16, 15, 14, 16, 16, 17, 17, 16, 15, 16, 14, 15, 16, 15, 19, 16, 16, 18, 15, 15, 14, 13, 14, 15, 16, 15, 16, 15, 17, 17, 16, 16, 15, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 158 40 [16, 14, 14, 15, 16, 15, 15, 17, 17, 16, 17, 16, 16, 15, 17, 15, 14, 15, 15, 17, 18, 15, 16, 16, 15, 14, 16, 15, 16, 15, 17, 16, 15, 16, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 158 80 [14, 14, 16, 17, 15, 15, 17, 16, 15, 16, 15, 16, 17, 16, 16, 15, 17, 16, 15, 16, 15, 15, 14, 15, 20, 15, 16, 17, 16, 15, 16, 15, 16, 19, 15, 16, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 159
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 158 120 [17, 17, 17, 16, 16, 16, 16, 16, 18, 19, 18, 21, 17, 15, 15, 16, 16, 15, 17, 16, 15, 16, 16, 17, 15, 13, 15, 15, 14, 14, 17, 14, 16, 17, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 159
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 159 0 [17, 17, 15, 15, 15, 17, 18, 15, 15, 18, 18, 16, 16, 16, 16, 15, 15, 17, 16, 16, 18, 16, 14, 15, 15, 14, 16, 16, 16, 16, 15, 15, 15, 15, 14, 16, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 159 40 [20, 17, 15, 15, 15, 15, 14, 20, 17, 16, 17, 15, 15, 14, 15, 15, 18, 15, 16, 18, 16, 17, 15, 15, 15, 15, 17, 14, 15, 20, 15, 16, 16, 16, 14, 14, 15, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 159 80 [15, 17, 15, 15, 17, 14, 15, 16, 16, 17, 16, 14, 16, 17, 15, 14, 15, 17, 14, 16, 17, 15, 18, 15, 15, 15, 15, 14, 15, 15, 16, 16, 18, 14, 16, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 159 120 [15, 16, 16, 16, 17, 16, 15, 15, 15, 16, 15, 15, 16, 17, 15, 14, 16, 14, 17, 20, 17, 16, 15, 14, 23, 16, 18, 14, 16, 15, 15, 15, 16, 14, 16, 18, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 160
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 160 0 [16, 15, 15, 14, 16, 15, 16, 14, 15, 16, 16, 16, 16, 16, 14, 16, 16, 15, 17, 17, 16, 15, 18, 17, 16, 17, 15, 17, 14, 15, 17, 15, 17, 15, 16, 16, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 160 40 [16, 14, 15, 14, 17, 14, 18, 15, 15, 19, 16, 15, 17, 15, 14, 16, 15, 16, 14, 16, 20, 17, 16, 18, 15, 16, 15, 16, 14, 17, 17, 16, 15, 15, 15, 16, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 160 80 [14, 15, 16, 17, 18, 16, 16, 16, 17, 14, 16, 17, 18, 14, 14, 17, 15, 15, 17, 15, 17, 17, 16, 18, 15, 16, 16, 15, 18, 14, 15, 16, 19, 15, 15, 15, 17, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 160 120 [15, 15, 17, 15, 16, 17, 17, 16, 17, 15, 15, 17, 15, 14, 15, 16, 15, 14, 14, 16, 18, 15, 16, 19, 17, 16, 16, 15, 15, 17, 14, 15, 16, 16, 16, 16, 18, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 161
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 160 160 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 161
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 161 0 [16, 16, 17, 14, 15, 16, 16, 16, 16, 17, 14, 17, 16, 17, 14, 15, 16, 16, 14, 16, 19, 16, 14, 17, 15, 16, 16, 14, 17, 19, 16, 17, 15, 16, 16, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 161 40 [17, 17, 16, 15, 15, 18, 17, 14, 16, 15, 15, 14, 14, 15, 16, 15, 17, 16, 14, 17, 15, 17, 17, 17, 14, 15, 15, 15, 16, 14, 14, 14, 15, 16, 15, 14, 15, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 161 80 [15, 17, 18, 16, 17, 19, 16, 15, 16, 16, 18, 16, 17, 15, 18, 15, 14, 18, 15, 17, 15, 15, 16, 17, 17, 16, 15, 16, 14, 15, 17, 18, 14, 16, 15, 17, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 161 120 [17, 15, 15, 17, 18, 18, 16, 16, 15, 15, 17, 15, 15, 15, 16, 18, 15, 16, 15, 16, 14, 16, 16, 15, 17, 17, 14, 16, 15, 21, 16, 16, 18, 16, 16, 17, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 162
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 161 160 [16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 162
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 162 0 [19, 15, 15, 16, 15, 14, 14, 16, 15, 15, 17, 15, 16, 14, 18, 17, 15, 15, 16, 16, 16, 16, 15, 14, 15, 17, 16, 16, 14, 15, 16, 15, 17, 17, 15, 17, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 162 40 [15, 15, 15, 15, 17, 18, 17, 15, 14, 18, 17, 16, 14, 15, 15, 14, 14, 15, 15, 17, 14, 16, 16, 15, 14, 15, 20, 15, 16, 16, 14, 19, 14, 16, 16, 17, 17, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 162 80 [16, 14, 14, 15, 17, 15, 15, 14, 15, 17, 16, 16, 16, 18, 18, 17, 17, 15, 18, 16, 16, 16, 16, 15, 15, 18, 17, 15, 15, 16, 15, 13, 20, 14, 14, 19, 16, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 162 120 [16, 17, 17, 16, 16, 14, 15, 16, 15, 15, 16, 17, 16, 18, 15, 17, 14, 14, 18, 16, 18, 14, 15, 17, 16, 15, 15, 15, 15, 17, 17, 14, 14, 15, 14, 15, 17, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 162 160 [16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 163
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 163 0 [15, 17, 14, 17, 15, 16, 15, 18, 16, 16, 15, 16, 16, 14, 14, 22, 17, 15, 16, 16, 15, 15, 16, 15, 16, 17, 15, 15, 15, 16, 14, 16, 14, 16, 15, 17, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 163 40 [15, 14, 18, 16, 17, 17, 17, 15, 14, 17, 15, 14, 16, 17, 16, 16, 15, 16, 16, 16, 16, 14, 19, 15, 16, 15, 15, 18, 17, 15, 16, 16, 16, 16, 16, 16, 17, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 163 80 [19, 15, 17, 16, 16, 15, 15, 16, 15, 15, 15, 16, 15, 18, 18, 15, 16, 17, 16, 16, 17, 19, 17, 17, 15, 14, 18, 18, 17, 16, 15, 16, 15, 16, 17, 16, 18, 15, 21, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 163 120 [14, 17, 15, 16, 16, 16, 16, 15, 16, 16, 14, 19, 18, 15, 16, 16, 18, 17, 19, 14, 16, 16, 15, 16, 15, 17, 16, 15, 17, 14, 15, 15, 14, 14, 15, 16, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 164
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 163 160 [17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 164
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 164 0 [14, 16, 16, 15, 16, 16, 16, 15, 16, 14, 14, 16, 14, 15, 15, 15, 22, 17, 15, 15, 17, 17, 15, 15, 17, 17, 16, 17, 14, 16, 14, 16, 15, 15, 14, 16, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 164 40 [20, 15, 14, 17, 19, 15, 14, 15, 15, 16, 16, 15, 14, 16, 15, 17, 19, 17, 17, 17, 16, 14, 16, 15, 16, 17, 16, 16, 15, 15, 14, 18, 16, 18, 17, 15, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 164 80 [16, 18, 17, 18, 20, 16, 15, 15, 18, 17, 17, 15, 15, 19, 14, 16, 17, 16, 16, 15, 15, 16, 16, 14, 15, 16, 16, 15, 15, 15, 15, 15, 14, 15, 18, 16, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 164 120 [16, 18, 15, 15, 18, 18, 15, 19, 15, 16, 15, 16, 16, 16, 16, 20, 15, 15, 14, 17, 15, 14, 15, 16, 17, 16, 15, 18, 17, 16, 14, 15, 14, 15, 14, 15, 14, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 165
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 164 160 [18, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 165
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 165 0 [17, 15, 16, 15, 14, 16, 16, 14, 16, 14, 16, 16, 18, 17, 15, 19, 15, 16, 15, 15, 15, 16, 16, 15, 17, 18, 16, 14, 16, 16, 16, 16, 14, 16, 16, 16, 15, 15, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 165 40 [15, 14, 16, 16, 18, 15, 17, 16, 16, 15, 15, 15, 14, 17, 16, 15, 17, 15, 16, 15, 14, 17, 15, 14, 14, 15, 16, 17, 16, 17, 15, 15, 15, 15, 15, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 165 80 [15, 15, 15, 14, 16, 18, 16, 17, 15, 16, 14, 17, 15, 17, 17, 15, 15, 15, 15, 15, 14, 18, 16, 14, 16, 19, 16, 19, 16, 16, 17, 15, 17, 16, 16, 15, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 165 120 [16, 14, 17, 14, 15, 15, 14, 14, 16, 17, 16, 16, 15, 15, 15, 15, 14, 17, 17, 16, 15, 15, 14, 18, 17, 15, 16, 15, 14, 16, 17, 15, 15, 17, 14, 16, 17, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 166
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 165 160 [18, 15, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 166
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 166 0 [21, 18, 16, 14, 16, 16, 17, 15, 17, 16, 15, 14, 15, 16, 16, 15, 16, 17, 18, 16, 14, 17, 15, 14, 15, 16, 17, 17, 15, 17, 15, 13, 16, 15, 16, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 166 40 [15, 15, 15, 16, 17, 15, 18, 16, 15, 14, 15, 16, 16, 17, 16, 17, 15, 15, 14, 14, 15, 14, 14, 15, 13, 16, 17, 14, 17, 15, 15, 15, 14, 14, 16, 14, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 166 80 [16, 15, 16, 14, 15, 18, 17, 16, 19, 16, 17, 18, 14, 17, 15, 15, 16, 20, 15, 15, 16, 15, 14, 16, 16, 17, 16, 14, 15, 15, 14, 15, 16, 15, 14, 17, 17, 16, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 166 120 [15, 17, 15, 18, 16, 16, 16, 17, 16, 16, 16, 17, 15, 15, 17, 15, 16, 18, 15, 21, 15, 16, 17, 15, 15, 14, 16, 18, 16, 17, 14, 22, 16, 17, 17, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 167
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 166 160 [15, 15, 15, 16, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 167
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 167 0 [13, 15, 16, 16, 16, 15, 15, 14, 16, 15, 16, 15, 15, 20, 15, 15, 16, 15, 15, 15, 16, 17, 17, 17, 15, 17, 15, 14, 15, 16, 15, 17, 17, 14, 17, 18, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 167 40 [15, 15, 17, 15, 16, 16, 16, 14, 17, 17, 15, 14, 15, 15, 16, 15, 16, 15, 16, 15, 16, 15, 14, 16, 16, 15, 15, 15, 18, 14, 15, 15, 16, 17, 15, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 167 80 [15, 17, 16, 16, 15, 16, 17, 17, 15, 14, 17, 17, 16, 15, 15, 16, 15, 19, 17, 15, 17, 18, 15, 15, 16, 15, 16, 14, 15, 13, 15, 16, 15, 15, 15, 18, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 167 120 [15, 15, 16, 21, 16, 17, 16, 15, 16, 19, 15, 14, 16, 15, 15, 18, 15, 17, 15, 14, 15, 18, 15, 17, 17, 18, 15, 16, 15, 14, 16, 18, 17, 15, 15, 16, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 168
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 167 160 [16, 15, 18, 16, 14, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 168
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 168 0 [19, 15, 15, 18, 17, 17, 15, 18, 13, 16, 16, 16, 17, 16, 15, 17, 15, 14, 15, 15, 18, 20, 16, 16, 16, 15, 17, 18, 15, 15, 15, 16, 14, 16, 15, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 168 40 [16, 17, 14, 15, 14, 16, 16, 16, 15, 15, 16, 17, 16, 16, 16, 16, 19, 16, 16, 15, 15, 17, 14, 15, 15, 15, 17, 15, 15, 14, 17, 17, 16, 17, 16, 17, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 168 80 [14, 18, 15, 17, 15, 16, 15, 14, 15, 15, 20, 16, 17, 14, 17, 18, 15, 16, 15, 16, 16, 17, 17, 16, 16, 16, 17, 16, 15, 15, 19, 16, 16, 16, 16, 15, 14, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 168 120 [14, 16, 17, 16, 17, 17, 18, 18, 16, 18, 14, 14, 16, 13, 19, 16, 16, 15, 15, 15, 20, 15, 15, 18, 18, 15, 15, 16, 15, 15, 17, 16, 16, 16, 14, 15, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 169
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 168 160 [16, 15, 17, 17, 15, 18, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 169
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 169 0 [18, 16, 15, 16, 16, 15, 18, 15, 16, 16, 15, 16, 14, 14, 16, 16, 14, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 14, 16, 16, 16, 15, 16, 15, 17, 16, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 169 40 [15, 15, 19, 17, 16, 18, 16, 16, 16, 16, 16, 16, 15, 17, 16, 16, 15, 15, 17, 16, 15, 16, 24, 15, 15, 17, 14, 17, 16, 15, 17, 15, 18, 20, 15, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 169 80 [14, 16, 18, 15, 16, 14, 15, 15, 16, 16, 15, 17, 15, 17, 15, 15, 16, 13, 17, 16, 15, 14, 16, 14, 17, 15, 15, 20, 17, 16, 17, 15, 15, 17, 16, 14, 16, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 169 120 [16, 15, 16, 17, 14, 16, 16, 16, 15, 17, 18, 17, 16, 17, 14, 14, 16, 15, 15, 16, 16, 16, 17, 15, 14, 16, 16, 16, 15, 17, 15, 15, 15, 17, 16, 16, 15, 18, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 170
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 169 160 [15, 14, 17, 15, 14, 15, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 170
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 170 0 [16, 14, 16, 17, 15, 15, 17, 16, 16, 17, 19, 15, 17, 16, 14, 16, 15, 16, 16, 16, 17, 14, 16, 17, 17, 16, 16, 19, 16, 14, 16, 16, 14, 13, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 170 40 [16, 15, 17, 17, 17, 14, 16, 14, 16, 16, 13, 16, 16, 16, 16, 16, 14, 16, 15, 17, 18, 15, 15, 16, 18, 16, 15, 16, 16, 17, 16, 16, 17, 17, 15, 15, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 170 80 [18, 16, 19, 16, 19, 15, 17, 15, 16, 15, 16, 17, 15, 13, 16, 15, 15, 15, 17, 15, 16, 15, 15, 15, 17, 17, 14, 14, 17, 15, 17, 16, 17, 15, 17, 17, 17, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 170 120 [15, 15, 18, 15, 17, 16, 15, 14, 15, 15, 16, 15, 15, 15, 16, 16, 14, 16, 19, 15, 15, 14, 17, 15, 15, 14, 14, 15, 16, 18, 14, 14, 16, 14, 18, 14, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 171
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 170 160 [16, 17, 17, 17, 17, 15, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 171
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 171 0 [16, 19, 13, 17, 15, 15, 18, 18, 15, 17, 15, 16, 15, 15, 16, 16, 14, 15, 17, 16, 17, 15, 14, 16, 16, 15, 15, 15, 18, 17, 19, 15, 15, 15, 15, 16, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 171 40 [15, 17, 17, 14, 13, 15, 16, 15, 15, 17, 17, 16, 19, 17, 15, 14, 15, 19, 14, 17, 16, 15, 15, 16, 15, 16, 16, 13, 16, 15, 14, 16, 20, 15, 17, 16, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 171 80 [16, 14, 19, 15, 18, 20, 15, 15, 15, 16, 15, 18, 14, 15, 18, 15, 15, 16, 17, 16, 15, 16, 17, 19, 21, 14, 17, 17, 17, 16, 15, 19, 16, 16, 19, 15, 14, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 171 120 [15, 16, 17, 16, 15, 16, 16, 16, 16, 14, 17, 15, 18, 15, 15, 16, 14, 15, 15, 14, 15, 16, 15, 14, 16, 15, 16, 17, 20, 16, 17, 15, 15, 14, 15, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 172
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 171 160 [18, 18, 16, 17, 17, 18, 17, 17, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 172
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 172 0 [19, 14, 15, 16, 17, 17, 16, 15, 17, 15, 15, 16, 15, 14, 19, 16, 15, 15, 15, 15, 16, 16, 15, 15, 17, 18, 15, 16, 16, 16, 16, 15, 16, 17, 16, 15, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 172 40 [15, 17, 15, 15, 15, 15, 16, 15, 16, 16, 16, 17, 15, 17, 16, 15, 17, 16, 16, 15, 18, 16, 16, 16, 14, 16, 14, 14, 15, 17, 16, 16, 15, 18, 14, 16, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 172 80 [15, 17, 16, 17, 15, 18, 16, 15, 16, 16, 15, 16, 20, 16, 16, 16, 18, 16, 16, 15, 15, 16, 17, 16, 18, 17, 17, 16, 16, 16, 17, 14, 15, 15, 16, 15, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 172 120 [15, 16, 15, 17, 16, 15, 15, 21, 16, 17, 16, 17, 16, 15, 15, 15, 18, 15, 17, 16, 18, 16, 16, 17, 16, 14, 17, 14, 18, 17, 15, 19, 17, 17, 16, 16, 20, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 173
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 172 160 [15, 21, 14, 14, 17, 15, 15, 15, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 173
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 173 0 [16, 15, 16, 16, 14, 14, 17, 15, 15, 16, 14, 17, 15, 16, 17, 22, 18, 17, 17, 15, 16, 16, 16, 17, 16, 17, 15, 16, 16, 16, 15, 18, 14, 17, 16, 17, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 173 40 [16, 16, 18, 16, 15, 17, 14, 15, 16, 17, 15, 19, 16, 14, 15, 15, 16, 18, 17, 16, 16, 15, 16, 17, 18, 16, 15, 17, 17, 14, 17, 15, 17, 16, 16, 18, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 173 80 [16, 15, 17, 15, 15, 18, 15, 17, 19, 14, 15, 18, 16, 14, 15, 16, 17, 15, 16, 19, 15, 17, 17, 15, 16, 14, 15, 17, 16, 16, 16, 16, 15, 17, 18, 16, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 173 120 [16, 16, 16, 16, 15, 15, 16, 16, 16, 15, 14, 15, 15, 16, 18, 17, 15, 16, 16, 18, 17, 17, 14, 16, 15, 20, 18, 17, 17, 16, 14, 16, 16, 16, 15, 16, 18, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 173
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 173 160 [16, 15, 17, 15, 15, 16, 17, 17, 16, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 174
    · obtain rfl : y = 173 := by omega
      exact good_of_flags (n := 15) gsOK [(832, 1870, 0, 3)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 174
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 174 0 [19, 16, 18, 15, 14, 17, 15, 14, 15, 16, 16, 14, 15, 17, 15, 18, 16, 18, 14, 15, 18, 15, 15, 16, 17, 16, 15, 15, 16, 16, 16, 15, 15, 15, 16, 14, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 174 40 [14, 16, 16, 15, 16, 15, 17, 17, 15, 17, 14, 18, 18, 16, 17, 16, 16, 14, 16, 18, 15, 17, 16, 17, 15, 15, 16, 15, 18, 15, 16, 18, 21, 15, 19, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 174 80 [14, 16, 18, 17, 16, 15, 16, 17, 15, 15, 15, 14, 13, 16, 15, 16, 17, 17, 15, 17, 16, 15, 16, 16, 14, 15, 14, 16, 17, 16, 15, 16, 16, 16, 17, 15, 15, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 174 120 [16, 19, 17, 16, 18, 14, 15, 17, 18, 15, 16, 19, 16, 22, 14, 18, 16, 16, 16, 17, 14, 14, 16, 15, 15, 17, 17, 17, 15, 14, 15, 15, 14, 14, 15, 14, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 175
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 174 160 [17, 14, 16, 16, 14, 17, 14, 16, 15, 16, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 175
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 175 0 [17, 17, 17, 17, 15, 16, 17, 15, 17, 18, 19, 15, 15, 15, 16, 15, 15, 16, 15, 17, 16, 17, 16, 14, 16, 15, 14, 17, 14, 15, 17, 14, 16, 15, 16, 14, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 175 40 [15, 15, 15, 15, 16, 17, 15, 16, 15, 17, 15, 14, 18, 15, 15, 18, 17, 17, 16, 16, 18, 14, 19, 16, 15, 17, 15, 16, 15, 16, 15, 16, 17, 15, 17, 16, 17, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 175 80 [17, 14, 16, 16, 14, 17, 16, 13, 15, 14, 15, 19, 16, 15, 15, 15, 14, 15, 16, 16, 15, 15, 16, 19, 15, 16, 15, 14, 16, 19, 17, 15, 19, 16, 19, 15, 18, 16, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 175 120 [16, 15, 16, 18, 15, 17, 16, 16, 17, 14, 17, 18, 15, 15, 15, 16, 15, 16, 18, 18, 14, 15, 19, 15, 15, 18, 17, 15, 15, 15, 15, 14, 18, 15, 17, 16, 17, 13, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 176
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 175 160 [15, 14, 16, 16, 19, 18, 14, 20, 15, 15, 17, 17, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
