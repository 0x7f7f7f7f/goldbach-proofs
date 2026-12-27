import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL4 : List Nat := [176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197]

set_option maxHeartbeats 0 in
theorem rowsOK4 : ∀ t ∈ rowsL4, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 176
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 176 0 [15, 16, 16, 16, 16, 17, 15, 16, 15, 15, 15, 16, 17, 17, 16, 20, 16, 16, 15, 16, 17, 14, 15, 15, 16, 17, 16, 14, 15, 15, 17, 17, 16, 16, 16, 17, 15, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 176 40 [16, 18, 14, 16, 15, 17, 16, 16, 17, 14, 14, 17, 16, 17, 16, 15, 16, 14, 15, 16, 16, 14, 16, 19, 17, 16, 16, 14, 17, 15, 15, 14, 16, 14, 17, 17, 19, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 176 80 [16, 19, 17, 17, 14, 16, 17, 19, 18, 14, 16, 17, 16, 15, 15, 15, 15, 15, 17, 16, 15, 15, 15, 15, 15, 15, 16, 15, 18, 16, 17, 18, 16, 16, 14, 15, 16, 19, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 176 120 [15, 16, 15, 17, 16, 16, 14, 14, 14, 16, 17, 16, 14, 16, 16, 15, 18, 16, 16, 16, 17, 15, 15, 15, 16, 15, 15, 15, 15, 17, 16, 16, 16, 19, 17, 14, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 177
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 176 160 [14, 16, 16, 18, 14, 15, 15, 15, 17, 18, 18, 16, 16, 16, 17, 16, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 177
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 177 0 [17, 15, 15, 14, 15, 17, 14, 14, 17, 15, 16, 16, 13, 16, 16, 15, 16, 15, 16, 14, 17, 14, 21, 16, 18, 17, 15, 15, 16, 15, 16, 15, 16, 19, 15, 16, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 177 40 [14, 19, 14, 17, 14, 15, 16, 17, 16, 14, 17, 15, 16, 16, 17, 15, 15, 16, 15, 15, 16, 15, 14, 15, 14, 15, 15, 14, 16, 16, 18, 17, 13, 14, 15, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 177 80 [16, 15, 17, 14, 17, 18, 18, 17, 16, 16, 15, 15, 16, 19, 16, 16, 16, 17, 15, 17, 17, 16, 16, 15, 19, 15, 14, 15, 15, 17, 16, 13, 20, 16, 19, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 177 120 [15, 16, 14, 16, 16, 16, 15, 15, 15, 16, 16, 19, 17, 16, 14, 20, 18, 16, 15, 15, 17, 17, 17, 16, 15, 16, 15, 15, 16, 16, 16, 15, 15, 19, 15, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 178
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 177 160 [16, 14, 15, 15, 17, 17, 17, 15, 15, 17, 15, 15, 14, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 178
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 178 0 [15, 16, 14, 17, 14, 17, 17, 17, 19, 17, 15, 16, 14, 15, 16, 16, 16, 15, 15, 16, 15, 15, 16, 15, 16, 19, 15, 15, 15, 15, 17, 16, 16, 15, 17, 16, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 178 40 [16, 15, 16, 15, 18, 17, 17, 16, 14, 15, 17, 15, 16, 15, 16, 14, 14, 15, 17, 16, 16, 15, 14, 14, 16, 16, 14, 15, 16, 17, 16, 14, 16, 17, 15, 16, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 178 80 [17, 15, 15, 16, 14, 18, 17, 15, 16, 15, 15, 16, 17, 15, 16, 15, 16, 16, 16, 16, 16, 17, 14, 15, 15, 16, 16, 16, 14, 21, 16, 15, 18, 17, 14, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 178 120 [15, 15, 16, 16, 15, 16, 17, 15, 16, 17, 20, 16, 15, 13, 16, 14, 15, 17, 14, 16, 16, 18, 16, 18, 15, 14, 15, 15, 20, 16, 15, 15, 16, 16, 15, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 179
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 178 160 [15, 15, 16, 15, 16, 17, 17, 15, 16, 15, 14, 14, 14, 16, 17, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 179
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 179 0 [15, 14, 16, 15, 15, 16, 16, 17, 16, 15, 14, 16, 15, 16, 18, 17, 17, 16, 14, 16, 15, 15, 15, 17, 15, 15, 17, 15, 19, 15, 18, 18, 16, 15, 17, 17, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 179 40 [15, 15, 17, 17, 15, 16, 17, 19, 16, 15, 16, 16, 15, 16, 15, 16, 16, 17, 15, 16, 16, 18, 14, 17, 15, 15, 16, 16, 16, 16, 16, 15, 15, 16, 17, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 179 80 [15, 16, 14, 15, 17, 14, 15, 15, 15, 15, 18, 17, 21, 15, 17, 15, 17, 14, 14, 15, 15, 16, 15, 17, 19, 18, 15, 17, 20, 19, 16, 17, 14, 15, 17, 14, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 179 120 [15, 15, 16, 18, 16, 15, 18, 14, 16, 15, 17, 17, 20, 15, 16, 17, 17, 15, 15, 15, 14, 16, 18, 17, 15, 17, 14, 16, 17, 15, 14, 20, 16, 16, 17, 17, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 180
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 179 160 [16, 19, 15, 14, 15, 16, 16, 16, 16, 16, 15, 14, 17, 14, 15, 18, 15, 15, 15, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 180
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 180 0 [16, 15, 16, 16, 17, 19, 14, 17, 17, 18, 18, 16, 15, 15, 18, 19, 15, 14, 18, 17, 16, 15, 18, 15, 15, 17, 15, 16, 16, 18, 16, 14, 16, 17, 17, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 180 40 [14, 16, 17, 16, 15, 16, 19, 15, 15, 17, 15, 17, 15, 16, 14, 16, 17, 17, 18, 15, 16, 16, 15, 16, 19, 16, 17, 16, 17, 16, 15, 18, 15, 17, 16, 16, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 180 80 [17, 16, 15, 15, 16, 18, 16, 15, 14, 15, 16, 16, 16, 17, 15, 15, 14, 17, 15, 14, 13, 15, 15, 17, 17, 14, 16, 17, 17, 16, 16, 16, 19, 18, 17, 15, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 180 120 [19, 17, 16, 16, 17, 15, 16, 18, 16, 16, 16, 17, 17, 15, 16, 17, 15, 16, 15, 17, 15, 17, 18, 14, 16, 15, 17, 18, 18, 15, 15, 16, 15, 17, 17, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 181
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 180 160 [15, 16, 13, 14, 16, 15, 16, 19, 17, 15, 15, 15, 15, 16, 14, 16, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 181
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 181 0 [17, 17, 16, 16, 17, 16, 16, 16, 15, 17, 14, 16, 16, 16, 15, 15, 15, 15, 16, 15, 19, 15, 15, 16, 20, 15, 16, 14, 18, 13, 15, 15, 14, 17, 15, 15, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 181 40 [16, 16, 16, 17, 16, 17, 14, 15, 19, 14, 14, 16, 17, 16, 16, 14, 15, 16, 16, 15, 16, 15, 16, 15, 16, 16, 15, 15, 16, 17, 16, 15, 17, 14, 16, 16, 14, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 181 80 [16, 14, 18, 16, 14, 14, 18, 15, 15, 16, 14, 16, 15, 17, 15, 18, 17, 16, 16, 15, 16, 17, 15, 15, 16, 15, 15, 15, 15, 15, 16, 14, 15, 16, 18, 18, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 181 120 [19, 14, 14, 17, 16, 17, 17, 15, 16, 16, 19, 19, 15, 18, 16, 16, 16, 15, 16, 15, 17, 17, 14, 19, 15, 15, 17, 16, 17, 15, 15, 15, 16, 15, 15, 15, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 182
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 181 160 [18, 15, 18, 15, 17, 16, 17, 17, 15, 15, 15, 15, 15, 16, 19, 16, 17, 22, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 182
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 182 0 [19, 17, 17, 16, 17, 16, 16, 19, 15, 14, 17, 17, 18, 15, 17, 16, 14, 17, 15, 15, 16, 16, 15, 16, 16, 17, 17, 15, 16, 16, 17, 14, 16, 14, 14, 15, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 182 40 [16, 17, 16, 15, 16, 17, 14, 18, 16, 15, 15, 16, 15, 16, 16, 15, 15, 15, 17, 16, 17, 17, 14, 16, 15, 15, 15, 16, 15, 15, 18, 16, 16, 16, 16, 19, 17, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 182 80 [16, 18, 17, 15, 16, 17, 15, 15, 18, 15, 15, 16, 15, 15, 15, 16, 16, 17, 15, 16, 15, 19, 17, 16, 15, 16, 16, 14, 16, 16, 19, 15, 18, 15, 17, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 182 120 [16, 15, 14, 15, 17, 16, 15, 18, 15, 16, 15, 15, 15, 15, 16, 15, 20, 15, 15, 17, 14, 15, 17, 15, 17, 14, 16, 16, 17, 21, 15, 17, 14, 17, 15, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 183
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 182 160 [16, 16, 15, 15, 16, 16, 17, 15, 15, 17, 17, 16, 16, 16, 16, 14, 18, 16, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 183
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 183 0 [15, 16, 15, 17, 14, 14, 15, 16, 14, 16, 14, 17, 15, 21, 19, 16, 15, 15, 16, 16, 16, 17, 16, 16, 14, 16, 15, 18, 16, 16, 16, 17, 17, 18, 14, 14, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 183 40 [16, 17, 15, 18, 16, 15, 16, 18, 21, 17, 15, 16, 16, 14, 16, 14, 16, 14, 16, 15, 15, 18, 14, 15, 16, 14, 16, 15, 15, 14, 21, 16, 15, 17, 16, 17, 16, 17, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 183 80 [16, 15, 16, 21, 17, 16, 16, 16, 17, 16, 16, 18, 18, 16, 16, 15, 14, 17, 16, 16, 16, 16, 16, 14, 17, 16, 15, 16, 16, 17, 16, 15, 15, 16, 16, 15, 15, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 183 120 [16, 15, 16, 15, 16, 16, 18, 15, 17, 14, 14, 16, 16, 16, 14, 16, 17, 16, 15, 15, 18, 15, 15, 16, 18, 18, 15, 17, 16, 18, 17, 15, 18, 16, 17, 17, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 183 160 [16, 17, 17, 14, 15, 17, 16, 18, 15, 19, 16, 21, 14, 14, 17, 15, 14, 14, 16, 16, 16, 15, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 184
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 184 0 [17, 17, 18, 17, 16, 15, 16, 16, 17, 14, 18, 16, 16, 14, 17, 16, 16, 16, 17, 15, 16, 15, 17, 18, 16, 21, 15, 16, 16, 19, 16, 15, 18, 16, 16, 17, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 184 40 [17, 16, 17, 15, 16, 15, 15, 17, 15, 15, 15, 19, 17, 14, 15, 16, 15, 17, 15, 18, 14, 15, 16, 15, 16, 15, 15, 14, 16, 18, 17, 16, 16, 15, 19, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 184 80 [17, 17, 14, 16, 16, 15, 16, 16, 16, 16, 17, 14, 16, 18, 14, 16, 20, 15, 16, 14, 16, 16, 17, 17, 16, 15, 14, 16, 16, 20, 18, 21, 15, 15, 15, 17, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 184 120 [16, 18, 17, 17, 17, 16, 16, 15, 14, 15, 19, 15, 16, 16, 17, 15, 17, 14, 15, 16, 15, 17, 17, 18, 16, 15, 16, 16, 16, 16, 15, 15, 17, 16, 15, 17, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 185
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 184 160 [14, 17, 15, 17, 18, 14, 15, 16, 16, 17, 15, 16, 15, 16, 16, 15, 16, 15, 13, 16, 16, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 185
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 185 0 [15, 17, 16, 17, 16, 16, 15, 16, 18, 16, 18, 16, 17, 17, 16, 14, 17, 17, 18, 14, 15, 16, 15, 14, 16, 19, 15, 16, 15, 14, 15, 19, 17, 15, 15, 15, 20, 20, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 185 40 [15, 18, 16, 15, 16, 16, 15, 15, 16, 15, 16, 15, 18, 16, 19, 15, 14, 16, 16, 15, 17, 15, 16, 14, 17, 17, 14, 15, 17, 17, 16, 15, 15, 14, 15, 19, 13, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 185 80 [16, 15, 15, 15, 16, 16, 16, 20, 17, 15, 14, 15, 16, 15, 16, 15, 17, 14, 17, 15, 17, 17, 18, 16, 20, 15, 17, 15, 17, 16, 17, 16, 16, 18, 17, 17, 18, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 185 120 [17, 19, 17, 16, 15, 16, 15, 14, 16, 16, 18, 17, 15, 15, 13, 16, 17, 16, 17, 14, 15, 17, 15, 15, 15, 16, 16, 16, 18, 14, 15, 14, 16, 16, 15, 15, 17, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 186
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 185 160 [15, 14, 15, 14, 16, 14, 15, 16, 15, 17, 16, 17, 16, 14, 17, 16, 17, 15, 15, 16, 18, 18, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 186
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 186 0 [17, 15, 16, 16, 17, 15, 16, 15, 15, 16, 17, 15, 18, 15, 15, 17, 14, 15, 17, 18, 15, 16, 13, 14, 14, 16, 18, 16, 16, 16, 16, 15, 14, 15, 16, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 186 40 [14, 16, 16, 16, 15, 15, 16, 17, 16, 16, 16, 16, 15, 15, 17, 15, 16, 14, 16, 16, 16, 16, 14, 20, 17, 14, 16, 17, 16, 18, 15, 16, 16, 15, 15, 17, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 186 80 [16, 16, 14, 14, 15, 15, 16, 17, 15, 16, 18, 16, 16, 19, 14, 14, 14, 14, 15, 16, 15, 18, 14, 17, 18, 14, 15, 17, 17, 17, 16, 15, 18, 14, 15, 18, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 186 120 [16, 18, 16, 15, 15, 16, 16, 16, 18, 15, 16, 18, 16, 14, 15, 15, 17, 15, 18, 14, 17, 15, 18, 15, 15, 16, 15, 17, 14, 16, 19, 14, 15, 18, 15, 17, 15, 18, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 187
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 186 160 [15, 16, 15, 17, 18, 16, 15, 16, 18, 15, 16, 14, 17, 17, 16, 19, 15, 15, 18, 17, 17, 16, 16, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 187
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 187 0 [17, 19, 15, 16, 15, 15, 20, 15, 17, 16, 15, 15, 14, 15, 15, 17, 16, 14, 16, 17, 16, 14, 17, 16, 14, 15, 17, 16, 15, 14, 16, 18, 16, 17, 15, 21, 16, 14, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 187 40 [16, 15, 16, 14, 14, 14, 15, 18, 16, 16, 16, 15, 14, 18, 15, 17, 15, 17, 16, 16, 17, 15, 15, 15, 15, 18, 16, 16, 15, 17, 15, 14, 15, 15, 16, 18, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 187 80 [16, 15, 15, 15, 16, 14, 14, 17, 15, 14, 16, 16, 20, 15, 17, 16, 16, 15, 15, 18, 17, 15, 17, 16, 15, 16, 16, 18, 16, 18, 16, 16, 14, 15, 16, 15, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 187 120 [16, 16, 14, 15, 16, 17, 17, 15, 22, 15, 18, 23, 21, 15, 15, 16, 16, 16, 16, 15, 16, 16, 17, 14, 15, 15, 14, 16, 17, 21, 14, 15, 17, 15, 17, 15, 15, 20, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 188
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 187 160 [17, 15, 17, 15, 15, 16, 14, 18, 16, 16, 16, 15, 16, 16, 16, 17, 15, 16, 17, 21, 16, 15, 14, 14, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 188
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 188 0 [19, 14, 17, 17, 15, 15, 15, 17, 16, 17, 16, 16, 16, 14, 16, 16, 14, 16, 17, 17, 16, 15, 15, 16, 17, 16, 15, 17, 16, 16, 15, 15, 16, 14, 16, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 188 40 [18, 15, 16, 15, 16, 15, 17, 17, 15, 16, 17, 15, 15, 17, 17, 15, 16, 15, 17, 15, 14, 14, 14, 15, 17, 15, 16, 17, 17, 16, 18, 14, 18, 14, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 188 80 [16, 15, 16, 15, 17, 15, 19, 15, 16, 15, 16, 18, 17, 15, 15, 17, 15, 18, 19, 16, 15, 18, 15, 16, 15, 15, 15, 15, 15, 14, 15, 15, 14, 16, 17, 15, 15, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 188 120 [17, 14, 15, 15, 17, 16, 18, 15, 18, 16, 15, 15, 18, 15, 15, 14, 14, 17, 16, 16, 15, 17, 15, 17, 15, 15, 18, 15, 15, 16, 15, 17, 17, 17, 16, 15, 16, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 189
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 188 160 [15, 16, 16, 15, 19, 19, 15, 15, 17, 15, 14, 18, 14, 14, 17, 17, 15, 16, 16, 14, 16, 13, 14, 15, 14, 14, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 189
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 189 0 [15, 15, 15, 15, 16, 15, 14, 14, 15, 19, 15, 18, 14, 15, 16, 14, 17, 15, 15, 15, 16, 16, 15, 16, 15, 14, 16, 17, 15, 14, 15, 18, 17, 15, 17, 20, 15, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 189 40 [18, 17, 16, 16, 16, 15, 17, 18, 18, 14, 14, 15, 15, 19, 16, 17, 18, 15, 16, 14, 14, 16, 15, 15, 16, 17, 18, 15, 15, 17, 17, 17, 14, 16, 15, 17, 16, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 189 80 [15, 16, 14, 14, 17, 16, 16, 18, 20, 16, 15, 16, 17, 15, 18, 15, 16, 16, 18, 15, 15, 16, 18, 17, 19, 14, 15, 17, 15, 17, 13, 16, 14, 15, 17, 17, 16, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 189 120 [16, 15, 16, 15, 16, 15, 17, 19, 16, 17, 16, 14, 16, 15, 16, 17, 15, 17, 16, 16, 16, 18, 17, 13, 15, 18, 18, 17, 17, 15, 16, 15, 16, 15, 15, 15, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 190
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 189 160 [16, 16, 14, 16, 17, 18, 16, 15, 15, 17, 15, 15, 15, 15, 16, 18, 14, 14, 16, 15, 15, 15, 15, 15, 14, 14, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 190
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 190 0 [16, 17, 17, 15, 14, 17, 16, 16, 17, 15, 15, 15, 16, 15, 15, 19, 17, 17, 16, 16, 17, 16, 17, 16, 17, 16, 16, 15, 15, 14, 17, 19, 15, 15, 16, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 190 40 [14, 21, 15, 16, 16, 17, 15, 16, 19, 19, 16, 16, 14, 15, 17, 14, 15, 15, 16, 16, 17, 16, 16, 17, 16, 15, 17, 16, 16, 16, 16, 15, 16, 16, 17, 20, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 190 80 [15, 14, 14, 16, 14, 16, 16, 16, 15, 15, 16, 17, 16, 15, 15, 16, 14, 15, 17, 16, 17, 15, 17, 17, 15, 16, 16, 15, 18, 15, 15, 16, 16, 16, 15, 18, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 190 120 [18, 15, 15, 16, 16, 16, 15, 17, 17, 16, 16, 15, 15, 16, 15, 15, 15, 17, 16, 15, 15, 17, 17, 16, 17, 15, 16, 15, 14, 14, 16, 18, 16, 17, 14, 16, 14, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 191
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 190 160 [16, 16, 15, 17, 15, 17, 16, 16, 15, 15, 15, 21, 14, 15, 16, 15, 17, 14, 16, 15, 15, 16, 16, 15, 15, 17, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 191
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 191 0 [15, 15, 15, 19, 15, 15, 18, 15, 16, 16, 15, 16, 16, 17, 18, 15, 18, 16, 15, 16, 15, 14, 15, 16, 16, 15, 16, 18, 15, 16, 15, 15, 16, 16, 14, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 191 40 [16, 15, 18, 15, 15, 15, 14, 16, 15, 15, 17, 15, 19, 16, 16, 15, 16, 18, 17, 15, 15, 16, 16, 15, 15, 15, 16, 15, 16, 16, 17, 16, 15, 17, 17, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 191 80 [14, 15, 18, 15, 17, 16, 19, 16, 16, 14, 16, 15, 16, 14, 16, 14, 15, 15, 17, 14, 14, 18, 15, 18, 18, 15, 15, 14, 15, 17, 16, 17, 15, 17, 15, 15, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 191 120 [16, 15, 15, 16, 16, 16, 16, 15, 15, 15, 15, 17, 18, 15, 17, 16, 16, 15, 16, 16, 14, 16, 15, 16, 16, 14, 15, 16, 16, 14, 14, 14, 17, 18, 15, 16, 14, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 192
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 191 160 [15, 16, 16, 16, 14, 15, 16, 17, 16, 15, 17, 15, 20, 14, 18, 17, 17, 17, 15, 18, 16, 16, 15, 15, 18, 16, 18, 16, 15, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 192
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 192 0 [19, 16, 18, 14, 14, 16, 15, 16, 17, 16, 17, 17, 17, 16, 16, 15, 17, 16, 16, 16, 16, 16, 15, 16, 15, 16, 16, 15, 15, 17, 17, 15, 15, 15, 14, 19, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 192 40 [15, 18, 14, 16, 16, 15, 15, 16, 15, 14, 16, 15, 16, 17, 17, 15, 17, 16, 15, 15, 16, 17, 15, 17, 15, 18, 18, 15, 15, 17, 15, 17, 14, 15, 15, 16, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 192 80 [16, 16, 18, 14, 15, 17, 17, 16, 15, 15, 15, 14, 13, 15, 16, 17, 16, 16, 17, 15, 14, 15, 16, 17, 17, 15, 16, 16, 16, 16, 14, 14, 16, 17, 18, 15, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 192 120 [17, 16, 16, 19, 18, 15, 16, 15, 15, 16, 18, 16, 16, 15, 14, 15, 16, 16, 14, 16, 14, 15, 17, 16, 15, 16, 17, 15, 16, 15, 16, 15, 14, 14, 15, 16, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 193
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 192 160 [16, 14, 15, 18, 15, 15, 15, 16, 17, 17, 18, 14, 15, 16, 16, 15, 15, 15, 16, 15, 15, 17, 16, 16, 14, 17, 15, 14, 15, 15, 19, 17, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 193
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 193 0 [14, 15, 16, 21, 13, 14, 14, 14, 15, 16, 16, 15, 16, 15, 17, 18, 15, 16, 17, 16, 16, 17, 15, 18, 15, 16, 20, 15, 16, 14, 15, 15, 15, 15, 15, 15, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 193 40 [16, 14, 14, 17, 15, 18, 15, 15, 15, 15, 17, 17, 17, 16, 15, 15, 15, 13, 16, 16, 16, 17, 16, 14, 17, 14, 15, 17, 15, 16, 16, 18, 15, 15, 19, 14, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 193 80 [15, 18, 18, 15, 14, 16, 15, 16, 15, 17, 14, 16, 15, 15, 14, 16, 18, 17, 16, 14, 14, 17, 17, 15, 18, 16, 18, 17, 17, 15, 15, 18, 16, 16, 15, 15, 17, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 193 120 [16, 16, 14, 17, 14, 15, 19, 14, 17, 15, 14, 16, 19, 15, 16, 17, 17, 17, 15, 17, 17, 15, 16, 16, 15, 15, 16, 16, 17, 16, 14, 14, 19, 15, 15, 17, 19, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 194
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 193 160 [16, 14, 17, 15, 16, 15, 17, 16, 17, 17, 18, 16, 15, 17, 16, 14, 15, 16, 15, 14, 17, 15, 15, 16, 14, 17, 17, 14, 16, 15, 14, 14, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 194
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 194 0 [15, 15, 15, 15, 17, 14, 18, 16, 17, 16, 15, 14, 15, 16, 17, 18, 15, 15, 17, 15, 16, 18, 17, 14, 16, 14, 16, 15, 16, 15, 17, 16, 16, 15, 15, 17, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 194 40 [16, 16, 18, 16, 16, 15, 13, 16, 15, 16, 15, 16, 15, 15, 16, 14, 16, 16, 15, 14, 15, 16, 15, 16, 17, 15, 15, 15, 20, 15, 15, 18, 15, 15, 17, 17, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 194 80 [15, 16, 16, 15, 14, 17, 15, 15, 15, 15, 19, 17, 17, 16, 17, 17, 17, 15, 16, 15, 14, 15, 15, 16, 17, 18, 16, 14, 18, 15, 16, 17, 16, 16, 17, 15, 19, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 194 120 [16, 16, 17, 15, 15, 23, 16, 16, 14, 16, 18, 17, 16, 15, 15, 16, 16, 15, 16, 17, 15, 17, 17, 15, 18, 14, 16, 15, 18, 15, 15, 18, 16, 15, 16, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 195
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 194 160 [17, 16, 15, 15, 15, 13, 15, 16, 15, 15, 16, 18, 16, 16, 14, 15, 15, 15, 14, 15, 15, 17, 18, 18, 16, 15, 15, 16, 18, 16, 15, 15, 15, 17, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 195
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 195 0 [14, 17, 15, 15, 16, 16, 16, 15, 17, 14, 17, 15, 16, 16, 14, 16, 17, 15, 15, 16, 16, 16, 16, 16, 17, 15, 14, 15, 16, 15, 17, 14, 15, 17, 15, 18, 16, 16, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 195 40 [16, 17, 17, 15, 14, 14, 16, 15, 15, 16, 16, 15, 15, 15, 15, 15, 16, 15, 15, 16, 16, 14, 14, 14, 19, 15, 17, 14, 16, 15, 17, 15, 16, 15, 18, 16, 18, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 195 80 [15, 16, 16, 19, 18, 14, 14, 16, 14, 19, 16, 16, 17, 17, 16, 17, 17, 15, 16, 18, 19, 16, 16, 16, 16, 16, 14, 15, 16, 15, 15, 17, 15, 16, 15, 18, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 195 120 [13, 15, 15, 16, 18, 15, 17, 15, 16, 16, 18, 15, 15, 16, 15, 18, 15, 16, 15, 15, 19, 15, 16, 17, 16, 15, 18, 17, 15, 14, 17, 16, 16, 16, 14, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 196
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 195 160 [17, 16, 16, 15, 16, 15, 14, 16, 17, 17, 17, 16, 16, 20, 14, 16, 17, 14, 15, 15, 16, 15, 15, 14, 17, 16, 14, 14, 15, 15, 17, 16, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 196
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 196 0 [19, 15, 15, 19, 15, 15, 14, 17, 17, 15, 17, 16, 16, 16, 15, 14, 17, 15, 17, 16, 15, 14, 16, 15, 14, 17, 16, 17, 14, 19, 15, 15, 15, 15, 15, 15, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 196 40 [16, 15, 18, 16, 15, 15, 17, 14, 15, 16, 16, 16, 15, 16, 17, 15, 15, 17, 16, 17, 15, 15, 15, 15, 15, 16, 15, 15, 16, 16, 16, 15, 15, 16, 16, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 196 80 [15, 15, 16, 17, 19, 14, 17, 15, 17, 14, 16, 15, 15, 17, 14, 16, 15, 18, 17, 15, 16, 16, 18, 16, 15, 16, 15, 14, 14, 21, 17, 15, 19, 15, 17, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 196 120 [18, 14, 16, 15, 17, 16, 18, 16, 17, 16, 18, 15, 16, 15, 15, 16, 14, 17, 15, 17, 14, 15, 15, 16, 16, 16, 15, 16, 16, 15, 16, 15, 16, 16, 14, 16, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 197
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 196 160 [15, 15, 14, 15, 19, 16, 16, 17, 18, 16, 15, 16, 15, 15, 16, 16, 18, 16, 15, 18, 16, 17, 16, 18, 14, 17, 20, 16, 15, 15, 16, 17, 16, 15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 197
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 197 0 [17, 17, 17, 16, 15, 14, 15, 20, 18, 18, 15, 15, 15, 15, 17, 14, 14, 15, 15, 16, 15, 16, 17, 15, 15, 13, 17, 16, 16, 16, 14, 16, 15, 16, 15, 17, 15, 16, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 197 40 [18, 15, 16, 15, 18, 15, 15, 17, 14, 15, 17, 14, 16, 16, 16, 20, 17, 18, 18, 19, 18, 15, 16, 18, 15, 15, 15, 15, 20, 15, 16, 14, 20, 15, 17, 17, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 197 80 [16, 17, 16, 14, 15, 15, 15, 17, 18, 15, 16, 16, 16, 17, 15, 14, 21, 15, 14, 16, 16, 14, 16, 16, 16, 17, 15, 17, 18, 14, 18, 15, 14, 15, 17, 18, 17, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 197 120 [14, 15, 15, 17, 16, 14, 17, 14, 16, 16, 16, 15, 16, 17, 14, 14, 16, 16, 15, 15, 17, 17, 16, 15, 15, 17, 16, 15, 17, 16, 16, 17, 15, 15, 18, 15, 16, 17, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 198
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 197 160 [14, 14, 14, 15, 16, 15, 16, 15, 15, 19, 16, 15, 17, 16, 17, 15, 16, 17, 17, 15, 14, 19, 16, 16, 17, 15, 15, 18, 16, 18, 17, 15, 16, 15, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
