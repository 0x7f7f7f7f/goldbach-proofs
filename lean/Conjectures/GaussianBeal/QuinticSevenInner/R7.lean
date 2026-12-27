import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL7 : List Nat := [236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252]

set_option maxHeartbeats 0 in
theorem rowsOK7 : ∀ t ∈ rowsL7, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 236
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 236 0 [17, 19, 16, 17, 15, 16, 15, 15, 14, 19, 14, 14, 17, 17, 17, 15, 16, 16, 13, 16, 16, 14, 14, 17, 16, 16, 14, 14, 14, 17, 15, 16, 14, 14, 17, 14, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 236 40 [18, 16, 15, 15, 16, 15, 19, 16, 16, 20, 17, 16, 18, 15, 16, 17, 18, 16, 18, 16, 16, 14, 16, 17, 17, 19, 16, 15, 15, 16, 17, 15, 15, 17, 15, 18, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 115
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 236 80 [16, 15, 16, 16, 15, 15, 15, 16, 14, 16, 14, 15, 18, 14, 14, 16, 15, 16, 14, 15, 15, 15, 18, 15, 16, 15, 16, 15, 15, 17, 16, 16, 14, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 116
    · obtain rfl : y = 115 := by omega
      exact good_of_flags (n := 13) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h116 : y < 156
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 236 116 [16, 17, 16, 18, 19, 15, 15, 15, 16, 17, 15, 15, 16, 16, 14, 17, 15, 16, 17, 17, 17, 15, 16, 15, 15, 14, 14, 16, 15, 15, 17, 16, 15, 15, 18, 15, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 196
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 236 156 [17, 14, 16, 16, 15, 16, 17, 15, 16, 16, 15, 18, 16, 15, 15, 17, 15, 15, 19, 14, 15, 15, 16, 18, 16, 16, 14, 16, 17, 15, 16, 16, 15, 18, 14, 14, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 236
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 236 196 [15, 16, 17, 16, 16, 15, 16, 15, 18, 16, 15, 15, 17, 15, 20, 14, 15, 15, 17, 16, 16, 16, 17, 15, 15, 14, 15, 18, 14, 15, 14, 15, 15, 20, 15, 14, 18, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 237
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 236 236 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 237
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 237 0 [16, 17, 16, 15, 15, 17, 16, 16, 17, 16, 14, 16, 15, 16, 16, 15, 18, 18, 14, 18, 15, 16, 16, 16, 16, 15, 15, 17, 14, 16, 16, 16, 19, 16, 15, 15, 15, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 237 40 [16, 17, 17, 16, 15, 15, 15, 16, 16, 17, 17, 15, 15, 14, 16, 15, 17, 14, 16, 16, 17, 13, 16, 15, 16, 14, 16, 15, 15, 14, 16, 16, 14, 15, 16, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 237 80 [17, 15, 17, 16, 15, 14, 14, 15, 19, 15, 15, 18, 17, 16, 15, 16, 15, 15, 15, 17, 15, 15, 16, 16, 16, 17, 16, 16, 18, 17, 17, 17, 17, 15, 14, 17, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 237 120 [17, 15, 14, 18, 16, 16, 14, 17, 14, 16, 15, 16, 14, 15, 16, 15, 15, 17, 15, 17, 17, 16, 16, 15, 17, 15, 15, 16, 15, 16, 16, 18, 16, 15, 17, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 237 160 [15, 17, 15, 17, 16, 15, 15, 15, 17, 16, 15, 15, 15, 15, 17, 17, 16, 16, 17, 16, 17, 15, 16, 14, 20, 17, 16, 16, 15, 16, 18, 17, 16, 14, 15, 15, 16, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 238
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 237 200 [14, 16, 16, 17, 15, 16, 14, 16, 16, 16, 16, 14, 16, 16, 17, 20, 15, 16, 15, 17, 15, 15, 18, 15, 14, 15, 17, 17, 15, 15, 16, 15, 16, 17, 14, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 238
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 238 0 [15, 17, 16, 14, 18, 15, 14, 14, 16, 16, 15, 15, 15, 16, 17, 16, 15, 17, 15, 18, 18, 15, 15, 15, 14, 18, 17, 15, 16, 16, 17, 15, 15, 15, 17, 16, 16, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 238 40 [14, 17, 15, 17, 14, 15, 16, 16, 15, 16, 13, 18, 14, 17, 14, 16, 15, 17, 16, 16, 14, 14, 15, 17, 15, 15, 16, 16, 15, 15, 17, 16, 13, 13, 15, 15, 16, 16, 13, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 238 80 [15, 16, 16, 15, 15, 14, 16, 17, 15, 18, 16, 16, 17, 15, 15, 16, 17, 15, 15, 16, 16, 15, 16, 15, 17, 15, 16, 19, 16, 15, 15, 15, 19, 17, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 238 120 [15, 14, 14, 16, 15, 14, 19, 14, 18, 18, 16, 15, 18, 14, 14, 15, 15, 15, 18, 19, 17, 16, 16, 14, 15, 16, 16, 18, 15, 16, 17, 17, 16, 15, 15, 19, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 238 160 [16, 16, 14, 15, 15, 19, 15, 15, 15, 15, 19, 14, 16, 15, 16, 15, 16, 15, 17, 17, 18, 16, 14, 15, 15, 14, 15, 16, 17, 15, 16, 18, 16, 18, 13, 20, 15, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 239
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 238 200 [15, 19, 15, 16, 16, 15, 18, 16, 15, 15, 15, 18, 15, 16, 16, 16, 17, 17, 16, 16, 15, 15, 16, 16, 17, 15, 16, 15, 17, 17, 15, 16, 15, 15, 15, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 239
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 239 0 [14, 15, 15, 17, 17, 17, 15, 17, 17, 15, 15, 16, 19, 15, 16, 16, 14, 16, 15, 17, 17, 16, 16, 14, 16, 18, 15, 16, 16, 16, 15, 16, 15, 16, 17, 16, 18, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 239 40 [16, 15, 17, 14, 16, 15, 16, 16, 14, 15, 14, 18, 18, 18, 16, 14, 15, 14, 15, 16, 15, 15, 14, 14, 15, 15, 16, 15, 16, 16, 16, 15, 18, 16, 14, 18, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 239 80 [18, 16, 17, 15, 17, 16, 16, 16, 18, 16, 16, 15, 17, 16, 18, 19, 16, 15, 16, 15, 15, 20, 17, 15, 14, 16, 18, 16, 15, 16, 15, 17, 14, 17, 16, 16, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 239 120 [17, 15, 18, 15, 15, 17, 16, 14, 14, 15, 15, 16, 13, 15, 15, 15, 14, 17, 15, 15, 16, 15, 17, 16, 15, 14, 17, 17, 18, 15, 17, 16, 17, 17, 16, 14, 16, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 239 160 [14, 18, 16, 16, 16, 15, 18, 14, 15, 15, 17, 15, 15, 15, 16, 17, 17, 16, 16, 14, 15, 17, 16, 16, 15, 14, 16, 17, 15, 16, 16, 17, 16, 14, 17, 16, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 239 200 [15, 17, 18, 17, 16, 15, 15, 16, 15, 18, 16, 17, 17, 18, 16, 16, 14, 18, 15, 16, 15, 16, 16, 16, 17, 17, 16, 15, 14, 18, 20, 15, 16, 15, 15, 15, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 240
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 240 0 [15, 15, 15, 18, 19, 17, 15, 16, 18, 14, 15, 16, 18, 16, 20, 17, 18, 18, 15, 21, 16, 16, 16, 16, 14, 17, 16, 16, 15, 18, 17, 16, 15, 15, 16, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 240 40 [17, 17, 17, 15, 18, 17, 16, 18, 15, 15, 18, 17, 15, 16, 14, 15, 16, 16, 17, 14, 15, 14, 15, 17, 17, 15, 15, 16, 17, 17, 15, 16, 20, 16, 17, 16, 16, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 240 80 [16, 15, 19, 16, 17, 14, 14, 17, 15, 15, 15, 18, 15, 15, 16, 16, 16, 17, 14, 17, 16, 16, 16, 17, 15, 14, 17, 16, 17, 16, 16, 16, 14, 13, 18, 16, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 240 120 [16, 15, 15, 17, 15, 16, 19, 14, 18, 17, 16, 14, 19, 16, 17, 19, 20, 17, 15, 18, 15, 18, 14, 17, 17, 16, 14, 15, 17, 15, 17, 17, 18, 16, 15, 15, 14, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 240 160 [15, 16, 17, 16, 17, 16, 15, 14, 16, 16, 17, 15, 15, 15, 13, 16, 16, 17, 16, 16, 16, 16, 15, 14, 16, 17, 15, 16, 16, 17, 14, 16, 16, 15, 14, 16, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 240 200 [15, 15, 18, 16, 18, 15, 15, 15, 16, 17, 15, 14, 16, 16, 16, 14, 15, 14, 17, 16, 14, 17, 15, 17, 15, 21, 15, 15, 18, 17, 18, 17, 17, 17, 14, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 241
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 240 240 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 241
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 241 0 [18, 14, 18, 16, 17, 18, 17, 15, 19, 17, 16, 15, 14, 15, 17, 21, 16, 17, 15, 16, 15, 15, 16, 14, 15, 15, 18, 14, 16, 16, 16, 15, 15, 15, 16, 14, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 241 40 [14, 17, 16, 16, 17, 16, 15, 17, 19, 15, 15, 15, 18, 16, 15, 15, 18, 16, 17, 17, 15, 17, 15, 17, 16, 18, 15, 18, 14, 17, 17, 15, 18, 17, 15, 15, 15, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 241 80 [18, 16, 14, 14, 17, 16, 16, 15, 16, 15, 15, 15, 15, 15, 16, 16, 14, 16, 16, 16, 14, 14, 15, 17, 16, 16, 15, 16, 15, 15, 15, 15, 16, 16, 20, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 241 120 [17, 16, 15, 14, 15, 16, 15, 16, 15, 15, 16, 15, 17, 14, 15, 16, 15, 18, 14, 16, 17, 18, 17, 15, 15, 15, 16, 14, 14, 20, 15, 14, 17, 16, 17, 16, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 241 160 [17, 15, 14, 16, 15, 15, 15, 17, 17, 17, 16, 14, 15, 16, 15, 17, 16, 16, 15, 15, 17, 17, 15, 17, 15, 19, 18, 15, 18, 16, 15, 17, 17, 16, 16, 14, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 241 200 [15, 15, 14, 16, 15, 15, 15, 17, 17, 16, 15, 17, 16, 17, 20, 17, 15, 14, 15, 16, 16, 14, 15, 14, 15, 15, 15, 14, 14, 16, 14, 16, 17, 15, 15, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 242
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 241 240 [16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 242
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 242 0 [17, 16, 16, 19, 15, 15, 17, 16, 16, 15, 14, 15, 15, 16, 15, 16, 15, 15, 16, 16, 15, 16, 15, 15, 16, 16, 16, 14, 15, 14, 16, 15, 14, 16, 14, 16, 16, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 242 40 [14, 20, 15, 19, 17, 16, 16, 16, 15, 16, 15, 15, 18, 18, 15, 14, 15, 18, 17, 16, 16, 15, 21, 15, 15, 16, 15, 14, 17, 18, 16, 16, 16, 15, 15, 15, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 242 80 [17, 16, 16, 14, 16, 15, 16, 18, 16, 15, 14, 16, 16, 19, 15, 15, 16, 18, 16, 14, 15, 16, 15, 16, 16, 16, 18, 15, 17, 14, 15, 15, 15, 15, 16, 16, 15, 13, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 242 120 [14, 17, 15, 17, 14, 16, 17, 15, 16, 15, 15, 16, 17, 15, 16, 16, 15, 16, 16, 18, 15, 19, 15, 18, 16, 14, 16, 17, 16, 16, 16, 13, 15, 15, 18, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 242 160 [16, 15, 16, 15, 16, 15, 15, 17, 13, 18, 15, 15, 15, 18, 18, 16, 16, 14, 15, 16, 16, 18, 15, 19, 16, 15, 17, 17, 15, 16, 18, 18, 15, 16, 18, 13, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 242 200 [16, 14, 16, 17, 16, 15, 15, 16, 18, 17, 17, 16, 15, 16, 15, 16, 15, 16, 16, 17, 15, 14, 20, 16, 17, 15, 15, 14, 18, 14, 18, 14, 16, 16, 18, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 243
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 242 240 [16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 243
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 243 0 [15, 18, 15, 15, 16, 15, 15, 14, 15, 15, 17, 16, 17, 15, 18, 15, 15, 15, 15, 16, 16, 16, 15, 16, 15, 17, 16, 14, 18, 16, 15, 18, 15, 16, 15, 15, 16, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 243 40 [14, 16, 16, 16, 17, 15, 14, 16, 16, 16, 16, 17, 16, 14, 14, 15, 14, 15, 15, 16, 14, 14, 15, 18, 16, 17, 15, 14, 16, 15, 15, 15, 18, 15, 17, 17, 15, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 243 80 [15, 17, 17, 14, 14, 18, 17, 16, 14, 15, 16, 15, 15, 16, 14, 15, 16, 16, 14, 15, 18, 18, 16, 16, 15, 15, 16, 16, 19, 15, 17, 16, 17, 16, 17, 17, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 243 120 [17, 15, 18, 16, 18, 17, 16, 15, 14, 15, 15, 15, 15, 16, 16, 15, 18, 16, 16, 16, 16, 17, 17, 14, 21, 15, 16, 18, 14, 17, 14, 17, 15, 17, 17, 15, 14, 16, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 243 160 [16, 19, 19, 16, 15, 17, 15, 14, 15, 16, 15, 15, 16, 15, 16, 16, 17, 17, 14, 17, 16, 18, 15, 17, 15, 16, 17, 15, 15, 16, 15, 15, 15, 15, 16, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 243 200 [14, 15, 16, 18, 16, 15, 16, 18, 16, 16, 15, 15, 16, 16, 13, 18, 15, 16, 16, 16, 15, 17, 18, 16, 17, 18, 14, 16, 17, 17, 15, 17, 15, 16, 16, 16, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 244
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 243 240 [15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 244
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 244 0 [17, 19, 16, 15, 16, 16, 15, 14, 15, 16, 17, 17, 15, 15, 16, 17, 14, 16, 18, 15, 14, 16, 15, 16, 15, 16, 16, 15, 17, 20, 17, 18, 15, 16, 15, 15, 16, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 244 40 [19, 15, 16, 16, 16, 15, 16, 16, 15, 17, 13, 14, 17, 14, 14, 14, 15, 15, 15, 18, 15, 16, 15, 17, 15, 16, 16, 13, 13, 17, 16, 16, 16, 14, 15, 17, 14, 15, 18, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 244 80 [15, 17, 17, 17, 17, 15, 16, 18, 17, 17, 16, 16, 16, 15, 18, 17, 15, 20, 16, 16, 14, 17, 18, 14, 16, 15, 14, 16, 17, 16, 15, 14, 16, 19, 15, 17, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 244 120 [15, 15, 17, 16, 16, 17, 16, 15, 15, 15, 20, 18, 15, 16, 17, 17, 16, 16, 14, 15, 17, 15, 16, 18, 16, 18, 16, 16, 15, 16, 16, 17, 20, 16, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 244 160 [16, 19, 16, 17, 15, 15, 16, 14, 18, 15, 18, 17, 15, 16, 15, 15, 16, 13, 14, 14, 17, 15, 14, 15, 19, 15, 16, 17, 18, 15, 13, 17, 18, 14, 14, 16, 18, 17, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 244 200 [15, 15, 17, 14, 17, 15, 15, 14, 17, 16, 17, 15, 16, 16, 15, 18, 17, 15, 16, 16, 16, 16, 15, 18, 14, 16, 16, 15, 14, 16, 16, 17, 16, 15, 15, 16, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 245
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 244 240 [24, 17, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 245
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 245 0 [17, 16, 17, 17, 16, 14, 15, 16, 17, 15, 16, 15, 16, 15, 16, 15, 17, 15, 17, 15, 16, 15, 16, 15, 17, 16, 17, 15, 15, 17, 15, 16, 16, 15, 14, 16, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 245 40 [15, 20, 17, 15, 14, 17, 14, 16, 16, 17, 16, 17, 15, 14, 16, 16, 15, 16, 15, 16, 14, 14, 16, 15, 16, 16, 14, 15, 17, 17, 15, 16, 17, 15, 15, 15, 19, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 245 80 [17, 16, 14, 17, 14, 16, 20, 17, 15, 15, 17, 16, 15, 16, 16, 17, 15, 17, 15, 16, 15, 15, 18, 15, 15, 16, 15, 17, 16, 17, 15, 18, 15, 15, 14, 16, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 245 120 [17, 18, 15, 15, 17, 16, 17, 15, 15, 16, 15, 16, 16, 14, 17, 15, 15, 17, 15, 16, 15, 17, 16, 15, 15, 16, 17, 20, 18, 15, 17, 16, 14, 16, 16, 17, 16, 17, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 245 160 [15, 16, 16, 18, 16, 16, 15, 15, 14, 18, 15, 16, 15, 18, 15, 15, 16, 16, 14, 14, 17, 21, 18, 15, 21, 17, 17, 15, 14, 14, 17, 14, 19, 16, 16, 14, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 245 200 [14, 17, 16, 16, 15, 15, 14, 16, 15, 14, 14, 16, 17, 16, 15, 16, 17, 15, 17, 17, 15, 16, 17, 16, 16, 15, 16, 16, 17, 14, 17, 15, 15, 14, 16, 16, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 246
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 245 240 [15, 17, 17, 19, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 246
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 246 0 [15, 17, 15, 16, 15, 15, 14, 18, 16, 17, 16, 16, 16, 17, 17, 16, 16, 17, 16, 16, 14, 17, 17, 16, 16, 16, 18, 15, 16, 13, 15, 17, 14, 16, 14, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 246 40 [16, 17, 15, 15, 14, 16, 14, 15, 15, 15, 16, 17, 17, 16, 15, 14, 15, 16, 18, 16, 17, 18, 16, 14, 14, 16, 15, 14, 17, 18, 18, 14, 17, 14, 15, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 246 80 [16, 15, 16, 15, 14, 17, 15, 15, 17, 17, 17, 18, 15, 14, 16, 15, 15, 15, 15, 15, 16, 18, 16, 16, 15, 16, 16, 15, 17, 15, 14, 17, 15, 17, 17, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 246 120 [16, 16, 15, 18, 15, 15, 18, 16, 15, 17, 19, 18, 15, 18, 15, 17, 14, 16, 16, 16, 15, 15, 16, 17, 16, 15, 20, 18, 15, 16, 15, 14, 18, 15, 14, 14, 13, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 246 160 [16, 17, 16, 17, 14, 16, 15, 17, 16, 17, 16, 15, 16, 15, 16, 16, 16, 21, 16, 16, 14, 16, 16, 15, 16, 14, 15, 15, 14, 16, 17, 17, 16, 16, 16, 15, 16, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 246 200 [15, 16, 19, 15, 17, 16, 15, 17, 19, 16, 15, 15, 15, 18, 17, 15, 14, 15, 16, 17, 17, 14, 16, 15, 15, 19, 16, 15, 16, 14, 16, 16, 14, 15, 16, 16, 20, 16, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 247
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 246 240 [16, 15, 14, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 247
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 247 0 [15, 16, 19, 19, 15, 16, 18, 16, 15, 16, 17, 15, 17, 15, 16, 16, 16, 15, 18, 16, 15, 15, 14, 17, 15, 14, 16, 15, 17, 18, 16, 15, 14, 16, 13, 16, 19, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 247 40 [15, 16, 17, 17, 15, 14, 18, 16, 14, 18, 16, 19, 14, 18, 17, 15, 16, 14, 16, 16, 16, 17, 17, 15, 16, 16, 17, 15, 15, 17, 15, 16, 14, 14, 15, 16, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 247 80 [17, 16, 14, 16, 14, 17, 16, 15, 15, 15, 15, 16, 19, 16, 16, 16, 15, 17, 16, 16, 15, 15, 15, 16, 16, 13, 15, 15, 15, 16, 17, 15, 15, 15, 16, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 247 120 [16, 15, 16, 16, 16, 16, 15, 17, 15, 15, 17, 15, 16, 14, 15, 18, 15, 19, 16, 15, 15, 18, 16, 16, 16, 14, 20, 15, 15, 15, 16, 15, 16, 15, 16, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 247 160 [15, 16, 15, 20, 16, 16, 15, 14, 16, 16, 15, 14, 17, 16, 17, 19, 17, 16, 17, 17, 16, 15, 16, 19, 16, 14, 16, 15, 19, 15, 15, 15, 16, 16, 15, 14, 16, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 247 200 [15, 16, 15, 17, 14, 16, 15, 17, 15, 19, 15, 17, 15, 17, 15, 20, 16, 15, 16, 14, 23, 15, 16, 14, 15, 15, 15, 15, 16, 20, 15, 18, 15, 14, 21, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 248
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 247 240 [15, 16, 16, 15, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 248
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 248 0 [15, 16, 15, 15, 15, 14, 16, 17, 18, 14, 15, 15, 15, 14, 16, 17, 15, 16, 17, 17, 15, 15, 17, 17, 15, 15, 17, 14, 16, 17, 17, 15, 15, 16, 16, 17, 16, 14, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 248 40 [15, 15, 16, 15, 17, 17, 18, 15, 17, 14, 16, 15, 16, 19, 15, 21, 15, 17, 18, 17, 14, 14, 14, 15, 16, 15, 18, 15, 14, 16, 14, 15, 15, 15, 16, 17, 14, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 248 80 [15, 18, 16, 16, 15, 14, 16, 15, 16, 14, 18, 16, 18, 14, 16, 15, 17, 16, 16, 18, 15, 16, 15, 16, 14, 15, 15, 16, 16, 15, 15, 19, 14, 15, 19, 15, 17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 248 120 [14, 15, 15, 14, 18, 19, 16, 15, 14, 19, 15, 14, 14, 15, 16, 18, 19, 16, 17, 17, 14, 16, 18, 18, 15, 16, 16, 16, 15, 16, 16, 16, 17, 16, 16, 15, 16, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 248 160 [17, 15, 15, 16, 17, 15, 17, 17, 16, 16, 15, 15, 14, 15, 15, 16, 16, 17, 14, 17, 15, 15, 14, 15, 15, 19, 16, 18, 16, 17, 17, 17, 14, 15, 17, 14, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 248 200 [15, 14, 15, 16, 16, 17, 17, 15, 15, 16, 14, 15, 16, 15, 16, 15, 16, 15, 21, 16, 16, 16, 18, 17, 15, 15, 17, 15, 15, 15, 17, 15, 15, 16, 14, 14, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 249
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 248 240 [17, 16, 15, 16, 14, 16, 19, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 249
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 249 0 [15, 14, 19, 16, 15, 15, 14, 14, 16, 15, 18, 16, 14, 15, 16, 16, 16, 15, 13, 16, 17, 15, 15, 17, 22, 16, 16, 17, 14, 16, 17, 16, 16, 15, 16, 16, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 249 40 [15, 16, 16, 15, 15, 17, 16, 16, 17, 15, 15, 17, 17, 16, 16, 15, 14, 14, 16, 17, 15, 14, 15, 15, 15, 16, 15, 16, 17, 16, 16, 17, 16, 15, 16, 14, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 249 80 [18, 14, 17, 15, 15, 17, 17, 15, 16, 15, 19, 15, 15, 16, 17, 17, 18, 18, 18, 16, 16, 16, 17, 15, 16, 18, 17, 17, 16, 15, 18, 15, 16, 15, 17, 15, 14, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 249 120 [14, 15, 18, 15, 17, 16, 14, 15, 15, 16, 14, 17, 15, 15, 16, 17, 20, 17, 17, 17, 16, 16, 17, 15, 15, 17, 17, 16, 16, 17, 15, 15, 15, 14, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 249 160 [17, 14, 18, 15, 16, 15, 16, 15, 16, 16, 15, 14, 15, 16, 16, 15, 16, 15, 16, 15, 16, 16, 15, 16, 15, 14, 16, 14, 14, 15, 16, 18, 16, 15, 14, 18, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 249 200 [16, 15, 18, 18, 16, 14, 15, 18, 15, 18, 15, 15, 16, 16, 15, 19, 14, 17, 15, 15, 16, 15, 15, 17, 15, 16, 16, 15, 15, 17, 14, 18, 17, 14, 16, 17, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 250
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 249 240 [15, 18, 16, 14, 16, 14, 16, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 250
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 250 0 [15, 15, 16, 15, 15, 16, 15, 15, 16, 16, 14, 15, 17, 15, 16, 15, 17, 17, 15, 15, 16, 13, 15, 15, 14, 16, 17, 14, 16, 14, 16, 18, 16, 18, 17, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 250 40 [15, 18, 15, 19, 18, 14, 14, 15, 16, 17, 18, 16, 14, 17, 17, 16, 14, 16, 14, 16, 15, 18, 16, 16, 16, 15, 18, 15, 15, 16, 15, 15, 16, 15, 16, 18, 16, 18, 16, 22] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 250 80 [16, 15, 15, 15, 15, 15, 17, 18, 18, 15, 16, 15, 16, 16, 17, 16, 16, 16, 16, 17, 15, 19, 17, 17, 17, 16, 15, 16, 15, 18, 16, 17, 15, 18, 16, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 250 120 [14, 17, 15, 15, 17, 17, 17, 17, 15, 17, 18, 14, 17, 15, 16, 15, 18, 14, 17, 17, 16, 17, 17, 15, 14, 18, 15, 15, 17, 18, 16, 14, 15, 18, 15, 15, 16, 19, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 250 160 [19, 17, 13, 17, 18, 17, 15, 16, 15, 15, 16, 13, 15, 16, 18, 15, 17, 16, 15, 15, 15, 15, 14, 16, 14, 16, 16, 15, 15, 18, 14, 17, 16, 15, 14, 15, 16, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 250 200 [15, 16, 16, 17, 16, 15, 17, 16, 17, 17, 16, 16, 15, 15, 17, 14, 16, 17, 16, 16, 15, 17, 15, 16, 16, 16, 17, 14, 16, 16, 19, 16, 15, 16, 18, 14, 16, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 250
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 250 240 [17, 18, 17, 14, 15, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 251
    · obtain rfl : y = 250 := by omega
      exact good_of_flags (n := 16) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 251
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 251 0 [13, 17, 15, 16, 16, 16, 15, 17, 16, 14, 17, 15, 18, 15, 14, 16, 16, 16, 15, 14, 17, 15, 16, 16, 16, 16, 16, 15, 15, 19, 15, 16, 15, 15, 16, 14, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 251 40 [16, 15, 16, 15, 16, 15, 15, 16, 19, 16, 14, 16, 15, 15, 15, 15, 16, 14, 16, 17, 15, 13, 15, 18, 17, 16, 18, 15, 16, 16, 15, 14, 15, 15, 17, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 251 80 [16, 16, 17, 16, 14, 14, 14, 15, 16, 16, 16, 17, 17, 16, 15, 15, 16, 16, 17, 15, 15, 14, 16, 16, 16, 16, 15, 16, 15, 18, 16, 15, 17, 19, 19, 16, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 251 120 [16, 16, 12, 16, 16, 15, 15, 15, 14, 16, 16, 19, 14, 14, 15, 16, 16, 15, 16, 16, 16, 15, 16, 15, 16, 16, 16, 16, 16, 17, 15, 17, 16, 15, 14, 16, 17, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 251 160 [15, 15, 14, 15, 16, 17, 16, 17, 16, 16, 16, 17, 17, 15, 16, 15, 18, 15, 16, 15, 17, 16, 17, 13, 14, 16, 18, 14, 15, 16, 17, 16, 17, 14, 15, 14, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 251 200 [18, 16, 17, 18, 15, 16, 14, 17, 16, 17, 16, 16, 16, 19, 16, 14, 16, 15, 15, 15, 14, 14, 16, 15, 16, 18, 15, 17, 15, 16, 16, 15, 17, 16, 16, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 252
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 251 240 [17, 15, 18, 15, 15, 15, 15, 16, 14, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 252
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 252 0 [17, 17, 16, 16, 18, 17, 16, 15, 14, 18, 16, 16, 15, 19, 16, 15, 15, 16, 16, 15, 16, 15, 16, 17, 17, 15, 14, 16, 14, 15, 15, 15, 15, 15, 15, 16, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 252 40 [16, 15, 17, 15, 16, 17, 15, 16, 15, 16, 15, 17, 18, 16, 15, 17, 15, 16, 16, 15, 15, 15, 17, 17, 15, 18, 16, 17, 14, 15, 17, 16, 15, 17, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 252 80 [18, 15, 16, 14, 14, 14, 19, 17, 13, 15, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 17, 15, 15, 15, 15, 15, 16, 15, 16, 17, 17, 15, 14, 16, 14, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 252 120 [16, 16, 15, 14, 16, 17, 17, 17, 16, 15, 14, 16, 18, 15, 17, 17, 16, 14, 15, 15, 15, 16, 15, 15, 16, 14, 17, 16, 17, 14, 14, 15, 15, 17, 16, 15, 15, 19, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 252 160 [14, 15, 14, 15, 16, 19, 17, 15, 15, 14, 15, 17, 16, 16, 18, 15, 18, 19, 17, 17, 16, 17, 14, 14, 17, 15, 15, 18, 15, 16, 18, 14, 17, 14, 16, 15, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 252 200 [17, 17, 16, 15, 16, 15, 16, 17, 15, 20, 16, 15, 16, 16, 15, 16, 14, 16, 16, 16, 17, 16, 15, 16, 13, 17, 15, 15, 15, 14, 15, 17, 15, 16, 16, 17, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 253
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 252 240 [16, 16, 16, 15, 14, 18, 16, 15, 19, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
