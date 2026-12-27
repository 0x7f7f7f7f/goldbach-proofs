import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL10 : List Nat := [284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297]

set_option maxHeartbeats 0 in
theorem rowsOK10 : ∀ t ∈ rowsL10, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 284
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 284 0 [15, 16, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 15, 16, 17, 15, 17, 14, 15, 15, 15, 16, 18, 17, 17, 16, 15, 16, 15, 14, 15, 16, 16, 18, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 284 40 [14, 14, 16, 16, 15, 18, 15, 14, 14, 16, 15, 16, 16, 18, 15, 14, 15, 17, 16, 18, 19, 19, 15, 16, 14, 17, 15, 15, 14, 15, 17, 16, 15, 15, 16, 15, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 284 80 [15, 15, 15, 17, 15, 15, 16, 16, 16, 16, 15, 15, 17, 20, 16, 16, 19, 15, 15, 16, 16, 15, 16, 14, 15, 17, 16, 15, 15, 17, 16, 15, 16, 17, 15, 19, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 284 120 [16, 15, 16, 21, 17, 15, 15, 17, 14, 21, 15, 18, 16, 17, 16, 16, 17, 15, 15, 16, 18, 15, 15, 14, 15, 18, 16, 16, 17, 15, 15, 15, 16, 16, 14, 15, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 284 160 [18, 19, 15, 17, 17, 16, 15, 16, 15, 17, 15, 16, 15, 19, 18, 15, 15, 15, 15, 16, 15, 17, 14, 19, 15, 16, 16, 15, 19, 19, 16, 15, 19, 16, 16, 15, 16, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 284 200 [17, 19, 17, 14, 15, 18, 16, 14, 16, 15, 17, 17, 15, 15, 16, 17, 15, 17, 16, 15, 15, 15, 16, 16, 16, 15, 16, 16, 15, 16, 16, 14, 17, 16, 15, 17, 15, 15, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 284 240 [15, 16, 17, 16, 15, 16, 14, 15, 17, 16, 14, 16, 17, 15, 16, 16, 15, 15, 14, 16, 15, 15, 16, 17, 18, 17, 15, 19, 16, 16, 16, 15, 15, 18, 19, 15, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 285
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 284 280 [18, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 285
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 285 0 [16, 17, 17, 17, 15, 18, 17, 15, 16, 16, 16, 14, 15, 19, 15, 15, 16, 15, 15, 14, 15, 16, 15, 15, 15, 17, 16, 16, 15, 15, 14, 15, 15, 18, 14, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 285 40 [15, 14, 15, 17, 15, 15, 17, 17, 16, 14, 17, 16, 16, 16, 16, 16, 16, 17, 18, 15, 17, 19, 16, 18, 17, 18, 14, 17, 16, 16, 14, 15, 15, 15, 15, 16, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 285 80 [18, 17, 14, 17, 18, 17, 17, 16, 15, 16, 14, 15, 15, 14, 16, 16, 16, 14, 15, 15, 17, 15, 16, 18, 16, 15, 15, 15, 18, 16, 16, 17, 15, 16, 14, 15, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 285 120 [18, 16, 16, 15, 16, 17, 16, 17, 16, 17, 18, 15, 16, 16, 17, 14, 15, 15, 16, 14, 16, 15, 16, 15, 15, 15, 16, 16, 16, 15, 15, 16, 16, 16, 15, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 285 160 [15, 15, 16, 14, 14, 14, 15, 15, 16, 15, 14, 15, 15, 15, 15, 15, 18, 18, 15, 15, 18, 17, 16, 14, 17, 15, 14, 15, 15, 17, 17, 14, 17, 16, 15, 15, 16, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 285 200 [18, 14, 15, 15, 15, 15, 15, 17, 14, 16, 16, 16, 15, 14, 13, 16, 18, 14, 18, 14, 15, 15, 15, 15, 15, 16, 15, 15, 16, 15, 16, 16, 15, 16, 16, 18, 19, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 285 240 [15, 15, 17, 18, 15, 16, 15, 15, 15, 14, 19, 16, 18, 15, 17, 15, 16, 15, 19, 16, 15, 14, 14, 19, 14, 16, 16, 16, 15, 15, 14, 15, 15, 17, 16, 15, 14, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 286
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 285 280 [16, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 286
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 286 0 [15, 15, 18, 18, 16, 18, 16, 15, 16, 18, 16, 16, 17, 19, 15, 14, 15, 15, 18, 14, 16, 15, 16, 15, 15, 16, 15, 14, 14, 15, 16, 18, 15, 15, 15, 16, 18, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 286 40 [15, 16, 15, 17, 16, 17, 15, 15, 16, 16, 15, 15, 18, 16, 14, 18, 17, 18, 15, 15, 16, 14, 16, 17, 16, 17, 16, 16, 15, 16, 16, 17, 17, 17, 16, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 286 80 [15, 15, 18, 16, 15, 15, 14, 15, 16, 15, 16, 17, 15, 15, 15, 18, 15, 16, 14, 16, 15, 15, 15, 16, 14, 16, 17, 14, 17, 16, 16, 17, 15, 14, 15, 18, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 286 120 [15, 16, 15, 16, 16, 15, 17, 19, 15, 16, 15, 15, 15, 15, 16, 16, 18, 15, 19, 17, 14, 15, 16, 16, 15, 17, 16, 14, 15, 15, 14, 16, 15, 15, 15, 15, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 286 160 [17, 15, 15, 15, 13, 16, 18, 19, 15, 16, 17, 16, 14, 17, 14, 16, 15, 16, 18, 16, 16, 15, 15, 16, 16, 15, 16, 16, 17, 16, 14, 15, 14, 16, 17, 17, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 286 200 [18, 15, 18, 16, 15, 16, 15, 15, 15, 18, 14, 16, 15, 17, 14, 14, 15, 16, 18, 15, 16, 15, 15, 15, 16, 16, 17, 16, 16, 16, 16, 17, 18, 17, 14, 15, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 259
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 286 240 [17, 15, 15, 15, 17, 16, 17, 15, 19, 18, 19, 15, 16, 19, 14, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 260
    · obtain rfl : y = 259 := by omega
      exact good_of_flags (n := 14) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h260 : y < 287
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 286 260 [15, 18, 15, 15, 16, 17, 15, 15, 14, 16, 15, 15, 16, 15, 16, 16, 16, 14, 16, 17, 18, 17, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 287
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 287 0 [17, 15, 15, 15, 16, 14, 18, 15, 16, 19, 16, 15, 17, 16, 15, 16, 20, 15, 15, 16, 15, 15, 14, 16, 16, 16, 15, 16, 15, 17, 15, 16, 14, 17, 16, 14, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 287 40 [19, 17, 15, 15, 16, 16, 15, 17, 15, 15, 15, 16, 17, 15, 17, 17, 15, 15, 16, 16, 15, 17, 15, 18, 16, 14, 21, 17, 15, 15, 15, 16, 15, 16, 17, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 287 80 [15, 15, 15, 15, 16, 17, 15, 15, 14, 17, 16, 16, 15, 18, 19, 17, 16, 16, 19, 15, 15, 15, 14, 15, 15, 14, 16, 19, 16, 16, 16, 14, 17, 15, 17, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 287 120 [16, 15, 16, 17, 16, 15, 14, 15, 17, 18, 20, 16, 15, 15, 17, 17, 15, 16, 15, 16, 19, 16, 15, 16, 15, 15, 17, 16, 15, 15, 15, 16, 15, 17, 17, 16, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 287 160 [15, 14, 15, 15, 14, 17, 18, 15, 17, 16, 15, 16, 16, 16, 15, 14, 14, 16, 15, 16, 16, 15, 15, 15, 14, 17, 15, 14, 19, 16, 15, 16, 15, 15, 17, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 287 200 [16, 15, 16, 16, 16, 15, 18, 15, 19, 16, 15, 16, 17, 17, 16, 16, 16, 16, 14, 16, 16, 17, 14, 17, 15, 14, 15, 16, 16, 15, 15, 18, 17, 14, 16, 16, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 287 240 [15, 15, 15, 15, 17, 18, 16, 19, 16, 15, 15, 15, 16, 15, 16, 17, 17, 17, 16, 15, 15, 15, 16, 13, 16, 15, 15, 18, 17, 16, 15, 14, 17, 15, 16, 14, 15, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 288
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 287 280 [20, 16, 16, 14, 15, 14, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 288
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 288 0 [14, 18, 15, 17, 15, 14, 15, 17, 15, 15, 15, 16, 14, 16, 15, 15, 15, 20, 15, 18, 14, 15, 14, 14, 16, 16, 15, 18, 15, 16, 14, 16, 15, 15, 18, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 288 40 [16, 17, 19, 18, 15, 16, 16, 16, 16, 16, 16, 15, 16, 15, 15, 16, 16, 16, 16, 15, 15, 17, 16, 15, 14, 15, 16, 15, 17, 17, 15, 15, 16, 15, 15, 16, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 288 80 [17, 15, 16, 16, 15, 16, 16, 15, 18, 16, 17, 16, 15, 17, 17, 15, 16, 16, 17, 15, 16, 15, 14, 16, 20, 16, 16, 16, 19, 15, 15, 15, 15, 17, 14, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 288 120 [15, 17, 14, 15, 16, 15, 16, 17, 17, 17, 14, 18, 15, 15, 15, 17, 15, 17, 17, 17, 16, 18, 15, 17, 17, 17, 17, 17, 17, 16, 17, 18, 15, 14, 16, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 288 160 [15, 14, 16, 17, 15, 18, 16, 18, 15, 16, 15, 15, 18, 16, 16, 14, 16, 17, 15, 16, 17, 18, 15, 18, 15, 16, 15, 16, 16, 17, 18, 15, 15, 17, 16, 14, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 288 200 [17, 16, 17, 16, 16, 15, 16, 16, 17, 16, 17, 16, 15, 15, 15, 17, 15, 15, 16, 16, 17, 16, 16, 16, 15, 16, 17, 16, 16, 15, 16, 15, 14, 16, 17, 15, 17, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 288 240 [15, 14, 16, 18, 15, 16, 16, 16, 15, 16, 15, 15, 16, 18, 17, 16, 17, 15, 18, 15, 14, 17, 14, 17, 16, 15, 17, 14, 16, 17, 16, 18, 18, 17, 13, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 289
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 288 280 [16, 18, 15, 17, 17, 15, 17, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 289
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 289 0 [15, 15, 18, 18, 14, 16, 14, 16, 18, 14, 16, 15, 16, 14, 15, 14, 16, 15, 17, 15, 15, 16, 15, 16, 16, 15, 17, 16, 16, 19, 15, 16, 17, 16, 15, 16, 19, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 289 40 [15, 18, 15, 15, 15, 16, 16, 19, 17, 15, 18, 15, 14, 16, 15, 15, 16, 16, 13, 16, 14, 14, 16, 16, 14, 17, 16, 16, 17, 16, 14, 14, 16, 15, 15, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 289 80 [14, 16, 16, 16, 15, 15, 16, 15, 14, 16, 15, 15, 18, 15, 15, 15, 17, 16, 15, 15, 16, 16, 17, 16, 16, 15, 17, 17, 16, 15, 17, 15, 16, 14, 16, 17, 18, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 289 120 [14, 15, 14, 16, 14, 17, 16, 15, 17, 16, 17, 15, 15, 18, 16, 15, 14, 18, 17, 14, 18, 15, 14, 16, 16, 16, 17, 17, 15, 19, 16, 18, 16, 15, 17, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 289 160 [16, 17, 16, 18, 14, 16, 16, 17, 14, 17, 14, 18, 15, 16, 14, 16, 17, 16, 16, 15, 14, 17, 16, 16, 16, 14, 16, 16, 14, 16, 16, 16, 14, 16, 17, 14, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 289 200 [15, 18, 15, 17, 15, 15, 16, 17, 15, 15, 16, 17, 15, 14, 16, 23, 14, 14, 17, 15, 16, 15, 16, 16, 17, 15, 14, 16, 18, 15, 15, 16, 14, 20, 16, 15, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 289 240 [15, 15, 16, 15, 16, 14, 18, 14, 15, 18, 18, 15, 17, 14, 17, 16, 15, 15, 15, 14, 16, 15, 17, 15, 15, 17, 18, 16, 18, 15, 18, 17, 15, 16, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 290
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 289 280 [16, 17, 16, 16, 15, 16, 17, 15, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 290
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 290 0 [15, 14, 15, 17, 15, 16, 15, 16, 15, 17, 16, 16, 17, 15, 15, 17, 15, 14, 19, 15, 16, 16, 19, 14, 14, 15, 15, 15, 16, 18, 18, 16, 17, 15, 15, 15, 14, 13, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 290 40 [16, 16, 16, 15, 15, 16, 15, 15, 16, 15, 14, 18, 16, 16, 17, 15, 16, 16, 17, 15, 15, 17, 13, 13, 16, 16, 15, 16, 19, 15, 16, 15, 15, 16, 17, 15, 18, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 290 80 [17, 15, 17, 16, 15, 20, 16, 15, 15, 16, 15, 18, 15, 15, 16, 16, 17, 16, 16, 15, 17, 14, 18, 18, 15, 15, 15, 15, 15, 17, 17, 15, 15, 17, 15, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 290 120 [16, 17, 16, 16, 15, 16, 18, 16, 16, 17, 16, 16, 14, 14, 15, 16, 15, 15, 16, 16, 16, 15, 15, 16, 20, 17, 14, 16, 14, 16, 15, 16, 17, 16, 16, 18, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 290 160 [16, 15, 16, 16, 15, 20, 15, 15, 17, 15, 15, 18, 15, 16, 17, 14, 16, 17, 17, 16, 16, 16, 15, 16, 16, 14, 17, 18, 20, 15, 18, 15, 16, 15, 15, 16, 17, 16, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 290 200 [15, 17, 15, 16, 15, 16, 15, 16, 16, 15, 17, 14, 18, 15, 16, 14, 17, 15, 15, 15, 16, 14, 15, 18, 15, 15, 16, 17, 15, 15, 16, 16, 15, 18, 15, 15, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 290 240 [15, 16, 16, 18, 15, 15, 16, 15, 18, 16, 17, 16, 17, 16, 14, 15, 15, 15, 15, 18, 15, 14, 16, 15, 15, 15, 16, 16, 14, 16, 16, 18, 18, 16, 16, 15, 14, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 291
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 290 280 [16, 14, 15, 16, 17, 14, 17, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 291
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 291 0 [21, 16, 15, 16, 16, 18, 15, 16, 16, 15, 18, 17, 15, 15, 16, 16, 15, 18, 16, 17, 15, 15, 15, 15, 14, 16, 15, 18, 16, 17, 17, 15, 18, 16, 17, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 291 40 [16, 17, 14, 16, 15, 16, 16, 17, 14, 15, 19, 15, 16, 15, 15, 17, 16, 16, 15, 15, 18, 16, 15, 16, 15, 15, 14, 15, 16, 17, 15, 15, 16, 15, 15, 17, 15, 17, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 291 80 [15, 16, 15, 16, 17, 18, 16, 14, 16, 17, 16, 16, 15, 20, 15, 16, 15, 16, 16, 16, 13, 14, 15, 15, 15, 18, 15, 17, 17, 14, 15, 17, 16, 16, 16, 15, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 291 120 [15, 16, 15, 17, 17, 16, 15, 17, 18, 16, 15, 17, 15, 17, 15, 15, 15, 14, 16, 17, 15, 14, 18, 17, 15, 15, 16, 14, 14, 16, 15, 15, 16, 16, 18, 15, 14, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 291 160 [16, 16, 15, 16, 16, 17, 15, 15, 15, 15, 15, 14, 15, 17, 18, 16, 16, 16, 17, 16, 17, 15, 16, 18, 17, 16, 15, 17, 17, 19, 17, 16, 15, 16, 17, 14, 14, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 291 200 [14, 15, 15, 18, 15, 16, 16, 15, 14, 15, 16, 14, 17, 16, 14, 16, 14, 14, 19, 15, 14, 18, 14, 14, 15, 18, 15, 15, 16, 16, 16, 16, 16, 17, 16, 16, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 291 240 [17, 14, 16, 16, 15, 17, 15, 15, 16, 14, 17, 19, 21, 14, 16, 16, 15, 16, 16, 15, 17, 17, 17, 15, 16, 14, 13, 15, 15, 16, 15, 18, 16, 17, 14, 14, 19, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 292
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 291 280 [15, 15, 17, 14, 16, 15, 18, 16, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 292
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 292 0 [17, 15, 17, 16, 15, 14, 16, 16, 15, 20, 16, 15, 19, 14, 17, 17, 16, 16, 16, 16, 16, 14, 16, 15, 17, 15, 15, 16, 14, 15, 16, 17, 17, 16, 18, 16, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 292 40 [15, 20, 16, 17, 15, 16, 15, 16, 15, 19, 16, 15, 16, 15, 19, 16, 15, 16, 15, 17, 15, 16, 17, 16, 15, 16, 15, 18, 16, 18, 18, 20, 15, 18, 15, 14, 15, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 292 80 [15, 15, 17, 15, 15, 15, 17, 15, 15, 15, 18, 15, 16, 16, 14, 18, 15, 16, 17, 15, 15, 16, 14, 16, 15, 17, 14, 15, 14, 14, 16, 17, 18, 16, 19, 15, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 292 120 [15, 15, 18, 15, 15, 16, 16, 21, 15, 16, 16, 18, 17, 18, 16, 16, 16, 15, 15, 16, 19, 16, 15, 15, 17, 14, 18, 15, 18, 17, 15, 14, 16, 17, 18, 14, 20, 14, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 292 160 [18, 16, 16, 17, 16, 15, 15, 17, 17, 15, 16, 15, 16, 16, 16, 15, 16, 16, 16, 15, 17, 16, 16, 17, 14, 16, 16, 16, 15, 15, 16, 16, 14, 17, 16, 17, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 292 200 [15, 16, 17, 16, 16, 15, 15, 15, 15, 15, 16, 15, 18, 16, 17, 16, 14, 16, 15, 17, 17, 14, 15, 14, 15, 17, 16, 15, 14, 15, 16, 15, 18, 16, 16, 15, 16, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 292 240 [15, 15, 14, 15, 17, 15, 17, 14, 15, 18, 14, 16, 16, 15, 17, 21, 19, 15, 15, 15, 16, 17, 17, 17, 16, 15, 17, 14, 16, 17, 19, 17, 19, 15, 16, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 293
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 292 280 [15, 14, 15, 16, 19, 15, 16, 16, 16, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 293
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 293 0 [15, 15, 15, 15, 16, 17, 17, 14, 17, 20, 16, 15, 16, 16, 16, 16, 14, 16, 18, 15, 16, 16, 16, 16, 16, 15, 15, 15, 16, 15, 14, 17, 14, 21, 15, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 293 40 [16, 16, 17, 18, 18, 15, 15, 16, 15, 16, 16, 16, 15, 18, 18, 15, 15, 17, 15, 14, 16, 15, 16, 17, 15, 14, 14, 18, 19, 15, 17, 15, 16, 15, 17, 14, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 293 80 [16, 16, 16, 17, 16, 18, 18, 16, 15, 19, 15, 16, 15, 16, 16, 17, 16, 16, 17, 17, 15, 15, 17, 17, 15, 16, 15, 16, 16, 17, 16, 16, 16, 16, 15, 15, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 293 120 [16, 16, 14, 16, 17, 16, 16, 14, 15, 15, 15, 15, 18, 18, 16, 15, 18, 16, 15, 14, 16, 17, 16, 15, 17, 17, 15, 16, 15, 15, 17, 15, 15, 17, 16, 17, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 293 160 [15, 17, 16, 17, 15, 15, 15, 17, 17, 16, 17, 18, 15, 16, 15, 16, 17, 16, 15, 15, 15, 16, 15, 15, 17, 16, 15, 16, 19, 14, 17, 17, 15, 15, 16, 17, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 293 200 [14, 14, 17, 15, 15, 16, 15, 15, 17, 15, 15, 18, 16, 15, 15, 15, 17, 16, 15, 17, 17, 17, 16, 17, 18, 16, 15, 15, 16, 15, 15, 15, 15, 15, 15, 16, 17, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 293 240 [16, 15, 16, 15, 15, 16, 15, 15, 16, 18, 16, 16, 16, 15, 16, 16, 20, 17, 14, 16, 14, 14, 13, 15, 16, 21, 16, 17, 16, 16, 16, 14, 16, 16, 15, 15, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 294
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 293 280 [15, 15, 16, 19, 14, 16, 15, 16, 15, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 294
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 294 0 [21, 16, 16, 16, 16, 17, 13, 18, 16, 15, 16, 15, 16, 15, 15, 15, 16, 16, 14, 15, 16, 17, 16, 14, 16, 16, 15, 17, 15, 17, 16, 17, 15, 15, 16, 17, 14, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 294 40 [17, 16, 15, 15, 16, 17, 14, 17, 16, 16, 16, 16, 15, 15, 15, 14, 16, 17, 17, 15, 15, 14, 16, 17, 16, 15, 16, 14, 15, 17, 16, 15, 17, 16, 16, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 294 80 [17, 16, 15, 19, 17, 17, 15, 18, 18, 15, 17, 17, 21, 17, 17, 15, 16, 16, 15, 15, 15, 15, 16, 17, 15, 14, 15, 14, 17, 16, 15, 14, 15, 15, 15, 15, 19, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 294 120 [15, 16, 15, 16, 18, 22, 14, 15, 15, 15, 17, 15, 16, 14, 15, 15, 17, 15, 15, 15, 16, 16, 18, 18, 18, 16, 16, 16, 16, 16, 15, 16, 16, 15, 18, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 294 160 [16, 16, 17, 16, 15, 15, 15, 16, 16, 16, 15, 17, 16, 19, 16, 16, 15, 13, 14, 14, 14, 17, 17, 17, 18, 15, 15, 15, 14, 17, 15, 17, 15, 15, 14, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 294 200 [15, 18, 17, 15, 16, 18, 15, 17, 15, 16, 15, 15, 15, 16, 18, 16, 16, 20, 16, 14, 16, 16, 16, 15, 15, 18, 15, 16, 15, 15, 15, 16, 15, 16, 17, 16, 14, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 294 240 [16, 14, 15, 15, 16, 15, 16, 19, 15, 14, 15, 16, 17, 17, 17, 15, 16, 14, 17, 14, 15, 14, 16, 18, 19, 15, 16, 15, 17, 16, 17, 15, 15, 17, 18, 17, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 295
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 294 280 [15, 15, 16, 18, 16, 16, 15, 17, 15, 16, 17, 17, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 295
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 295 0 [15, 18, 16, 16, 16, 19, 16, 17, 14, 16, 15, 15, 16, 17, 14, 15, 16, 15, 16, 18, 16, 18, 17, 15, 16, 16, 18, 16, 15, 16, 16, 15, 15, 16, 15, 16, 17, 19, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 295 40 [16, 21, 15, 16, 14, 17, 16, 15, 15, 16, 15, 14, 15, 16, 14, 14, 15, 16, 17, 14, 15, 17, 16, 16, 18, 16, 14, 20, 19, 15, 18, 17, 19, 16, 16, 15, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 295 80 [16, 15, 17, 16, 17, 16, 16, 16, 16, 17, 15, 18, 16, 14, 14, 15, 15, 15, 16, 15, 15, 18, 15, 15, 15, 16, 14, 15, 16, 16, 16, 16, 15, 17, 15, 14, 19, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 295 120 [14, 16, 15, 14, 16, 16, 14, 15, 17, 15, 16, 17, 16, 18, 19, 15, 17, 16, 16, 18, 18, 15, 17, 16, 14, 15, 16, 15, 16, 17, 16, 14, 15, 16, 16, 18, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 295 160 [15, 16, 16, 16, 15, 18, 16, 16, 16, 16, 15, 17, 15, 15, 16, 16, 16, 15, 15, 16, 17, 15, 19, 16, 15, 15, 16, 15, 15, 16, 14, 14, 18, 14, 15, 17, 15, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 295 200 [16, 14, 15, 16, 16, 15, 17, 17, 16, 16, 17, 15, 15, 21, 14, 16, 18, 15, 16, 16, 15, 16, 16, 16, 16, 15, 16, 18, 17, 16, 17, 16, 16, 17, 17, 16, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 295 240 [15, 17, 14, 16, 15, 16, 18, 21, 14, 15, 16, 14, 14, 15, 16, 15, 14, 17, 17, 20, 16, 17, 17, 15, 18, 15, 15, 15, 16, 14, 18, 17, 16, 15, 16, 17, 14, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 296
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 295 280 [16, 16, 15, 15, 15, 15, 15, 14, 16, 17, 15, 18, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 296
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 296 0 [17, 18, 18, 15, 14, 17, 15, 15, 16, 16, 17, 15, 15, 17, 16, 15, 15, 16, 15, 14, 15, 15, 15, 16, 16, 17, 17, 15, 15, 16, 13, 15, 15, 17, 15, 15, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 296 40 [15, 17, 14, 15, 15, 16, 17, 15, 18, 15, 15, 17, 19, 17, 19, 15, 16, 15, 15, 16, 15, 17, 15, 17, 14, 14, 18, 14, 17, 17, 15, 17, 14, 14, 18, 17, 16, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 296 80 [15, 16, 14, 15, 15, 15, 16, 15, 17, 15, 16, 15, 16, 17, 15, 15, 18, 15, 15, 18, 14, 15, 15, 15, 19, 16, 14, 15, 16, 16, 14, 17, 17, 17, 18, 17, 16, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 296 120 [16, 15, 15, 15, 16, 16, 16, 16, 15, 18, 17, 15, 16, 15, 14, 17, 16, 17, 14, 16, 15, 16, 15, 15, 14, 15, 19, 19, 17, 18, 15, 17, 15, 15, 17, 17, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 296 160 [16, 14, 15, 17, 16, 14, 19, 15, 17, 16, 16, 16, 15, 17, 17, 16, 16, 15, 18, 15, 16, 16, 15, 16, 17, 16, 15, 17, 16, 16, 14, 16, 16, 17, 16, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 296 200 [15, 17, 15, 19, 16, 16, 17, 17, 16, 15, 16, 16, 16, 14, 14, 17, 15, 16, 19, 17, 16, 16, 16, 16, 16, 15, 15, 16, 16, 16, 18, 15, 15, 16, 16, 14, 17, 15, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 296 240 [15, 14, 17, 15, 16, 15, 18, 14, 15, 16, 14, 15, 16, 17, 17, 14, 14, 15, 16, 17, 16, 18, 19, 14, 18, 17, 15, 16, 17, 15, 18, 15, 15, 17, 16, 15, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 297
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 296 280 [16, 17, 16, 15, 16, 15, 17, 13, 15, 16, 16, 17, 16, 14, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 297
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 297 0 [17, 15, 16, 18, 16, 16, 18, 17, 20, 17, 15, 15, 17, 15, 15, 15, 17, 15, 14, 15, 15, 16, 17, 15, 15, 16, 16, 17, 15, 15, 16, 18, 17, 17, 15, 17, 16, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 54
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 297 40 [15, 15, 18, 18, 15, 15, 16, 16, 15, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 55
    · obtain rfl : y = 54 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h55 : y < 95
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 297 55 [15, 17, 15, 22, 16, 16, 15, 15, 17, 16, 17, 15, 18, 15, 16, 16, 16, 14, 16, 17, 16, 16, 21, 14, 14, 15, 15, 15, 16, 15, 17, 15, 14, 15, 15, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 135
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 297 95 [17, 16, 16, 15, 16, 14, 17, 16, 16, 16, 16, 15, 17, 15, 16, 16, 16, 16, 16, 14, 16, 16, 16, 17, 15, 16, 17, 16, 15, 16, 17, 15, 15, 16, 16, 16, 16, 14, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 175
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 297 135 [17, 16, 15, 17, 18, 15, 15, 15, 17, 16, 15, 16, 16, 17, 16, 13, 15, 18, 18, 16, 14, 16, 15, 15, 15, 17, 14, 16, 15, 15, 18, 16, 17, 14, 15, 20, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 215
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 297 175 [16, 15, 15, 16, 16, 18, 18, 15, 15, 15, 17, 16, 18, 16, 18, 16, 15, 16, 15, 15, 19, 15, 15, 15, 17, 16, 16, 15, 19, 18, 15, 16, 16, 17, 14, 14, 16, 23, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 255
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 297 215 [14, 14, 18, 16, 16, 16, 15, 15, 16, 16, 17, 15, 16, 16, 16, 15, 16, 18, 16, 15, 16, 15, 15, 16, 19, 16, 15, 18, 17, 16, 15, 17, 17, 18, 15, 15, 15, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h255 : y < 295
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 297 255 [16, 16, 16, 16, 16, 16, 19, 19, 16, 15, 15, 14, 15, 16, 15, 15, 14, 16, 15, 16, 15, 15, 15, 15, 15, 17, 16, 15, 14, 15, 15, 16, 15, 14, 18, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 298
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 297 295 [17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
