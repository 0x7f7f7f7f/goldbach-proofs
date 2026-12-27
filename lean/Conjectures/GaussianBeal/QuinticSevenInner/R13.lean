import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL13 : List Nat := [325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337]

set_option maxHeartbeats 0 in
theorem rowsOK13 : ∀ t ∈ rowsL13, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 325
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 0 [15, 17, 16, 16, 17, 15, 15, 16, 14, 16, 16, 16, 16, 15, 17, 16, 16, 14, 14, 15, 15, 18, 20, 15, 16, 15, 15, 15, 16, 15, 14, 15, 14, 18, 15, 15, 17, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 40 [15, 16, 15, 15, 15, 15, 16, 17, 14, 17, 14, 16, 16, 15, 14, 15, 18, 15, 14, 15, 16, 15, 17, 15, 15, 16, 17, 16, 16, 14, 18, 15, 16, 19, 15, 18, 20, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 80 [16, 16, 14, 16, 15, 17, 14, 14, 15, 17, 15, 16, 15, 17, 17, 17, 19, 15, 17, 15, 16, 17, 15, 16, 16, 14, 15, 16, 15, 23, 15, 14, 18, 16, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 120 [16, 17, 15, 16, 15, 15, 15, 17, 16, 17, 15, 17, 16, 16, 19, 17, 15, 17, 16, 14, 15, 16, 14, 14, 16, 15, 16, 14, 17, 17, 20, 16, 14, 14, 17, 17, 14, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 160 [17, 15, 15, 15, 15, 14, 15, 16, 14, 15, 15, 15, 15, 16, 17, 16, 19, 15, 15, 16, 17, 18, 18, 16, 17, 15, 16, 17, 17, 16, 15, 16, 15, 16, 15, 16, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 200 [16, 15, 15, 15, 16, 15, 17, 16, 17, 16, 15, 15, 14, 14, 14, 15, 16, 16, 15, 15, 18, 17, 16, 15, 15, 15, 15, 15, 15, 16, 19, 14, 16, 18, 15, 17, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 240 [16, 16, 15, 16, 15, 17, 15, 16, 15, 14, 16, 17, 15, 19, 15, 15, 16, 15, 17, 15, 15, 15, 17, 16, 14, 15, 15, 16, 18, 15, 16, 16, 18, 15, 14, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 325 280 [15, 17, 15, 15, 16, 20, 15, 16, 13, 18, 20, 15, 13, 16, 14, 16, 17, 14, 15, 15, 18, 16, 16, 15, 16, 14, 18, 15, 17, 16, 16, 16, 15, 14, 18, 15, 15, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 326
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 325 320 [17, 16, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 326
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 0 [17, 14, 15, 15, 16, 16, 15, 17, 17, 15, 17, 16, 17, 16, 20, 17, 16, 17, 15, 15, 15, 15, 15, 15, 17, 16, 17, 16, 16, 17, 16, 15, 15, 17, 15, 17, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 40 [16, 16, 16, 15, 15, 15, 15, 16, 15, 17, 14, 15, 16, 18, 15, 14, 15, 15, 15, 16, 15, 15, 15, 17, 15, 15, 15, 15, 16, 16, 17, 16, 19, 18, 15, 17, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 80 [17, 17, 14, 17, 15, 15, 16, 19, 16, 16, 15, 17, 16, 14, 15, 17, 16, 15, 18, 16, 16, 16, 15, 15, 16, 15, 16, 16, 17, 15, 16, 18, 15, 14, 15, 15, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 120 [16, 18, 15, 15, 16, 15, 15, 17, 14, 16, 16, 15, 17, 16, 18, 15, 15, 15, 16, 16, 16, 16, 14, 14, 15, 18, 18, 14, 17, 16, 15, 18, 18, 16, 15, 17, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 160 [17, 14, 14, 15, 15, 15, 15, 17, 15, 15, 17, 16, 15, 16, 14, 15, 14, 17, 16, 15, 14, 17, 16, 16, 15, 16, 14, 15, 17, 15, 16, 15, 15, 17, 15, 17, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 200 [15, 17, 14, 15, 20, 15, 18, 14, 18, 16, 16, 18, 14, 16, 15, 15, 18, 17, 17, 15, 15, 15, 15, 16, 15, 18, 18, 15, 18, 15, 15, 17, 15, 16, 17, 15, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 240 [16, 15, 15, 16, 16, 15, 17, 15, 16, 14, 14, 15, 15, 14, 16, 15, 16, 15, 15, 15, 19, 19, 16, 17, 18, 16, 15, 14, 15, 14, 16, 16, 16, 16, 19, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 326 280 [16, 15, 17, 16, 14, 14, 16, 16, 16, 17, 20, 15, 14, 16, 17, 16, 17, 16, 18, 15, 16, 15, 16, 16, 15, 15, 16, 21, 15, 15, 15, 15, 15, 16, 16, 17, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 327
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 326 320 [17, 15, 16, 16, 20, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 327
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 0 [15, 15, 15, 15, 14, 17, 15, 17, 16, 16, 16, 19, 16, 16, 14, 18, 18, 18, 16, 16, 16, 16, 15, 15, 16, 15, 17, 17, 16, 15, 18, 16, 15, 16, 16, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 40 [18, 16, 19, 15, 15, 16, 17, 14, 17, 16, 16, 16, 14, 14, 17, 16, 15, 14, 16, 16, 16, 15, 17, 15, 17, 16, 15, 14, 16, 19, 13, 15, 17, 17, 19, 13, 17, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 80 [15, 15, 16, 15, 15, 16, 15, 16, 16, 15, 15, 17, 15, 16, 15, 15, 15, 17, 14, 19, 15, 15, 14, 15, 14, 16, 17, 17, 19, 15, 16, 15, 14, 15, 15, 16, 15, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 120 [18, 15, 15, 19, 18, 17, 17, 18, 15, 15, 17, 16, 16, 15, 15, 18, 16, 16, 18, 16, 15, 16, 15, 16, 16, 18, 15, 15, 17, 16, 18, 16, 17, 15, 18, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 160 [16, 15, 16, 18, 16, 16, 16, 16, 16, 14, 16, 16, 16, 15, 16, 15, 16, 15, 15, 14, 15, 17, 15, 17, 15, 16, 17, 15, 17, 14, 16, 15, 15, 16, 17, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 200 [16, 16, 16, 16, 16, 16, 16, 18, 19, 15, 19, 16, 17, 17, 16, 16, 15, 17, 17, 18, 14, 17, 17, 16, 16, 17, 15, 17, 15, 14, 16, 17, 17, 17, 16, 17, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 240 [14, 15, 14, 15, 17, 15, 16, 14, 15, 16, 17, 18, 18, 15, 15, 18, 17, 15, 15, 16, 18, 15, 15, 15, 15, 15, 14, 16, 17, 15, 15, 17, 17, 18, 16, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 327 280 [17, 16, 16, 17, 17, 18, 16, 17, 16, 17, 15, 15, 16, 15, 16, 16, 15, 15, 17, 16, 14, 14, 19, 15, 18, 15, 16, 15, 15, 20, 14, 14, 16, 15, 13, 15, 18, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 328
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 327 320 [18, 17, 16, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 328
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 0 [18, 15, 14, 15, 14, 15, 16, 14, 15, 15, 16, 17, 17, 14, 16, 15, 16, 15, 18, 16, 15, 16, 15, 16, 17, 15, 16, 17, 14, 15, 16, 16, 16, 15, 17, 14, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 40 [14, 15, 15, 15, 17, 16, 16, 15, 14, 18, 16, 15, 17, 15, 14, 17, 17, 15, 14, 14, 14, 15, 16, 14, 17, 17, 16, 16, 15, 14, 17, 14, 15, 16, 17, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 80 [18, 16, 17, 18, 19, 22, 14, 15, 17, 16, 16, 15, 16, 15, 16, 18, 17, 14, 23, 15, 16, 15, 15, 16, 14, 15, 15, 14, 16, 19, 15, 15, 15, 17, 16, 14, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 120 [16, 16, 15, 14, 17, 15, 15, 15, 16, 15, 15, 17, 15, 15, 17, 14, 16, 15, 16, 15, 15, 15, 16, 15, 17, 17, 16, 15, 14, 18, 16, 16, 15, 19, 19, 16, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 160 [15, 19, 18, 15, 15, 17, 14, 15, 16, 16, 16, 16, 16, 17, 16, 16, 14, 16, 16, 15, 15, 15, 14, 16, 16, 14, 17, 18, 16, 18, 15, 15, 15, 16, 17, 16, 16, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 200 [14, 17, 16, 16, 16, 16, 17, 17, 19, 16, 15, 19, 16, 15, 15, 14, 17, 17, 15, 14, 17, 17, 17, 17, 15, 15, 15, 16, 15, 17, 15, 15, 16, 15, 14, 16, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 240 [16, 16, 13, 14, 16, 14, 18, 14, 16, 14, 16, 15, 15, 18, 16, 15, 18, 15, 15, 16, 15, 15, 15, 17, 17, 17, 18, 17, 17, 14, 14, 17, 14, 16, 17, 16, 15, 17, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 328 280 [15, 16, 15, 17, 15, 15, 16, 15, 17, 16, 15, 16, 16, 16, 14, 15, 16, 14, 18, 18, 16, 16, 13, 16, 15, 17, 17, 14, 15, 15, 18, 16, 15, 15, 16, 16, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 329
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 328 320 [14, 15, 16, 19, 15, 15, 17, 17, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 329
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 0 [17, 17, 18, 17, 16, 16, 16, 17, 15, 15, 16, 16, 15, 15, 15, 14, 16, 15, 15, 18, 15, 15, 16, 18, 14, 16, 16, 15, 17, 15, 14, 19, 18, 16, 16, 17, 17, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 40 [15, 15, 14, 17, 18, 15, 15, 15, 16, 16, 19, 15, 17, 15, 18, 15, 17, 15, 16, 17, 15, 17, 17, 16, 15, 14, 16, 15, 15, 19, 15, 16, 16, 15, 15, 14, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 80 [15, 15, 18, 15, 16, 15, 16, 16, 15, 22, 16, 15, 16, 17, 15, 17, 17, 15, 16, 16, 15, 15, 17, 14, 16, 15, 16, 16, 16, 16, 15, 16, 17, 16, 16, 17, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 120 [15, 16, 15, 16, 19, 17, 14, 15, 18, 15, 15, 15, 16, 16, 15, 16, 14, 15, 15, 16, 14, 16, 20, 14, 16, 17, 15, 16, 17, 16, 16, 17, 17, 14, 15, 17, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 160 [17, 14, 16, 17, 15, 18, 15, 16, 13, 15, 15, 17, 17, 15, 17, 16, 15, 17, 15, 13, 17, 16, 16, 16, 16, 16, 16, 16, 18, 16, 18, 16, 17, 15, 16, 17, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 200 [15, 17, 15, 16, 15, 17, 16, 13, 15, 20, 14, 16, 16, 15, 14, 15, 17, 15, 15, 17, 16, 15, 15, 15, 16, 15, 16, 17, 16, 16, 14, 16, 14, 16, 18, 14, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 240 [15, 16, 17, 16, 16, 27, 17, 16, 16, 18, 14, 16, 14, 17, 15, 16, 16, 17, 17, 14, 18, 17, 15, 16, 15, 18, 17, 16, 16, 17, 15, 14, 14, 18, 16, 15, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 329 280 [15, 15, 18, 16, 15, 16, 15, 17, 15, 16, 14, 14, 16, 15, 16, 16, 16, 15, 16, 16, 19, 16, 16, 15, 16, 16, 17, 16, 19, 13, 17, 16, 15, 16, 16, 15, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 330
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 329 320 [15, 16, 15, 17, 17, 17, 15, 15, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 330
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 0 [23, 18, 15, 16, 15, 16, 15, 15, 16, 15, 16, 14, 15, 15, 14, 15, 18, 16, 16, 17, 15, 17, 16, 15, 14, 15, 15, 16, 16, 15, 16, 15, 15, 16, 15, 14, 16, 15, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 40 [16, 16, 16, 16, 17, 18, 15, 14, 16, 16, 15, 16, 18, 17, 17, 16, 17, 15, 15, 18, 17, 17, 17, 16, 16, 14, 16, 15, 16, 17, 17, 16, 15, 14, 15, 14, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 80 [15, 15, 16, 17, 15, 14, 15, 14, 19, 16, 14, 15, 16, 18, 15, 14, 16, 16, 16, 13, 16, 14, 17, 15, 17, 17, 16, 15, 14, 15, 16, 14, 18, 15, 18, 20, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 120 [16, 23, 18, 15, 17, 16, 14, 14, 17, 17, 19, 17, 17, 15, 16, 16, 15, 15, 20, 19, 15, 17, 16, 15, 16, 15, 15, 15, 16, 15, 15, 16, 16, 14, 15, 18, 17, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 160 [15, 17, 17, 14, 14, 17, 17, 15, 14, 18, 16, 17, 14, 16, 15, 20, 16, 16, 16, 15, 15, 17, 15, 17, 17, 17, 17, 15, 15, 23, 16, 16, 17, 18, 15, 16, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 200 [16, 16, 15, 14, 15, 17, 14, 14, 16, 14, 16, 15, 15, 16, 15, 16, 15, 17, 16, 18, 19, 16, 15, 15, 14, 16, 15, 17, 18, 17, 14, 18, 15, 14, 15, 15, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 240 [15, 16, 17, 16, 16, 18, 17, 16, 15, 16, 18, 18, 17, 16, 15, 15, 16, 20, 14, 17, 18, 15, 15, 15, 14, 16, 16, 15, 14, 16, 14, 22, 15, 15, 16, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 330 280 [15, 16, 14, 15, 17, 15, 15, 15, 17, 19, 16, 17, 14, 15, 14, 18, 15, 18, 15, 16, 15, 14, 18, 16, 16, 15, 16, 15, 16, 17, 18, 15, 16, 18, 16, 16, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 331
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 330 320 [16, 20, 17, 18, 16, 16, 17, 17, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 331
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 0 [15, 19, 15, 15, 19, 15, 16, 16, 17, 15, 16, 16, 15, 14, 16, 15, 17, 16, 15, 16, 15, 15, 14, 14, 15, 15, 14, 17, 16, 16, 16, 18, 17, 17, 19, 14, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 40 [17, 15, 15, 14, 18, 16, 15, 17, 15, 16, 15, 15, 16, 14, 14, 16, 14, 17, 17, 18, 17, 15, 17, 17, 15, 16, 15, 15, 16, 17, 15, 17, 17, 15, 16, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 80 [16, 15, 16, 15, 15, 16, 14, 14, 16, 17, 16, 15, 14, 16, 15, 15, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 17, 14, 15, 15, 16, 16, 17, 16, 15, 14, 17, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 120 [16, 15, 14, 16, 16, 16, 15, 15, 16, 15, 15, 15, 18, 18, 16, 15, 15, 16, 17, 16, 14, 17, 15, 15, 15, 14, 17, 17, 15, 16, 16, 17, 15, 17, 16, 19, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 160 [16, 16, 15, 14, 15, 14, 17, 16, 14, 15, 14, 17, 17, 15, 16, 14, 17, 16, 16, 16, 18, 15, 16, 16, 15, 16, 15, 16, 15, 17, 14, 15, 15, 17, 16, 15, 18, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 200 [17, 16, 15, 15, 15, 16, 17, 15, 15, 15, 16, 17, 15, 15, 15, 18, 16, 15, 16, 15, 16, 17, 16, 16, 16, 16, 15, 16, 17, 16, 15, 14, 17, 15, 16, 15, 18, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 240 [16, 15, 17, 16, 15, 16, 14, 17, 15, 16, 18, 15, 17, 16, 16, 16, 17, 17, 17, 14, 14, 15, 17, 17, 16, 16, 19, 16, 16, 16, 13, 16, 20, 15, 16, 16, 16, 15, 17, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 331 280 [16, 15, 14, 17, 15, 16, 16, 15, 17, 15, 15, 15, 16, 16, 16, 16, 19, 14, 16, 16, 17, 16, 16, 16, 15, 15, 15, 15, 14, 16, 14, 17, 15, 15, 17, 17, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 332
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 331 320 [14, 15, 15, 16, 15, 16, 16, 16, 16, 17, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 332
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 0 [16, 17, 17, 15, 13, 16, 16, 15, 17, 15, 16, 15, 17, 16, 15, 15, 14, 16, 14, 16, 15, 15, 18, 17, 15, 14, 16, 15, 17, 16, 16, 17, 18, 15, 16, 17, 17, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 40 [18, 16, 15, 17, 17, 16, 15, 15, 16, 15, 18, 16, 14, 14, 15, 17, 16, 16, 15, 15, 16, 16, 15, 14, 15, 14, 16, 17, 15, 15, 14, 17, 16, 15, 15, 16, 14, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 80 [15, 15, 21, 16, 16, 16, 15, 15, 16, 18, 15, 16, 19, 15, 17, 16, 17, 16, 15, 16, 17, 16, 15, 16, 17, 17, 15, 14, 15, 19, 16, 15, 17, 15, 14, 17, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 120 [15, 15, 17, 15, 15, 16, 15, 17, 15, 15, 15, 15, 18, 19, 17, 16, 15, 14, 17, 15, 15, 15, 16, 16, 19, 16, 15, 15, 14, 14, 15, 16, 16, 16, 15, 16, 14, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 160 [17, 16, 15, 14, 16, 16, 17, 15, 14, 18, 14, 16, 15, 17, 16, 15, 16, 15, 18, 16, 15, 14, 17, 15, 16, 14, 15, 14, 15, 16, 17, 17, 18, 15, 18, 14, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 200 [18, 15, 14, 16, 16, 17, 15, 16, 16, 15, 15, 16, 17, 16, 16, 16, 16, 15, 16, 17, 14, 15, 17, 15, 15, 15, 16, 15, 17, 14, 16, 16, 15, 18, 17, 17, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 240 [16, 17, 15, 14, 15, 15, 14, 14, 16, 16, 18, 15, 15, 15, 15, 17, 15, 15, 16, 14, 15, 15, 16, 15, 16, 17, 16, 15, 15, 15, 16, 15, 15, 20, 17, 17, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 332 280 [14, 15, 16, 18, 17, 17, 15, 15, 16, 16, 14, 15, 17, 15, 16, 17, 15, 14, 15, 15, 17, 15, 16, 18, 15, 16, 16, 17, 17, 16, 16, 16, 16, 15, 15, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 333
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 332 320 [15, 15, 18, 15, 14, 15, 17, 17, 17, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 333
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 0 [17, 14, 14, 16, 15, 16, 17, 16, 15, 14, 15, 16, 16, 14, 14, 16, 16, 21, 16, 13, 16, 16, 15, 15, 17, 16, 16, 17, 18, 15, 16, 15, 15, 17, 17, 18, 17, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 40 [17, 16, 16, 18, 16, 15, 16, 15, 14, 16, 14, 16, 14, 16, 20, 16, 16, 14, 15, 15, 16, 15, 17, 16, 15, 14, 15, 16, 14, 16, 16, 15, 17, 15, 17, 15, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 80 [14, 14, 16, 17, 14, 17, 16, 16, 15, 19, 17, 15, 16, 16, 15, 15, 20, 15, 16, 15, 18, 16, 16, 15, 17, 15, 17, 17, 17, 14, 16, 17, 15, 14, 15, 14, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 120 [17, 15, 17, 15, 15, 15, 14, 15, 17, 14, 16, 15, 15, 15, 15, 15, 14, 14, 18, 15, 18, 16, 15, 17, 16, 14, 15, 15, 17, 17, 18, 15, 15, 17, 15, 16, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 160 [16, 16, 16, 18, 16, 17, 15, 16, 18, 16, 15, 18, 17, 15, 15, 19, 15, 16, 15, 13, 16, 16, 16, 16, 16, 15, 14, 16, 14, 16, 15, 19, 16, 17, 17, 17, 13, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 200 [15, 20, 15, 15, 15, 17, 16, 16, 19, 15, 15, 16, 15, 15, 15, 17, 16, 19, 17, 15, 15, 15, 17, 15, 14, 15, 16, 17, 15, 16, 14, 15, 18, 15, 15, 14, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 240 [14, 15, 15, 15, 15, 15, 16, 15, 15, 16, 19, 16, 17, 15, 18, 16, 18, 14, 14, 16, 16, 16, 17, 15, 15, 15, 14, 15, 15, 16, 15, 16, 16, 15, 15, 14, 15, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 333 280 [16, 14, 19, 16, 16, 16, 15, 17, 15, 17, 16, 15, 14, 18, 16, 14, 18, 14, 16, 17, 16, 15, 14, 15, 15, 16, 14, 16, 14, 14, 15, 16, 16, 15, 15, 15, 18, 15, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 334
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 333 320 [15, 16, 16, 17, 16, 16, 15, 15, 18, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 334
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 0 [15, 16, 14, 14, 16, 16, 14, 14, 15, 15, 16, 15, 15, 14, 17, 14, 18, 17, 17, 16, 14, 14, 15, 18, 15, 17, 14, 15, 15, 16, 15, 14, 18, 16, 16, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 40 [14, 17, 19, 16, 16, 20, 16, 14, 15, 14, 16, 18, 15, 15, 17, 15, 15, 15, 14, 15, 16, 18, 16, 14, 14, 20, 18, 16, 15, 16, 14, 14, 17, 14, 16, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 80 [17, 13, 15, 18, 15, 16, 15, 17, 18, 16, 18, 14, 15, 17, 15, 16, 16, 17, 15, 16, 17, 15, 15, 15, 15, 18, 17, 16, 15, 16, 16, 19, 15, 16, 16, 17, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 120 [14, 17, 17, 16, 16, 15, 16, 18, 14, 15, 15, 15, 16, 16, 14, 14, 16, 16, 18, 16, 15, 17, 15, 15, 16, 19, 16, 16, 15, 15, 15, 17, 14, 15, 17, 16, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 160 [16, 17, 15, 13, 15, 16, 16, 15, 22, 16, 18, 15, 16, 16, 17, 15, 17, 14, 15, 14, 13, 15, 16, 15, 17, 14, 14, 19, 15, 15, 14, 15, 18, 16, 18, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 200 [16, 15, 15, 15, 14, 16, 16, 15, 16, 17, 18, 17, 18, 15, 15, 16, 15, 15, 15, 15, 15, 17, 17, 16, 15, 18, 16, 16, 19, 15, 16, 15, 15, 17, 15, 17, 18, 14, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 240 [16, 14, 14, 18, 17, 17, 17, 17, 15, 16, 16, 14, 15, 16, 18, 18, 17, 16, 18, 15, 16, 19, 15, 16, 15, 15, 17, 16, 17, 18, 16, 15, 15, 17, 16, 17, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 334 280 [17, 18, 16, 17, 15, 15, 16, 15, 17, 17, 16, 14, 16, 16, 16, 15, 18, 15, 15, 14, 17, 18, 16, 13, 15, 18, 19, 15, 15, 16, 15, 15, 16, 14, 16, 16, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 335
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 334 320 [18, 16, 16, 15, 17, 16, 16, 15, 17, 17, 15, 14, 17, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 335
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 0 [17, 15, 16, 15, 17, 17, 16, 16, 16, 13, 15, 17, 18, 16, 16, 17, 17, 14, 16, 15, 14, 16, 18, 15, 17, 19, 16, 15, 15, 16, 15, 15, 14, 15, 17, 18, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 40 [14, 14, 14, 16, 14, 19, 17, 16, 15, 15, 17, 14, 16, 14, 16, 15, 20, 19, 17, 16, 16, 16, 16, 17, 16, 18, 17, 15, 18, 16, 13, 15, 18, 15, 14, 14, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 80 [15, 14, 19, 16, 15, 15, 14, 15, 15, 14, 17, 16, 16, 15, 17, 16, 14, 15, 16, 16, 16, 16, 14, 15, 16, 14, 15, 16, 15, 17, 17, 16, 15, 15, 16, 17, 19, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 120 [19, 16, 16, 17, 15, 17, 16, 17, 15, 16, 15, 14, 17, 15, 18, 17, 15, 16, 16, 16, 16, 16, 14, 17, 16, 17, 16, 16, 16, 16, 17, 15, 18, 15, 14, 16, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 160 [15, 17, 16, 15, 14, 15, 16, 16, 14, 14, 15, 17, 16, 15, 14, 16, 16, 20, 16, 16, 16, 23, 15, 18, 14, 15, 17, 16, 16, 17, 16, 15, 14, 16, 15, 17, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 200 [13, 16, 15, 15, 16, 18, 17, 14, 15, 15, 17, 15, 15, 14, 15, 14, 16, 15, 14, 14, 15, 15, 16, 17, 15, 15, 17, 17, 17, 16, 15, 15, 16, 15, 15, 15, 16, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 240 [18, 16, 15, 14, 17, 15, 18, 16, 15, 16, 16, 15, 16, 15, 16, 17, 16, 17, 15, 16, 16, 14, 17, 17, 16, 15, 16, 16, 14, 17, 16, 19, 16, 15, 15, 15, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 335 280 [14, 16, 15, 16, 16, 14, 16, 16, 15, 15, 16, 15, 15, 15, 18, 15, 17, 15, 17, 14, 15, 16, 16, 15, 17, 17, 15, 15, 15, 14, 15, 15, 16, 15, 14, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 336
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 335 320 [16, 14, 16, 14, 17, 15, 15, 18, 18, 16, 14, 15, 16, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 336
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 0 [17, 14, 16, 16, 15, 17, 15, 16, 16, 15, 15, 17, 15, 16, 15, 15, 15, 14, 16, 16, 16, 16, 15, 18, 15, 15, 14, 15, 14, 16, 16, 15, 15, 15, 16, 17, 17, 21, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 40 [17, 15, 15, 16, 17, 16, 16, 15, 17, 21, 15, 16, 15, 17, 16, 16, 16, 15, 16, 16, 15, 17, 15, 17, 15, 16, 17, 16, 17, 15, 14, 16, 16, 14, 14, 16, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 80 [16, 16, 14, 16, 17, 16, 14, 15, 16, 15, 16, 14, 16, 15, 17, 16, 14, 15, 16, 17, 16, 15, 19, 16, 15, 14, 17, 15, 16, 15, 17, 16, 19, 14, 20, 18, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 120 [17, 15, 16, 17, 15, 16, 16, 15, 16, 16, 15, 15, 15, 17, 15, 16, 17, 15, 15, 14, 15, 15, 15, 16, 16, 17, 15, 18, 15, 15, 15, 14, 14, 16, 16, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 160 [15, 18, 15, 14, 17, 15, 15, 17, 15, 16, 15, 16, 15, 15, 15, 16, 16, 19, 16, 16, 17, 14, 17, 18, 15, 15, 16, 17, 16, 16, 18, 15, 15, 15, 16, 17, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 200 [16, 16, 14, 14, 15, 16, 17, 18, 15, 15, 16, 16, 15, 14, 16, 16, 15, 15, 15, 14, 17, 17, 15, 17, 15, 17, 17, 15, 15, 15, 16, 16, 16, 15, 15, 16, 14, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 240 [18, 17, 15, 17, 16, 16, 15, 18, 16, 18, 16, 24, 15, 14, 16, 18, 15, 19, 17, 15, 17, 17, 14, 14, 15, 18, 18, 15, 17, 18, 16, 16, 17, 13, 14, 15, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 336 280 [16, 19, 17, 17, 17, 14, 15, 16, 17, 16, 17, 15, 16, 15, 17, 19, 16, 18, 17, 17, 16, 16, 17, 17, 15, 17, 14, 16, 15, 18, 16, 16, 18, 18, 16, 17, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 337
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 336 320 [16, 19, 15, 16, 15, 17, 16, 19, 16, 14, 16, 15, 18, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 337
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 0 [16, 15, 14, 14, 16, 16, 14, 21, 15, 15, 15, 15, 18, 15, 17, 15, 16, 17, 15, 15, 19, 14, 17, 15, 18, 17, 15, 15, 15, 16, 14, 17, 16, 15, 16, 16, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 40 [18, 15, 15, 16, 17, 17, 18, 17, 14, 20, 21, 15, 17, 16, 15, 15, 15, 19, 15, 14, 15, 17, 18, 14, 16, 16, 15, 16, 15, 15, 17, 15, 17, 14, 17, 16, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 80 [15, 15, 17, 16, 15, 16, 18, 16, 16, 15, 17, 14, 14, 18, 16, 17, 14, 15, 15, 18, 16, 15, 14, 16, 15, 16, 16, 15, 15, 15, 16, 16, 15, 16, 18, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 120 [16, 15, 16, 17, 15, 14, 16, 16, 16, 18, 15, 16, 14, 17, 14, 14, 20, 15, 16, 15, 16, 15, 16, 16, 16, 15, 14, 14, 18, 16, 17, 16, 14, 17, 18, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 160 [16, 15, 13, 17, 18, 15, 18, 17, 15, 15, 16, 17, 17, 16, 15, 15, 15, 15, 15, 15, 16, 15, 16, 14, 16, 14, 16, 16, 19, 17, 16, 14, 15, 14, 17, 17, 15, 16, 14, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 200 [15, 16, 15, 15, 16, 18, 15, 17, 18, 16, 15, 16, 15, 14, 15, 16, 15, 17, 14, 16, 15, 14, 15, 17, 17, 17, 17, 19, 15, 16, 16, 15, 15, 21, 16, 14, 14, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 240 [15, 15, 14, 15, 16, 19, 14, 17, 15, 15, 17, 15, 17, 16, 15, 16, 15, 15, 16, 15, 18, 17, 15, 17, 16, 14, 17, 16, 15, 17, 15, 16, 17, 16, 15, 14, 17, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 337 280 [14, 17, 15, 16, 14, 15, 14, 16, 16, 17, 17, 16, 15, 16, 16, 17, 19, 15, 15, 14, 14, 17, 14, 15, 15, 16, 15, 19, 14, 15, 16, 16, 15, 17, 14, 16, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 338
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 337 320 [16, 16, 16, 15, 16, 15, 14, 14, 17, 18, 16, 16, 15, 14, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
