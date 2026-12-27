import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL12 : List Nat := [312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324]

set_option maxHeartbeats 0 in
theorem rowsOK12 : ∀ t ∈ rowsL12, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 312
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 312 0 [17, 15, 16, 16, 15, 19, 15, 17, 15, 16, 14, 16, 16, 17, 17, 16, 16, 15, 16, 16, 20, 16, 16, 14, 16, 15, 16, 18, 15, 15, 18, 16, 16, 15, 19, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 312 40 [14, 16, 15, 16, 16, 15, 14, 17, 19, 17, 15, 14, 17, 18, 16, 17, 15, 16, 16, 18, 17, 16, 15, 17, 16, 14, 17, 17, 21, 15, 16, 15, 14, 15, 16, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 312 80 [15, 17, 15, 16, 14, 17, 17, 15, 15, 15, 15, 19, 17, 16, 14, 17, 17, 17, 16, 15, 14, 16, 16, 15, 16, 15, 17, 16, 18, 17, 16, 14, 16, 15, 15, 16, 16, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 312 120 [16, 16, 16, 16, 17, 19, 15, 19, 15, 17, 15, 16, 14, 13, 16, 16, 15, 16, 17, 15, 14, 16, 15, 14, 15, 18, 16, 16, 15, 17, 15, 15, 15, 16, 18, 15, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 312 160 [15, 18, 15, 16, 15, 16, 15, 16, 18, 16, 15, 16, 19, 15, 16, 16, 17, 16, 16, 16, 15, 17, 15, 13, 17, 16, 15, 15, 16, 15, 17, 15, 16, 15, 15, 17, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 312 200 [16, 16, 17, 15, 16, 15, 14, 15, 16, 14, 16, 16, 14, 16, 16, 16, 15, 17, 14, 16, 17, 17, 17, 15, 16, 15, 15, 17, 16, 17, 17, 19, 15, 14, 16, 16, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 312 240 [15, 15, 20, 15, 15, 16, 16, 15, 17, 16, 15, 15, 15, 16, 16, 15, 16, 14, 17, 15, 15, 15, 14, 16, 16, 14, 16, 13, 14, 18, 15, 18, 13, 17, 16, 15, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 313
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 312 280 [15, 16, 15, 15, 17, 17, 15, 16, 17, 16, 18, 17, 17, 17, 18, 15, 15, 14, 16, 15, 15, 16, 18, 17, 16, 14, 16, 15, 19, 15, 18, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 313
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 313 0 [15, 15, 15, 18, 16, 15, 15, 15, 17, 18, 16, 14, 15, 16, 16, 17, 15, 16, 16, 17, 15, 18, 17, 15, 16, 17, 15, 15, 15, 15, 17, 17, 15, 17, 16, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 313 40 [18, 17, 15, 15, 15, 15, 15, 16, 17, 15, 15, 17, 16, 14, 16, 15, 14, 16, 16, 15, 15, 14, 17, 15, 16, 18, 15, 18, 19, 15, 18, 16, 15, 15, 15, 18, 14, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 313 80 [15, 16, 14, 15, 14, 15, 15, 15, 14, 15, 17, 17, 16, 14, 16, 16, 16, 15, 15, 22, 15, 15, 15, 16, 16, 14, 17, 14, 15, 16, 16, 18, 17, 18, 17, 16, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 313 120 [17, 15, 16, 17, 16, 15, 15, 16, 18, 16, 14, 18, 16, 15, 15, 17, 16, 18, 16, 16, 15, 14, 16, 16, 15, 15, 15, 20, 14, 16, 16, 16, 14, 16, 16, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 313 160 [14, 15, 17, 15, 16, 15, 15, 17, 16, 15, 16, 15, 14, 14, 19, 14, 15, 16, 18, 15, 17, 16, 16, 16, 16, 15, 16, 16, 15, 19, 14, 14, 15, 21, 14, 16, 17, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 313 200 [14, 14, 17, 14, 14, 15, 14, 17, 15, 17, 16, 14, 15, 16, 15, 18, 14, 16, 16, 17, 15, 17, 15, 18, 16, 16, 15, 16, 15, 16, 16, 16, 16, 15, 14, 16, 16, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 313 240 [18, 16, 15, 15, 16, 16, 16, 15, 17, 16, 19, 14, 14, 19, 15, 18, 16, 17, 15, 16, 15, 16, 15, 16, 15, 15, 14, 14, 15, 16, 15, 18, 14, 16, 16, 15, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 314
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 313 280 [16, 17, 15, 14, 18, 16, 15, 17, 15, 16, 14, 15, 17, 17, 14, 15, 18, 16, 16, 16, 15, 17, 15, 17, 15, 15, 16, 15, 17, 18, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 314
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 314 0 [21, 14, 17, 16, 14, 17, 17, 15, 15, 15, 17, 16, 15, 16, 14, 15, 18, 15, 14, 17, 16, 15, 14, 17, 16, 15, 16, 14, 16, 15, 15, 15, 16, 15, 16, 15, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 314 40 [16, 15, 14, 16, 19, 16, 15, 17, 15, 16, 15, 18, 18, 17, 16, 15, 18, 15, 17, 19, 15, 15, 16, 16, 16, 14, 15, 16, 17, 17, 15, 16, 15, 15, 16, 15, 18, 14, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 314 80 [15, 16, 17, 17, 17, 17, 15, 16, 14, 14, 15, 17, 15, 17, 15, 14, 15, 16, 18, 15, 18, 15, 15, 15, 15, 16, 14, 15, 15, 18, 16, 18, 17, 16, 18, 18, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 314 120 [15, 15, 17, 15, 17, 16, 16, 17, 16, 16, 17, 16, 18, 14, 16, 15, 15, 15, 14, 16, 14, 15, 16, 18, 15, 15, 17, 16, 15, 15, 15, 15, 14, 16, 16, 16, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 314 160 [14, 15, 15, 17, 15, 14, 14, 16, 15, 16, 16, 15, 14, 16, 16, 16, 19, 15, 16, 17, 16, 17, 15, 17, 15, 15, 14, 16, 16, 16, 17, 16, 17, 19, 14, 14, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 314 200 [16, 15, 15, 18, 17, 14, 19, 15, 16, 17, 16, 15, 14, 15, 15, 15, 16, 14, 16, 15, 15, 14, 15, 15, 15, 16, 15, 15, 15, 15, 17, 15, 15, 15, 15, 16, 19, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 314 240 [15, 16, 16, 16, 16, 18, 17, 17, 15, 16, 16, 17, 17, 15, 16, 14, 15, 15, 16, 15, 19, 16, 15, 13, 16, 16, 16, 16, 19, 18, 16, 18, 16, 16, 15, 14, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 315
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 314 280 [15, 17, 16, 16, 15, 18, 15, 17, 15, 15, 16, 16, 17, 14, 16, 16, 17, 16, 15, 15, 18, 14, 16, 18, 16, 17, 16, 16, 15, 15, 15, 17, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 315
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 315 0 [15, 15, 16, 18, 15, 16, 17, 17, 16, 15, 16, 17, 14, 18, 17, 15, 15, 16, 15, 15, 15, 16, 16, 18, 18, 15, 15, 17, 15, 15, 17, 15, 19, 15, 17, 16, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 315 40 [16, 16, 17, 15, 18, 15, 15, 17, 17, 15, 16, 15, 17, 15, 15, 14, 16, 14, 16, 17, 16, 15, 16, 17, 18, 16, 15, 16, 15, 15, 15, 18, 16, 18, 19, 15, 15, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 315 80 [18, 17, 17, 15, 17, 16, 14, 17, 18, 15, 14, 15, 15, 14, 20, 16, 16, 15, 15, 16, 14, 16, 15, 14, 16, 15, 18, 17, 14, 15, 18, 15, 15, 17, 15, 13, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 315 120 [16, 14, 17, 15, 18, 15, 15, 15, 14, 16, 15, 17, 14, 15, 15, 16, 14, 15, 15, 21, 16, 14, 16, 17, 15, 14, 17, 15, 15, 17, 17, 16, 16, 15, 14, 17, 16, 17, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 315 160 [14, 15, 17, 16, 16, 19, 16, 15, 17, 16, 15, 15, 18, 16, 17, 16, 18, 20, 14, 15, 17, 15, 16, 15, 16, 14, 17, 14, 15, 16, 15, 14, 17, 16, 16, 19, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 315 200 [14, 16, 17, 15, 16, 15, 14, 16, 16, 16, 15, 15, 14, 15, 16, 15, 15, 15, 18, 16, 15, 14, 15, 16, 17, 16, 16, 16, 16, 17, 14, 14, 19, 15, 16, 15, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 315 240 [15, 17, 15, 16, 16, 15, 15, 16, 15, 15, 14, 16, 14, 16, 16, 15, 15, 17, 16, 15, 15, 16, 16, 15, 16, 16, 15, 16, 18, 18, 17, 15, 15, 17, 15, 16, 16, 19, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 316
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 315 280 [16, 17, 16, 15, 16, 17, 17, 16, 15, 15, 16, 15, 17, 14, 15, 15, 15, 17, 15, 17, 14, 15, 17, 15, 15, 16, 15, 15, 18, 17, 14, 16, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 316
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 316 0 [19, 14, 15, 14, 19, 16, 16, 16, 17, 16, 16, 16, 15, 15, 16, 16, 15, 14, 15, 17, 16, 16, 16, 20, 17, 16, 15, 18, 15, 17, 17, 16, 17, 16, 15, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 316 40 [14, 18, 15, 15, 15, 16, 16, 15, 14, 17, 20, 16, 15, 15, 14, 15, 14, 18, 15, 15, 15, 14, 16, 17, 16, 15, 15, 17, 14, 14, 15, 15, 14, 16, 15, 15, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 316 80 [17, 16, 17, 16, 20, 16, 14, 16, 15, 16, 15, 15, 16, 16, 17, 16, 15, 15, 17, 16, 16, 15, 16, 17, 16, 14, 16, 16, 15, 15, 16, 15, 16, 14, 15, 17, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 316 120 [16, 15, 14, 14, 14, 14, 16, 14, 16, 15, 17, 14, 15, 15, 16, 16, 15, 15, 15, 16, 14, 16, 16, 15, 16, 15, 18, 16, 16, 14, 16, 19, 17, 15, 18, 15, 17, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 316 160 [16, 19, 15, 16, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 15, 16, 14, 15, 15, 14, 16, 15, 15, 16, 14, 15, 15, 16, 16, 14, 14, 15, 15, 15, 15, 15, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 316 200 [15, 14, 17, 16, 16, 15, 17, 16, 17, 15, 15, 16, 17, 17, 17, 16, 15, 16, 15, 14, 16, 16, 19, 17, 15, 14, 14, 16, 16, 16, 16, 16, 14, 15, 15, 15, 14, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 316 240 [15, 15, 15, 15, 15, 15, 15, 14, 15, 15, 15, 15, 16, 16, 17, 17, 17, 15, 16, 17, 17, 16, 15, 17, 15, 15, 17, 17, 16, 15, 17, 16, 17, 16, 19, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 317
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 316 280 [15, 16, 18, 15, 16, 17, 19, 14, 17, 15, 16, 16, 16, 16, 15, 16, 14, 14, 15, 15, 16, 15, 16, 15, 17, 15, 15, 15, 16, 15, 16, 13, 14, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 317
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 317 0 [15, 18, 15, 14, 15, 16, 16, 16, 19, 15, 18, 14, 15, 15, 15, 17, 15, 13, 16, 17, 15, 16, 20, 17, 18, 19, 15, 17, 19, 15, 16, 15, 17, 16, 14, 15, 18, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 317 40 [15, 19, 17, 18, 14, 14, 15, 16, 15, 16, 15, 16, 14, 15, 15, 14, 15, 18, 17, 14, 15, 14, 16, 14, 15, 17, 17, 14, 16, 15, 16, 15, 17, 14, 16, 14, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 317 80 [16, 16, 19, 15, 15, 16, 16, 14, 14, 16, 15, 15, 16, 17, 16, 15, 15, 15, 17, 16, 14, 16, 16, 18, 16, 16, 14, 15, 16, 17, 15, 18, 15, 15, 17, 18, 14, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 317 120 [15, 19, 18, 16, 15, 14, 15, 17, 16, 15, 16, 16, 16, 15, 16, 16, 14, 18, 15, 15, 16, 16, 16, 15, 14, 16, 17, 14, 14, 19, 15, 17, 16, 15, 14, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 317 160 [16, 17, 15, 17, 17, 15, 14, 16, 16, 14, 17, 16, 15, 17, 14, 17, 15, 17, 15, 16, 14, 15, 15, 18, 16, 19, 17, 16, 16, 14, 17, 14, 15, 15, 17, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 317 200 [14, 15, 16, 16, 18, 15, 16, 16, 19, 15, 16, 17, 15, 17, 17, 18, 15, 15, 14, 17, 15, 18, 15, 15, 15, 16, 15, 14, 16, 17, 15, 16, 15, 17, 16, 18, 18, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 317 240 [15, 16, 14, 16, 15, 14, 14, 17, 15, 15, 16, 17, 15, 15, 15, 15, 16, 16, 16, 15, 15, 15, 17, 17, 20, 16, 15, 17, 15, 15, 14, 16, 17, 15, 16, 16, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 318
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 317 280 [19, 16, 16, 15, 15, 15, 15, 16, 15, 19, 14, 16, 17, 15, 16, 15, 14, 17, 17, 15, 17, 18, 15, 14, 16, 17, 18, 15, 16, 15, 17, 17, 15, 16, 20, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 318
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 318 0 [19, 14, 16, 16, 14, 14, 16, 16, 16, 15, 16, 17, 16, 15, 15, 16, 15, 15, 16, 21, 18, 17, 16, 15, 14, 17, 16, 16, 15, 14, 18, 16, 15, 15, 16, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 318 40 [18, 15, 17, 16, 15, 14, 16, 16, 15, 16, 15, 14, 18, 18, 16, 18, 15, 16, 15, 18, 16, 16, 18, 15, 16, 16, 14, 17, 17, 16, 16, 15, 14, 17, 20, 14, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 318 80 [16, 16, 15, 16, 16, 14, 16, 15, 19, 17, 15, 16, 16, 15, 16, 17, 16, 16, 18, 15, 20, 17, 16, 17, 15, 15, 17, 16, 15, 16, 16, 15, 18, 17, 17, 14, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 318 120 [16, 16, 16, 18, 16, 16, 15, 16, 14, 18, 18, 15, 15, 16, 15, 16, 15, 17, 14, 16, 16, 16, 15, 16, 16, 14, 14, 15, 17, 17, 14, 17, 18, 15, 14, 14, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 318 160 [15, 19, 19, 15, 18, 18, 17, 17, 16, 16, 15, 16, 18, 16, 14, 17, 15, 16, 13, 18, 16, 15, 15, 18, 16, 19, 17, 17, 13, 18, 15, 18, 16, 15, 14, 16, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 318 200 [16, 17, 16, 14, 17, 14, 15, 15, 16, 15, 16, 16, 15, 15, 17, 15, 17, 17, 16, 16, 19, 15, 19, 16, 17, 14, 16, 15, 16, 17, 14, 15, 17, 16, 20, 17, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 318 240 [15, 16, 16, 19, 19, 20, 15, 15, 18, 17, 15, 16, 16, 15, 14, 17, 16, 14, 15, 15, 15, 17, 15, 18, 16, 16, 16, 14, 17, 15, 15, 15, 16, 16, 16, 15, 17, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 319
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 318 280 [15, 15, 14, 15, 17, 15, 17, 15, 16, 15, 15, 14, 15, 19, 15, 16, 15, 18, 15, 19, 15, 16, 15, 17, 14, 18, 15, 15, 15, 17, 17, 16, 15, 18, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 319
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 0 [17, 17, 16, 14, 16, 17, 15, 15, 16, 17, 15, 16, 15, 15, 15, 16, 19, 16, 15, 17, 15, 17, 14, 16, 16, 15, 15, 15, 13, 17, 13, 15, 17, 15, 16, 16, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 40 [15, 17, 18, 16, 16, 17, 16, 15, 15, 16, 17, 15, 16, 14, 16, 15, 14, 16, 15, 15, 17, 16, 17, 15, 16, 15, 14, 15, 18, 17, 17, 16, 16, 17, 15, 17, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 80 [16, 17, 15, 16, 16, 15, 14, 15, 14, 15, 15, 15, 17, 16, 14, 16, 16, 14, 15, 16, 15, 15, 17, 16, 15, 17, 16, 15, 21, 14, 16, 18, 15, 18, 17, 17, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 120 [16, 17, 15, 17, 15, 15, 17, 15, 18, 17, 17, 15, 16, 16, 16, 15, 16, 16, 16, 15, 15, 15, 17, 18, 14, 16, 17, 15, 15, 16, 14, 17, 15, 17, 15, 15, 15, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 160 [16, 14, 17, 19, 16, 19, 15, 16, 15, 16, 14, 14, 17, 17, 14, 16, 17, 15, 16, 17, 16, 15, 17, 16, 16, 20, 15, 15, 16, 18, 17, 15, 17, 17, 18, 15, 14, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 200 [16, 17, 14, 17, 17, 13, 16, 16, 14, 17, 16, 14, 17, 14, 19, 17, 14, 16, 15, 16, 16, 15, 15, 17, 18, 17, 16, 17, 15, 19, 18, 15, 15, 18, 14, 17, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 240 [15, 15, 16, 17, 17, 20, 18, 16, 16, 15, 17, 19, 16, 16, 16, 17, 14, 15, 17, 16, 14, 17, 15, 16, 14, 15, 15, 16, 15, 17, 18, 13, 15, 17, 16, 18, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 319 280 [15, 17, 15, 14, 17, 16, 17, 17, 15, 17, 16, 16, 16, 15, 16, 15, 15, 18, 16, 16, 15, 16, 15, 16, 18, 16, 18, 17, 16, 17, 14, 15, 18, 18, 16, 14, 17, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 320
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 0 [17, 15, 16, 15, 15, 15, 16, 20, 14, 16, 16, 14, 16, 17, 15, 17, 16, 16, 16, 14, 17, 16, 15, 15, 14, 17, 17, 17, 16, 16, 19, 15, 16, 16, 15, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 40 [16, 16, 15, 16, 14, 16, 17, 16, 15, 16, 15, 15, 16, 16, 15, 15, 17, 16, 17, 13, 16, 19, 16, 15, 17, 16, 16, 14, 15, 17, 16, 15, 16, 16, 16, 14, 15, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 80 [14, 16, 15, 14, 16, 15, 15, 15, 15, 15, 15, 16, 15, 16, 16, 15, 15, 16, 16, 15, 18, 15, 18, 14, 15, 15, 16, 15, 13, 18, 15, 17, 19, 16, 14, 17, 16, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 120 [15, 15, 15, 15, 13, 16, 15, 15, 15, 16, 14, 16, 19, 17, 15, 18, 16, 16, 18, 15, 17, 17, 18, 17, 16, 17, 15, 16, 15, 16, 14, 15, 16, 15, 17, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 160 [14, 15, 16, 16, 16, 16, 14, 15, 17, 18, 16, 17, 15, 17, 18, 14, 17, 16, 19, 16, 16, 15, 15, 15, 16, 15, 16, 16, 17, 17, 16, 18, 18, 15, 18, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 200 [15, 17, 16, 18, 15, 16, 14, 16, 14, 13, 16, 16, 16, 16, 17, 20, 16, 16, 15, 14, 15, 14, 16, 18, 17, 16, 15, 15, 15, 16, 16, 15, 15, 14, 16, 14, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 240 [16, 15, 15, 15, 16, 14, 15, 17, 17, 17, 15, 17, 16, 16, 17, 14, 17, 17, 18, 16, 16, 14, 15, 16, 16, 17, 15, 18, 16, 15, 16, 14, 16, 16, 16, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 320 280 [15, 16, 15, 18, 16, 17, 16, 16, 15, 14, 16, 15, 16, 18, 14, 15, 18, 15, 16, 16, 18, 16, 17, 15, 15, 15, 15, 14, 15, 16, 17, 15, 18, 16, 18, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 321
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 320 320 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 321
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 0 [17, 15, 16, 14, 15, 16, 15, 17, 17, 14, 16, 16, 19, 15, 15, 15, 18, 18, 16, 16, 18, 16, 17, 15, 15, 16, 19, 17, 16, 15, 17, 18, 19, 15, 17, 14, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 40 [18, 18, 16, 15, 14, 19, 15, 16, 15, 15, 16, 15, 15, 17, 17, 18, 17, 16, 16, 15, 15, 16, 16, 18, 14, 15, 15, 16, 17, 15, 14, 15, 16, 15, 16, 16, 15, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 80 [16, 16, 16, 16, 16, 15, 15, 16, 16, 15, 16, 18, 15, 17, 15, 17, 15, 15, 16, 17, 18, 15, 15, 15, 16, 15, 18, 14, 15, 14, 14, 16, 15, 14, 18, 20, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 120 [15, 15, 13, 15, 17, 16, 18, 16, 15, 15, 17, 14, 17, 16, 16, 14, 16, 15, 16, 14, 16, 15, 15, 18, 16, 17, 16, 15, 16, 16, 15, 17, 17, 17, 18, 15, 18, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 160 [15, 17, 18, 15, 14, 16, 17, 16, 16, 17, 16, 15, 17, 16, 14, 17, 16, 17, 14, 16, 14, 18, 15, 14, 16, 16, 16, 17, 16, 17, 19, 15, 15, 15, 14, 18, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 200 [15, 17, 15, 16, 15, 16, 17, 16, 15, 18, 15, 16, 18, 14, 16, 15, 15, 17, 17, 18, 14, 15, 16, 17, 19, 15, 16, 15, 16, 15, 14, 15, 20, 16, 16, 19, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 240 [15, 16, 18, 19, 14, 17, 16, 18, 20, 15, 15, 16, 17, 16, 16, 17, 17, 15, 15, 16, 18, 15, 15, 15, 15, 16, 15, 17, 18, 16, 15, 15, 16, 15, 18, 14, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 321 280 [17, 17, 15, 15, 16, 16, 15, 17, 14, 16, 15, 16, 14, 16, 19, 15, 15, 15, 16, 16, 15, 15, 15, 15, 16, 15, 16, 16, 16, 16, 15, 15, 17, 16, 16, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 322
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 321 320 [17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 322
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 322 0 [16, 15, 17, 15, 15, 18, 16, 17, 15, 16, 18, 16, 14, 17, 16, 15, 15, 17, 15, 16, 14, 14, 18, 16, 15, 16, 17, 16, 16, 16, 15, 17, 16, 15, 16, 16, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 322 40 [16, 18, 18, 16, 15, 16, 15, 15, 15, 17, 18, 16, 15, 16, 15, 15, 17, 16, 17, 16, 20, 16, 15, 15, 14, 16, 15, 14, 14, 15, 18, 15, 20, 17, 16, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 322 80 [17, 18, 15, 15, 14, 17, 16, 17, 16, 15, 17, 15, 15, 16, 16, 21, 15, 16, 16, 17, 19, 17, 16, 15, 15, 18, 15, 16, 16, 15, 16, 15, 16, 15, 14, 15, 15, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 146
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 322 120 [16, 16, 13, 15, 15, 14, 15, 17, 16, 18, 16, 18, 15, 15, 15, 14, 15, 15, 14, 16, 16, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 147
    · obtain rfl : y = 146 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h147 : y < 187
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 322 147 [16, 16, 19, 16, 19, 15, 16, 16, 17, 15, 17, 16, 17, 16, 15, 15, 18, 16, 14, 15, 15, 16, 16, 15, 14, 15, 18, 14, 20, 16, 15, 17, 14, 14, 15, 15, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 227
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 322 187 [14, 16, 18, 17, 15, 15, 16, 16, 14, 16, 17, 16, 15, 16, 18, 16, 14, 15, 16, 17, 17, 16, 17, 18, 16, 16, 16, 14, 19, 14, 17, 19, 16, 16, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 267
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 322 227 [15, 14, 15, 15, 16, 14, 15, 17, 16, 14, 18, 15, 16, 14, 15, 15, 15, 17, 15, 16, 15, 15, 19, 18, 15, 14, 20, 16, 15, 15, 15, 18, 15, 15, 16, 16, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 307
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 322 267 [19, 18, 15, 18, 18, 16, 16, 16, 14, 17, 15, 17, 16, 20, 15, 16, 17, 16, 15, 16, 16, 16, 14, 17, 15, 15, 14, 16, 15, 16, 19, 16, 16, 15, 15, 17, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h307 : y < 323
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 322 307 [18, 14, 15, 17, 15, 15, 15, 15, 17, 16, 14, 15, 16, 15, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 323
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 0 [18, 16, 17, 16, 15, 15, 14, 14, 15, 15, 15, 14, 15, 15, 15, 15, 18, 16, 16, 17, 14, 16, 14, 16, 15, 16, 15, 16, 16, 14, 19, 15, 16, 16, 14, 14, 17, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 40 [16, 18, 16, 16, 18, 15, 16, 15, 16, 16, 14, 14, 15, 15, 16, 17, 14, 14, 17, 16, 14, 21, 21, 18, 16, 15, 15, 18, 16, 14, 15, 17, 18, 16, 16, 15, 18, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 80 [16, 15, 16, 16, 18, 17, 15, 15, 14, 17, 15, 17, 16, 14, 16, 16, 15, 18, 16, 16, 16, 15, 14, 16, 16, 16, 15, 15, 15, 15, 17, 15, 16, 18, 14, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 120 [16, 15, 15, 15, 19, 18, 18, 15, 17, 17, 18, 15, 17, 16, 15, 15, 15, 17, 17, 16, 17, 16, 14, 15, 15, 16, 16, 14, 18, 16, 16, 16, 17, 17, 18, 16, 15, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 160 [15, 14, 14, 17, 15, 15, 17, 15, 16, 18, 16, 16, 15, 15, 18, 14, 14, 17, 14, 14, 16, 15, 15, 18, 16, 15, 15, 17, 16, 16, 14, 16, 17, 15, 17, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 200 [15, 15, 15, 15, 15, 16, 15, 17, 15, 15, 14, 17, 15, 14, 15, 17, 17, 15, 15, 15, 17, 18, 15, 16, 16, 16, 16, 15, 19, 19, 16, 15, 15, 16, 15, 13, 15, 14, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 240 [16, 16, 15, 16, 16, 14, 15, 17, 18, 18, 17, 17, 15, 13, 16, 16, 14, 16, 15, 16, 16, 15, 16, 14, 16, 15, 14, 15, 15, 14, 15, 16, 15, 16, 15, 15, 15, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 323 280 [16, 15, 15, 15, 16, 14, 17, 16, 16, 17, 16, 17, 14, 17, 16, 16, 15, 17, 16, 18, 15, 16, 14, 15, 16, 18, 15, 15, 15, 14, 16, 21, 15, 15, 14, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 324
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 323 320 [15, 16, 18, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 324
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 0 [14, 16, 16, 16, 16, 16, 18, 17, 15, 16, 16, 14, 16, 18, 16, 16, 14, 18, 16, 16, 15, 17, 16, 16, 15, 15, 15, 14, 15, 15, 16, 14, 17, 16, 15, 18, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 40 [15, 16, 13, 15, 16, 14, 15, 17, 16, 17, 18, 15, 14, 17, 14, 16, 16, 15, 15, 15, 15, 14, 15, 14, 15, 16, 17, 16, 15, 16, 16, 17, 15, 16, 17, 16, 14, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 80 [13, 18, 16, 15, 17, 15, 17, 17, 16, 15, 14, 14, 18, 16, 16, 15, 16, 16, 16, 16, 22, 16, 18, 15, 17, 19, 15, 15, 19, 16, 18, 18, 14, 15, 15, 15, 16, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 120 [17, 21, 14, 17, 16, 15, 16, 15, 16, 19, 15, 17, 15, 15, 16, 18, 17, 15, 16, 16, 16, 15, 16, 15, 15, 16, 17, 15, 16, 14, 16, 15, 14, 14, 15, 17, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 160 [16, 14, 14, 14, 15, 16, 16, 17, 17, 17, 17, 16, 16, 15, 15, 17, 16, 15, 16, 17, 16, 16, 17, 14, 19, 16, 15, 16, 16, 15, 16, 15, 16, 16, 16, 17, 17, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 200 [16, 16, 14, 15, 16, 15, 15, 15, 17, 18, 15, 15, 15, 15, 16, 14, 17, 15, 15, 16, 15, 16, 16, 17, 15, 15, 15, 16, 15, 17, 16, 15, 19, 15, 15, 15, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 240 [15, 16, 17, 19, 15, 15, 16, 16, 16, 15, 15, 15, 15, 15, 15, 16, 18, 15, 18, 16, 16, 16, 16, 14, 17, 15, 16, 17, 16, 14, 17, 15, 15, 14, 15, 14, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 324 280 [15, 17, 18, 16, 15, 15, 14, 16, 17, 15, 16, 16, 19, 17, 15, 16, 18, 16, 15, 14, 16, 16, 16, 19, 16, 18, 15, 15, 15, 17, 17, 14, 15, 16, 15, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 325
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 324 320 [16, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
