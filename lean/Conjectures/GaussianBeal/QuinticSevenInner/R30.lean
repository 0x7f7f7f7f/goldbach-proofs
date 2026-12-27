import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL30 : List Nat := [501, 502, 503, 504, 505, 506, 507, 508, 509]

set_option maxHeartbeats 0 in
theorem rowsOK30 : ∀ t ∈ rowsL30, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 501
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 0 [16, 15, 15, 17, 15, 15, 16, 18, 16, 17, 15, 15, 16, 18, 13, 15, 16, 16, 14, 17, 15, 15, 16, 15, 16, 15, 17, 16, 16, 15, 17, 15, 14, 15, 17, 18, 16, 13, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 40 [16, 16, 18, 16, 16, 14, 16, 14, 16, 16, 15, 16, 17, 15, 17, 16, 15, 16, 16, 16, 14, 17, 19, 16, 16, 16, 15, 15, 18, 17, 15, 15, 15, 16, 16, 13, 16, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 80 [15, 14, 15, 16, 16, 15, 16, 15, 16, 15, 17, 16, 19, 14, 15, 16, 16, 17, 15, 13, 14, 17, 19, 16, 15, 16, 14, 16, 13, 16, 15, 17, 16, 16, 17, 15, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 120 [17, 16, 15, 16, 16, 19, 15, 16, 16, 17, 15, 16, 17, 15, 16, 16, 15, 16, 15, 15, 16, 15, 15, 16, 15, 16, 16, 16, 16, 15, 15, 15, 16, 15, 15, 15, 17, 15, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 160 [17, 17, 15, 15, 15, 16, 14, 15, 16, 16, 15, 16, 16, 15, 17, 18, 15, 15, 17, 20, 18, 18, 17, 16, 17, 17, 16, 15, 13, 15, 15, 17, 15, 16, 16, 16, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 200 [15, 17, 16, 14, 18, 15, 16, 14, 18, 16, 15, 15, 17, 15, 15, 17, 15, 14, 15, 15, 16, 14, 17, 17, 15, 15, 15, 15, 17, 17, 15, 14, 17, 18, 16, 15, 17, 18, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 240 [15, 16, 17, 16, 16, 16, 18, 15, 17, 15, 17, 15, 15, 17, 15, 16, 15, 15, 15, 17, 16, 15, 18, 16, 16, 15, 15, 17, 16, 15, 15, 17, 15, 15, 15, 16, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 280 [15, 15, 16, 14, 15, 16, 17, 16, 16, 15, 18, 15, 16, 18, 14, 15, 16, 17, 15, 16, 18, 15, 18, 17, 14, 17, 16, 18, 15, 16, 16, 14, 16, 17, 18, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 320 [18, 16, 15, 15, 16, 16, 16, 16, 18, 18, 15, 16, 16, 16, 15, 14, 15, 15, 15, 18, 16, 16, 17, 14, 15, 16, 15, 16, 15, 15, 15, 17, 16, 16, 16, 16, 15, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 360 [17, 13, 15, 16, 16, 17, 15, 14, 20, 16, 15, 13, 17, 17, 16, 15, 15, 15, 18, 15, 15, 16, 14, 17, 18, 18, 15, 15, 15, 15, 14, 16, 15, 16, 16, 14, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 400 [14, 19, 16, 19, 17, 17, 15, 18, 16, 16, 18, 16, 17, 15, 17, 17, 14, 18, 16, 16, 18, 18, 14, 16, 17, 18, 15, 16, 15, 15, 15, 15, 15, 17, 18, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 501 440 [16, 16, 15, 15, 20, 16, 15, 15, 15, 16, 17, 16, 17, 15, 16, 17, 15, 15, 16, 14, 14, 15, 15, 16, 15, 15, 16, 14, 14, 16, 16, 19, 15, 16, 16, 15, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 502
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 501 480 [17, 16, 16, 15, 15, 15, 16, 17, 16, 14, 15, 17, 15, 15, 15, 17, 17, 18, 15, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 502
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 0 [17, 17, 15, 16, 18, 16, 16, 15, 15, 16, 14, 17, 15, 14, 18, 15, 16, 16, 16, 17, 15, 14, 14, 18, 16, 14, 17, 15, 15, 15, 14, 15, 16, 15, 16, 16, 17, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 40 [15, 14, 17, 15, 16, 14, 17, 20, 13, 15, 16, 15, 16, 16, 17, 17, 15, 16, 16, 16, 19, 16, 16, 16, 15, 17, 17, 16, 16, 14, 17, 16, 19, 14, 13, 18, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 80 [17, 16, 16, 14, 16, 15, 13, 16, 14, 15, 16, 18, 15, 16, 16, 15, 15, 15, 15, 15, 17, 15, 16, 16, 15, 14, 15, 16, 16, 15, 16, 18, 15, 14, 17, 18, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 120 [15, 16, 17, 15, 16, 15, 16, 15, 15, 15, 15, 16, 18, 16, 15, 17, 16, 15, 14, 18, 16, 16, 16, 15, 15, 15, 15, 14, 17, 18, 17, 16, 15, 16, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 160 [15, 14, 14, 15, 20, 15, 16, 14, 15, 16, 15, 16, 16, 15, 16, 18, 15, 19, 14, 16, 16, 15, 15, 15, 17, 16, 14, 19, 15, 17, 17, 16, 17, 13, 18, 19, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 200 [16, 16, 16, 14, 15, 16, 16, 16, 15, 16, 15, 17, 16, 15, 16, 15, 14, 15, 15, 16, 15, 19, 15, 15, 17, 17, 16, 16, 17, 14, 17, 14, 18, 15, 16, 15, 16, 19, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 240 [17, 16, 16, 18, 16, 17, 16, 15, 17, 17, 14, 15, 17, 15, 17, 16, 16, 14, 16, 16, 16, 15, 16, 16, 15, 15, 15, 16, 15, 17, 17, 14, 15, 16, 16, 16, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 280 [14, 17, 16, 16, 18, 15, 16, 19, 17, 16, 16, 18, 14, 14, 16, 15, 16, 17, 15, 15, 17, 17, 16, 16, 15, 18, 16, 16, 18, 18, 16, 16, 17, 15, 15, 14, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 320 [15, 16, 20, 17, 15, 16, 15, 15, 14, 15, 14, 15, 19, 14, 15, 17, 15, 17, 16, 16, 15, 14, 15, 14, 15, 14, 18, 17, 16, 15, 15, 15, 18, 13, 15, 16, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 360 [16, 14, 16, 17, 15, 17, 18, 17, 16, 16, 18, 15, 17, 15, 15, 19, 16, 15, 15, 15, 16, 15, 16, 16, 16, 15, 17, 14, 13, 18, 14, 15, 15, 20, 15, 16, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 400 [15, 15, 16, 14, 17, 15, 17, 16, 15, 15, 15, 16, 17, 16, 14, 14, 16, 15, 17, 15, 16, 15, 15, 15, 18, 18, 17, 16, 17, 16, 16, 15, 16, 14, 17, 18, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 502 440 [15, 19, 16, 14, 15, 16, 16, 16, 15, 14, 17, 15, 15, 18, 15, 15, 16, 15, 15, 15, 15, 15, 15, 15, 19, 14, 15, 15, 20, 18, 15, 17, 16, 14, 16, 17, 15, 20, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 503
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 502 480 [16, 18, 16, 14, 18, 15, 15, 16, 16, 17, 16, 16, 18, 17, 17, 16, 16, 15, 15, 17, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 503
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 0 [16, 15, 15, 17, 17, 17, 16, 18, 14, 15, 16, 16, 14, 16, 18, 16, 15, 16, 16, 15, 15, 15, 16, 16, 16, 15, 15, 15, 16, 15, 15, 16, 19, 16, 16, 14, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 40 [18, 17, 15, 16, 16, 16, 16, 16, 15, 22, 15, 16, 15, 17, 17, 18, 17, 17, 18, 14, 15, 17, 18, 15, 18, 16, 16, 14, 15, 19, 16, 17, 16, 15, 16, 15, 19, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 80 [15, 16, 15, 18, 14, 14, 16, 16, 15, 15, 17, 19, 16, 16, 15, 14, 18, 15, 17, 15, 19, 18, 20, 15, 17, 15, 14, 15, 17, 14, 15, 16, 16, 16, 14, 15, 16, 19, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 120 [18, 16, 15, 17, 15, 16, 19, 18, 15, 16, 15, 14, 15, 18, 17, 16, 16, 15, 15, 15, 17, 15, 16, 16, 16, 16, 16, 15, 15, 16, 18, 17, 14, 15, 15, 15, 15, 20, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 160 [14, 17, 16, 15, 20, 15, 15, 15, 16, 16, 15, 18, 15, 17, 16, 16, 15, 16, 16, 17, 16, 14, 15, 16, 15, 16, 17, 15, 17, 15, 17, 19, 16, 15, 15, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 200 [16, 15, 15, 16, 15, 15, 18, 15, 15, 15, 16, 17, 15, 16, 16, 15, 15, 20, 15, 16, 14, 16, 20, 16, 15, 14, 17, 15, 18, 17, 15, 17, 16, 14, 15, 19, 14, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 240 [16, 15, 15, 15, 15, 16, 16, 16, 15, 16, 16, 16, 14, 15, 15, 14, 16, 15, 15, 16, 14, 17, 19, 17, 16, 15, 16, 15, 15, 15, 16, 15, 16, 15, 16, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 280 [15, 16, 16, 15, 16, 20, 15, 17, 17, 16, 19, 18, 16, 15, 14, 15, 16, 15, 15, 16, 17, 15, 17, 18, 15, 16, 16, 14, 18, 15, 15, 17, 15, 14, 17, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 320 [17, 16, 19, 16, 18, 16, 15, 16, 14, 15, 16, 17, 15, 15, 16, 16, 15, 19, 16, 14, 15, 15, 15, 16, 16, 16, 16, 15, 16, 15, 14, 15, 15, 16, 16, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 360 [15, 16, 17, 15, 14, 15, 17, 16, 13, 17, 17, 16, 15, 16, 16, 18, 16, 16, 17, 14, 16, 16, 16, 15, 16, 14, 15, 16, 17, 14, 16, 19, 15, 17, 15, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 400 [16, 14, 16, 14, 15, 15, 16, 18, 18, 16, 16, 17, 17, 14, 17, 16, 16, 15, 16, 14, 16, 18, 16, 16, 17, 16, 15, 17, 16, 15, 16, 15, 17, 17, 17, 16, 15, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 503 440 [16, 15, 16, 20, 14, 16, 14, 16, 15, 16, 20, 15, 17, 14, 14, 16, 15, 15, 16, 15, 17, 15, 16, 17, 15, 15, 18, 15, 15, 14, 16, 15, 17, 16, 16, 21, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 504
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 503 480 [15, 19, 15, 17, 16, 15, 16, 16, 17, 16, 14, 16, 15, 17, 14, 18, 16, 18, 15, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 504
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 0 [14, 15, 14, 19, 17, 15, 15, 17, 16, 15, 15, 16, 14, 14, 16, 16, 15, 15, 16, 17, 15, 15, 16, 17, 16, 15, 18, 13, 18, 15, 16, 17, 16, 15, 14, 17, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 40 [15, 15, 13, 15, 16, 17, 16, 16, 14, 14, 18, 20, 15, 15, 15, 15, 16, 16, 20, 15, 17, 15, 16, 17, 16, 15, 16, 14, 18, 16, 16, 17, 15, 15, 16, 14, 14, 18, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 80 [14, 17, 17, 16, 15, 16, 15, 16, 17, 15, 18, 16, 17, 17, 16, 16, 17, 15, 15, 16, 15, 15, 21, 14, 15, 15, 17, 15, 15, 16, 18, 16, 14, 16, 16, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 120 [16, 15, 15, 15, 16, 17, 16, 15, 15, 15, 15, 15, 16, 15, 15, 15, 14, 15, 18, 17, 16, 14, 17, 15, 16, 18, 16, 18, 16, 15, 15, 15, 16, 16, 17, 17, 14, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 160 [16, 16, 16, 15, 15, 17, 15, 16, 14, 19, 15, 15, 17, 15, 13, 16, 15, 16, 16, 19, 16, 14, 18, 15, 15, 15, 14, 15, 15, 15, 16, 16, 14, 15, 18, 14, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 200 [15, 15, 17, 17, 15, 16, 15, 18, 16, 16, 17, 15, 15, 17, 16, 17, 23, 16, 16, 16, 17, 15, 18, 17, 16, 15, 17, 14, 17, 15, 15, 14, 16, 15, 15, 15, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 240 [15, 15, 15, 14, 17, 15, 15, 15, 16, 17, 17, 14, 15, 15, 16, 15, 14, 17, 17, 16, 16, 15, 17, 15, 15, 16, 15, 14, 15, 16, 15, 17, 16, 17, 15, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 280 [19, 16, 15, 16, 19, 15, 16, 20, 15, 19, 18, 15, 16, 15, 17, 14, 14, 17, 16, 16, 15, 16, 16, 14, 15, 16, 17, 17, 16, 17, 15, 16, 15, 15, 17, 15, 17, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 320 [17, 16, 15, 19, 15, 16, 16, 18, 16, 15, 15, 16, 14, 16, 15, 16, 17, 15, 15, 19, 16, 16, 16, 15, 19, 16, 17, 15, 16, 18, 17, 14, 15, 17, 17, 16, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 360 [17, 16, 17, 14, 18, 16, 17, 15, 15, 14, 17, 16, 15, 16, 16, 15, 15, 16, 14, 15, 14, 14, 15, 17, 17, 16, 20, 17, 18, 14, 16, 16, 16, 14, 15, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 400 [14, 15, 16, 16, 17, 16, 18, 20, 15, 15, 16, 16, 15, 15, 18, 17, 15, 15, 15, 18, 15, 14, 15, 17, 16, 15, 16, 14, 15, 18, 14, 14, 16, 18, 15, 17, 20, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 504 440 [20, 14, 16, 16, 14, 18, 15, 16, 15, 16, 15, 16, 15, 16, 16, 17, 16, 16, 16, 15, 17, 13, 16, 17, 17, 20, 18, 16, 16, 16, 15, 16, 16, 15, 15, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 505
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 504 480 [16, 16, 17, 15, 15, 14, 17, 15, 13, 15, 15, 16, 15, 16, 14, 16, 14, 17, 16, 15, 14, 15, 16, 16, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 505
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 0 [17, 16, 15, 14, 17, 17, 18, 15, 16, 15, 16, 14, 14, 17, 16, 15, 16, 16, 15, 18, 14, 19, 17, 15, 16, 17, 16, 16, 15, 17, 16, 16, 16, 15, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 40 [16, 15, 16, 15, 15, 19, 16, 16, 17, 14, 16, 16, 15, 14, 17, 14, 17, 13, 15, 16, 16, 17, 17, 16, 14, 15, 16, 16, 15, 16, 16, 18, 15, 14, 16, 16, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 80 [16, 16, 14, 18, 15, 17, 16, 19, 16, 15, 17, 16, 14, 19, 16, 18, 16, 16, 16, 17, 16, 16, 15, 16, 16, 15, 16, 16, 16, 16, 14, 17, 16, 14, 17, 16, 17, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 120 [17, 16, 15, 16, 19, 17, 17, 16, 16, 16, 14, 16, 17, 17, 15, 19, 17, 15, 15, 16, 16, 17, 16, 15, 14, 16, 15, 16, 17, 16, 18, 16, 14, 15, 19, 14, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 160 [14, 15, 15, 15, 17, 18, 19, 14, 13, 15, 15, 15, 16, 16, 16, 21, 15, 17, 17, 17, 14, 15, 15, 16, 17, 15, 15, 18, 16, 15, 16, 14, 15, 15, 15, 17, 15, 19, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 200 [17, 16, 16, 15, 16, 15, 16, 15, 17, 16, 17, 15, 18, 16, 15, 17, 14, 18, 16, 16, 15, 15, 16, 17, 15, 15, 17, 17, 14, 15, 15, 17, 16, 15, 16, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 240 [15, 16, 16, 15, 15, 15, 15, 14, 16, 19, 15, 15, 17, 15, 15, 18, 15, 16, 16, 15, 16, 16, 15, 20, 15, 21, 17, 16, 14, 16, 16, 17, 17, 19, 17, 16, 16, 17, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 280 [17, 15, 16, 17, 17, 15, 17, 15, 16, 15, 15, 14, 15, 14, 14, 15, 16, 15, 14, 15, 15, 16, 20, 15, 14, 15, 15, 15, 13, 17, 14, 16, 16, 16, 16, 16, 16, 15, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 320 [14, 14, 17, 17, 15, 15, 15, 15, 14, 15, 17, 16, 16, 15, 15, 16, 16, 17, 15, 16, 16, 17, 16, 15, 16, 16, 15, 16, 15, 17, 15, 16, 17, 16, 16, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 360 [15, 16, 15, 15, 15, 14, 15, 16, 15, 14, 16, 16, 18, 17, 18, 15, 16, 16, 15, 17, 19, 14, 16, 16, 19, 16, 13, 16, 14, 15, 16, 17, 15, 18, 15, 19, 17, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 400 [16, 14, 16, 15, 16, 16, 17, 15, 18, 17, 16, 14, 14, 16, 17, 14, 16, 15, 16, 15, 15, 15, 15, 16, 16, 15, 16, 16, 16, 14, 15, 16, 17, 15, 15, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 505 440 [14, 16, 15, 15, 17, 16, 17, 15, 15, 16, 14, 18, 18, 16, 16, 15, 17, 15, 14, 16, 17, 16, 16, 15, 16, 14, 15, 17, 16, 19, 17, 17, 14, 15, 18, 16, 13, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 506
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 505 480 [17, 14, 17, 17, 17, 14, 16, 15, 14, 15, 17, 15, 16, 16, 16, 14, 17, 15, 17, 15, 16, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 506
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 0 [16, 19, 16, 16, 17, 17, 19, 14, 14, 16, 18, 14, 16, 15, 16, 20, 16, 16, 15, 15, 14, 16, 15, 16, 15, 18, 16, 17, 17, 15, 16, 15, 16, 17, 15, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 40 [16, 17, 14, 15, 16, 16, 15, 19, 15, 15, 15, 15, 14, 16, 14, 15, 17, 18, 15, 16, 18, 15, 16, 15, 18, 17, 15, 15, 18, 14, 14, 16, 17, 17, 17, 16, 18, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 80 [15, 14, 16, 15, 18, 15, 16, 15, 17, 17, 17, 15, 14, 17, 17, 15, 15, 18, 16, 19, 14, 18, 15, 14, 16, 19, 17, 15, 17, 15, 16, 17, 16, 19, 15, 15, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 120 [15, 15, 16, 16, 15, 15, 14, 14, 16, 15, 15, 14, 16, 16, 15, 15, 18, 16, 16, 15, 17, 17, 14, 16, 16, 16, 16, 18, 15, 15, 16, 15, 17, 15, 16, 19, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 160 [15, 16, 15, 15, 15, 17, 15, 16, 17, 16, 19, 15, 15, 15, 16, 15, 15, 16, 17, 15, 16, 15, 15, 18, 16, 15, 17, 15, 14, 19, 16, 17, 14, 15, 15, 15, 15, 20, 21, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 200 [15, 17, 15, 16, 16, 15, 17, 15, 16, 14, 14, 18, 16, 17, 14, 15, 17, 15, 15, 15, 16, 17, 16, 15, 15, 15, 15, 14, 16, 18, 19, 17, 18, 15, 16, 15, 16, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 240 [14, 16, 15, 14, 18, 16, 16, 16, 17, 15, 17, 15, 16, 14, 16, 16, 16, 17, 14, 16, 15, 18, 16, 16, 14, 15, 14, 15, 16, 16, 15, 16, 16, 18, 15, 15, 15, 19, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 280 [16, 17, 17, 15, 15, 14, 16, 17, 19, 16, 16, 17, 16, 17, 17, 16, 15, 14, 23, 18, 15, 15, 15, 17, 16, 16, 14, 16, 17, 17, 14, 16, 16, 19, 14, 14, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 320 [15, 17, 16, 20, 18, 14, 15, 14, 15, 16, 18, 15, 14, 17, 16, 16, 17, 15, 17, 17, 15, 15, 16, 16, 16, 15, 14, 15, 16, 15, 17, 16, 14, 16, 16, 15, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 360 [16, 14, 15, 19, 16, 16, 16, 16, 16, 17, 16, 15, 16, 15, 16, 16, 16, 14, 14, 22, 16, 15, 17, 16, 20, 14, 13, 15, 16, 17, 14, 14, 15, 15, 18, 17, 17, 16, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 400 [18, 16, 15, 16, 15, 15, 16, 15, 14, 16, 15, 17, 16, 14, 16, 15, 15, 17, 15, 17, 14, 17, 15, 17, 18, 15, 15, 17, 16, 18, 15, 15, 17, 16, 17, 16, 14, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 506 440 [15, 15, 17, 16, 17, 19, 14, 15, 15, 15, 16, 15, 15, 15, 14, 16, 16, 17, 14, 16, 16, 15, 15, 17, 16, 15, 15, 16, 14, 15, 19, 16, 16, 15, 17, 16, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 507
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 506 480 [15, 14, 15, 14, 14, 20, 15, 15, 17, 15, 16, 16, 16, 15, 15, 16, 18, 14, 15, 16, 14, 16, 16, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 507
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 0 [15, 15, 16, 17, 17, 17, 15, 16, 16, 16, 17, 14, 17, 15, 16, 15, 15, 15, 15, 14, 16, 16, 16, 15, 15, 15, 18, 15, 15, 17, 16, 17, 17, 18, 15, 16, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 40 [15, 16, 14, 16, 18, 15, 15, 16, 15, 16, 16, 15, 18, 15, 20, 17, 17, 17, 15, 15, 17, 15, 15, 16, 16, 17, 16, 15, 15, 15, 14, 17, 15, 17, 15, 16, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 80 [14, 15, 15, 16, 16, 15, 19, 16, 14, 14, 14, 17, 14, 16, 14, 16, 15, 17, 15, 16, 17, 16, 15, 16, 15, 16, 16, 14, 16, 15, 15, 17, 16, 16, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 120 [16, 17, 15, 17, 14, 17, 15, 16, 15, 15, 15, 16, 14, 15, 15, 16, 17, 15, 15, 15, 15, 13, 15, 17, 16, 14, 14, 15, 18, 15, 15, 15, 15, 16, 15, 15, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 160 [15, 20, 17, 16, 14, 15, 16, 14, 15, 17, 16, 16, 16, 16, 14, 18, 15, 14, 16, 17, 16, 15, 16, 14, 18, 16, 17, 16, 16, 18, 15, 16, 14, 18, 15, 17, 18, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 200 [16, 16, 15, 18, 17, 15, 17, 15, 15, 14, 14, 14, 16, 16, 16, 15, 16, 16, 15, 14, 17, 17, 19, 16, 16, 16, 15, 18, 16, 15, 15, 19, 15, 15, 16, 18, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 240 [16, 16, 15, 16, 16, 17, 15, 17, 15, 18, 15, 19, 16, 15, 16, 24, 18, 14, 15, 17, 15, 16, 15, 14, 16, 14, 16, 15, 14, 19, 16, 15, 17, 15, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 280 [16, 15, 16, 17, 16, 16, 13, 16, 16, 16, 15, 16, 15, 16, 18, 15, 15, 17, 17, 16, 17, 16, 18, 21, 15, 16, 18, 18, 16, 15, 16, 15, 16, 16, 15, 15, 15, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 320 [18, 16, 16, 16, 13, 15, 18, 16, 16, 15, 15, 17, 14, 14, 15, 14, 16, 16, 16, 15, 17, 15, 15, 15, 16, 14, 15, 14, 16, 16, 14, 16, 15, 17, 17, 18, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 360 [15, 17, 16, 16, 15, 15, 15, 19, 15, 15, 16, 16, 15, 16, 19, 14, 16, 16, 17, 17, 15, 16, 16, 16, 15, 13, 15, 16, 17, 15, 16, 15, 16, 15, 16, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 400 [15, 14, 15, 16, 18, 15, 19, 14, 14, 14, 16, 15, 16, 20, 16, 15, 17, 15, 15, 16, 16, 18, 19, 16, 15, 17, 16, 16, 18, 16, 17, 16, 16, 17, 18, 14, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 507 440 [15, 16, 15, 16, 15, 17, 15, 15, 15, 15, 15, 16, 17, 16, 16, 18, 16, 15, 15, 15, 15, 17, 14, 18, 19, 15, 16, 15, 15, 16, 16, 17, 15, 14, 16, 16, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 508
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 507 480 [15, 17, 15, 15, 17, 17, 15, 16, 14, 19, 16, 19, 17, 16, 16, 14, 17, 14, 17, 17, 19, 16, 16, 15, 14, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 508
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 0 [16, 18, 14, 16, 16, 16, 17, 16, 16, 18, 14, 16, 15, 16, 16, 16, 17, 14, 14, 15, 17, 14, 15, 18, 18, 15, 15, 16, 21, 16, 15, 14, 15, 17, 15, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 40 [15, 14, 15, 15, 14, 18, 15, 18, 14, 17, 16, 14, 19, 15, 15, 15, 15, 16, 17, 16, 16, 17, 18, 16, 16, 16, 15, 17, 16, 14, 16, 17, 16, 15, 16, 16, 17, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 80 [17, 14, 17, 17, 15, 15, 16, 16, 14, 17, 16, 14, 15, 15, 16, 15, 15, 14, 16, 15, 16, 15, 14, 20, 19, 15, 16, 17, 15, 14, 18, 15, 16, 16, 15, 15, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 120 [15, 16, 13, 16, 18, 16, 15, 15, 16, 16, 15, 17, 16, 15, 17, 17, 16, 15, 15, 14, 15, 15, 15, 15, 16, 15, 16, 16, 15, 16, 15, 14, 14, 14, 14, 16, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 160 [15, 17, 15, 14, 15, 14, 15, 17, 16, 17, 16, 16, 15, 16, 16, 14, 15, 16, 15, 16, 16, 15, 16, 16, 16, 14, 16, 17, 15, 16, 15, 16, 17, 17, 18, 18, 17, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 200 [14, 14, 17, 16, 15, 17, 17, 17, 14, 15, 15, 16, 14, 17, 14, 15, 14, 18, 16, 14, 17, 15, 16, 15, 13, 16, 15, 16, 19, 17, 15, 19, 16, 15, 16, 19, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 240 [18, 16, 19, 17, 16, 16, 16, 15, 15, 17, 18, 18, 16, 16, 14, 14, 15, 16, 15, 15, 16, 16, 17, 16, 14, 16, 16, 18, 16, 16, 17, 16, 15, 16, 14, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 280 [15, 16, 16, 18, 16, 16, 15, 15, 17, 16, 16, 16, 14, 16, 15, 17, 17, 15, 16, 17, 16, 17, 15, 16, 17, 16, 16, 15, 16, 18, 14, 16, 17, 15, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 320 [16, 17, 15, 17, 16, 14, 14, 17, 16, 17, 16, 15, 16, 15, 16, 16, 14, 15, 19, 15, 15, 14, 15, 15, 17, 17, 16, 16, 16, 15, 16, 16, 15, 17, 15, 15, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 360 [16, 17, 17, 17, 16, 16, 17, 17, 17, 16, 15, 18, 18, 18, 18, 16, 16, 15, 15, 15, 15, 17, 14, 15, 16, 15, 14, 15, 16, 15, 16, 16, 14, 16, 15, 14, 14, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 400 [17, 14, 15, 17, 16, 18, 15, 18, 16, 15, 15, 16, 16, 17, 16, 16, 20, 17, 15, 16, 16, 16, 16, 15, 18, 15, 16, 16, 17, 15, 17, 15, 14, 17, 17, 16, 18, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 508 440 [17, 15, 16, 16, 15, 14, 15, 17, 15, 17, 16, 18, 16, 16, 15, 17, 17, 16, 15, 16, 15, 16, 15, 16, 16, 15, 17, 15, 16, 16, 14, 15, 15, 16, 17, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 509
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 508 480 [14, 15, 16, 17, 16, 15, 14, 16, 15, 16, 15, 15, 17, 18, 19, 16, 18, 17, 14, 15, 19, 17, 15, 16, 16, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 509
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 0 [16, 16, 15, 17, 15, 19, 15, 16, 15, 18, 15, 15, 18, 14, 17, 18, 15, 16, 16, 17, 15, 15, 15, 17, 16, 16, 18, 16, 20, 16, 16, 15, 14, 16, 16, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 40 [15, 15, 14, 16, 15, 17, 16, 16, 15, 16, 15, 16, 15, 17, 14, 14, 16, 20, 14, 16, 18, 14, 16, 15, 15, 16, 16, 14, 19, 16, 15, 18, 17, 14, 15, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 80 [17, 14, 15, 18, 16, 15, 16, 16, 16, 18, 14, 18, 17, 15, 16, 17, 17, 17, 17, 15, 17, 15, 17, 15, 16, 15, 17, 15, 15, 17, 16, 16, 15, 17, 15, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 120 [15, 17, 22, 15, 16, 15, 17, 16, 14, 13, 16, 15, 15, 16, 16, 15, 16, 16, 17, 15, 16, 15, 17, 14, 15, 17, 14, 15, 16, 16, 18, 15, 15, 16, 14, 16, 15, 19, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 160 [14, 17, 16, 15, 16, 17, 16, 17, 16, 16, 16, 14, 15, 18, 15, 15, 15, 14, 16, 17, 13, 15, 18, 20, 15, 15, 14, 15, 17, 14, 15, 15, 15, 15, 16, 18, 17, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 200 [19, 18, 15, 15, 15, 15, 20, 16, 17, 15, 16, 15, 13, 16, 16, 15, 16, 16, 19, 19, 15, 20, 14, 15, 15, 15, 16, 15, 16, 17, 15, 16, 15, 15, 16, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 240 [16, 15, 14, 17, 17, 15, 15, 17, 16, 16, 14, 15, 16, 15, 17, 15, 14, 17, 15, 15, 15, 14, 17, 16, 14, 15, 15, 15, 15, 16, 15, 18, 16, 14, 15, 18, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 280 [17, 16, 17, 16, 14, 18, 16, 16, 15, 18, 15, 15, 16, 17, 15, 16, 16, 17, 15, 15, 15, 16, 14, 16, 15, 16, 16, 15, 15, 17, 16, 14, 15, 17, 16, 16, 14, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 320 [20, 16, 15, 15, 15, 15, 18, 17, 18, 17, 15, 16, 15, 15, 14, 14, 16, 15, 17, 17, 16, 15, 15, 15, 17, 17, 14, 16, 17, 22, 16, 17, 15, 15, 16, 14, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 360 [14, 15, 15, 14, 17, 17, 17, 15, 15, 17, 17, 18, 15, 14, 16, 14, 16, 15, 17, 16, 16, 19, 16, 17, 16, 15, 17, 17, 17, 16, 15, 16, 16, 16, 18, 14, 14, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 400 [16, 16, 15, 15, 16, 19, 15, 15, 16, 15, 20, 15, 16, 16, 15, 16, 17, 17, 15, 17, 16, 16, 14, 16, 16, 17, 16, 15, 17, 19, 15, 15, 15, 15, 14, 17, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 509 440 [14, 17, 16, 16, 15, 15, 15, 14, 15, 16, 15, 19, 16, 17, 16, 16, 13, 15, 15, 14, 15, 15, 16, 16, 15, 16, 16, 15, 16, 17, 17, 17, 16, 16, 17, 15, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 510
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 509 480 [18, 15, 14, 14, 15, 15, 16, 15, 17, 18, 17, 14, 16, 16, 16, 15, 15, 15, 16, 16, 16, 15, 15, 17, 16, 15, 16, 16, 16, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
