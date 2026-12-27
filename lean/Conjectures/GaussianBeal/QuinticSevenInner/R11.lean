import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL11 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311]

set_option maxHeartbeats 0 in
theorem rowsOK11 : ∀ t ∈ rowsL11, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 298
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 298 0 [13, 19, 17, 18, 16, 15, 16, 17, 16, 16, 14, 15, 15, 19, 15, 18, 15, 15, 16, 15, 17, 19, 16, 14, 15, 16, 14, 16, 15, 17, 16, 16, 15, 14, 17, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 298 40 [16, 16, 16, 15, 18, 15, 16, 19, 16, 17, 16, 16, 14, 14, 15, 16, 17, 15, 17, 15, 16, 14, 16, 15, 16, 17, 17, 16, 15, 16, 16, 15, 14, 18, 16, 16, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 298 80 [18, 15, 19, 15, 16, 16, 15, 15, 16, 14, 14, 17, 17, 15, 16, 18, 16, 15, 16, 15, 18, 17, 18, 15, 16, 14, 15, 16, 15, 18, 15, 16, 14, 14, 15, 16, 18, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 298 120 [17, 15, 14, 16, 17, 17, 15, 16, 16, 16, 14, 15, 15, 15, 15, 18, 16, 18, 16, 15, 16, 16, 15, 20, 15, 15, 16, 15, 14, 16, 15, 16, 16, 16, 14, 16, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 298 160 [15, 15, 14, 14, 16, 17, 15, 18, 16, 20, 17, 15, 15, 16, 15, 14, 16, 14, 16, 14, 16, 16, 16, 13, 17, 18, 17, 16, 17, 16, 18, 14, 17, 15, 15, 14, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 298 200 [16, 15, 15, 16, 14, 15, 15, 17, 16, 15, 14, 17, 16, 16, 17, 15, 16, 18, 14, 17, 15, 16, 16, 16, 16, 16, 14, 16, 16, 15, 16, 16, 16, 14, 16, 17, 17, 20, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 298 240 [15, 15, 17, 16, 16, 14, 18, 15, 15, 16, 19, 16, 14, 15, 16, 18, 15, 16, 16, 18, 15, 15, 13, 15, 20, 16, 15, 13, 14, 15, 15, 15, 14, 17, 20, 18, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 299
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 298 280 [15, 16, 15, 17, 15, 19, 14, 15, 16, 15, 16, 16, 16, 15, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 299
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 299 0 [19, 13, 15, 15, 16, 17, 16, 14, 17, 15, 16, 16, 15, 15, 19, 19, 15, 16, 17, 18, 19, 14, 16, 17, 16, 18, 16, 15, 16, 14, 15, 19, 15, 16, 17, 18, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 299 40 [14, 17, 16, 16, 16, 15, 16, 17, 17, 14, 19, 17, 14, 15, 15, 15, 15, 16, 15, 17, 15, 15, 14, 16, 16, 17, 18, 15, 16, 16, 18, 16, 15, 15, 16, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 299 80 [15, 16, 14, 14, 15, 16, 15, 17, 16, 16, 15, 16, 16, 15, 18, 15, 17, 15, 17, 17, 14, 15, 16, 15, 16, 17, 16, 15, 16, 16, 14, 16, 16, 15, 16, 18, 14, 20, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 299 120 [16, 14, 15, 16, 16, 17, 17, 14, 15, 15, 19, 15, 16, 15, 13, 16, 15, 15, 17, 15, 16, 16, 16, 14, 14, 17, 19, 17, 16, 15, 17, 16, 17, 16, 15, 17, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 299 160 [19, 15, 14, 17, 16, 17, 15, 16, 15, 15, 14, 14, 14, 17, 14, 16, 14, 14, 16, 16, 14, 17, 15, 14, 14, 16, 14, 18, 16, 16, 17, 17, 16, 15, 14, 15, 16, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 299 200 [14, 16, 17, 16, 15, 16, 18, 18, 17, 16, 16, 16, 17, 16, 18, 16, 17, 15, 16, 14, 15, 16, 16, 14, 17, 17, 17, 19, 18, 14, 16, 15, 14, 16, 15, 15, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 299 240 [17, 15, 17, 16, 17, 15, 14, 16, 15, 17, 19, 16, 17, 14, 14, 14, 14, 16, 15, 15, 15, 15, 17, 16, 16, 16, 17, 16, 17, 17, 17, 17, 17, 15, 17, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 300
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 299 280 [16, 14, 16, 15, 15, 16, 17, 16, 15, 15, 16, 15, 15, 15, 16, 16, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 300
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 300 0 [18, 16, 15, 16, 14, 15, 15, 15, 15, 17, 16, 14, 14, 14, 15, 16, 15, 16, 14, 19, 15, 19, 14, 16, 17, 17, 17, 15, 15, 16, 16, 16, 15, 15, 16, 17, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 300 40 [16, 14, 19, 15, 16, 15, 16, 15, 14, 16, 15, 14, 15, 15, 16, 15, 17, 16, 16, 14, 15, 15, 14, 15, 17, 15, 14, 15, 15, 17, 16, 14, 14, 16, 14, 17, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 300 80 [16, 14, 16, 15, 14, 19, 15, 17, 16, 14, 16, 15, 19, 17, 15, 15, 15, 18, 16, 16, 15, 16, 15, 20, 15, 15, 15, 17, 18, 14, 15, 16, 16, 16, 16, 16, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 300 120 [18, 16, 15, 15, 16, 16, 16, 14, 18, 16, 15, 17, 15, 17, 16, 15, 16, 17, 17, 18, 15, 15, 15, 16, 17, 15, 15, 17, 16, 16, 16, 16, 17, 18, 16, 14, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 300 160 [15, 15, 16, 16, 16, 14, 16, 16, 15, 16, 13, 15, 15, 19, 16, 18, 16, 15, 15, 15, 18, 15, 14, 15, 16, 17, 18, 17, 16, 16, 16, 17, 15, 16, 16, 17, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 300 200 [15, 16, 15, 16, 16, 19, 17, 17, 15, 16, 17, 16, 18, 15, 17, 16, 18, 16, 16, 18, 16, 17, 16, 16, 16, 18, 16, 18, 15, 16, 15, 16, 16, 15, 15, 17, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 300 240 [15, 16, 15, 15, 15, 14, 15, 17, 16, 15, 16, 16, 16, 18, 16, 14, 16, 15, 19, 16, 15, 15, 16, 16, 15, 16, 16, 17, 16, 17, 20, 15, 16, 16, 16, 19, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 301
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 300 280 [17, 17, 17, 14, 16, 18, 17, 15, 18, 16, 16, 18, 16, 17, 15, 15, 19, 15, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 301
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 301 0 [16, 16, 16, 16, 18, 14, 16, 17, 16, 19, 17, 16, 17, 16, 18, 15, 15, 16, 14, 16, 17, 15, 16, 15, 13, 14, 16, 15, 14, 15, 16, 17, 17, 14, 14, 18, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 301 40 [16, 15, 17, 16, 16, 18, 17, 17, 15, 17, 15, 15, 16, 16, 14, 16, 14, 17, 16, 15, 16, 16, 15, 17, 15, 16, 17, 16, 14, 18, 15, 13, 15, 15, 16, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 301 80 [17, 17, 16, 17, 17, 17, 14, 15, 13, 15, 14, 17, 17, 17, 15, 17, 16, 18, 14, 15, 15, 15, 15, 17, 14, 15, 16, 16, 16, 16, 17, 15, 15, 15, 16, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 301 120 [16, 15, 17, 17, 17, 16, 17, 14, 18, 15, 16, 16, 13, 15, 15, 17, 16, 17, 16, 15, 17, 18, 15, 16, 17, 14, 17, 14, 16, 15, 16, 15, 16, 14, 16, 15, 14, 16, 14, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 301 160 [15, 14, 16, 16, 16, 15, 16, 17, 17, 15, 16, 16, 15, 14, 15, 16, 14, 17, 18, 16, 15, 16, 14, 14, 15, 18, 15, 16, 15, 17, 16, 15, 14, 14, 16, 15, 14, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 301 200 [15, 15, 15, 16, 18, 15, 16, 16, 16, 15, 14, 14, 16, 16, 19, 16, 14, 15, 17, 14, 16, 15, 15, 17, 16, 16, 16, 15, 17, 16, 18, 17, 15, 15, 18, 16, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 301 240 [16, 15, 14, 16, 14, 16, 15, 14, 16, 15, 18, 14, 17, 15, 14, 15, 17, 16, 15, 16, 15, 18, 18, 16, 17, 17, 19, 15, 15, 15, 16, 15, 15, 15, 17, 19, 15, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 302
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 301 280 [17, 15, 17, 15, 16, 16, 17, 15, 17, 16, 16, 15, 15, 14, 15, 14, 15, 20, 15, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 302
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 302 0 [19, 15, 16, 15, 17, 18, 15, 15, 16, 15, 16, 15, 14, 16, 15, 17, 15, 15, 16, 18, 16, 19, 16, 15, 15, 16, 14, 14, 20, 14, 16, 17, 16, 15, 15, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 302 40 [16, 16, 18, 16, 14, 16, 16, 16, 15, 15, 18, 16, 15, 19, 17, 16, 15, 15, 16, 16, 15, 17, 16, 15, 18, 18, 20, 15, 17, 19, 17, 16, 14, 16, 17, 14, 18, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 302 80 [17, 18, 16, 14, 15, 15, 16, 16, 15, 17, 15, 15, 15, 17, 15, 15, 14, 17, 15, 14, 15, 16, 16, 16, 19, 14, 16, 17, 16, 16, 15, 15, 16, 15, 15, 16, 18, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 302 120 [16, 15, 17, 17, 15, 16, 15, 17, 15, 17, 15, 16, 16, 16, 15, 17, 15, 17, 16, 15, 16, 17, 18, 16, 14, 14, 17, 16, 16, 14, 15, 17, 16, 15, 15, 19, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 302 160 [15, 16, 14, 15, 16, 14, 15, 15, 17, 15, 15, 13, 16, 17, 16, 16, 17, 16, 18, 16, 15, 15, 15, 17, 15, 15, 17, 15, 19, 17, 17, 16, 15, 16, 15, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 302 200 [14, 15, 18, 16, 13, 15, 14, 16, 16, 14, 17, 16, 14, 16, 16, 15, 14, 16, 15, 16, 17, 17, 14, 15, 15, 17, 16, 13, 15, 15, 16, 15, 16, 16, 17, 15, 17, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 302 240 [16, 17, 16, 15, 15, 15, 15, 16, 18, 17, 15, 15, 19, 15, 16, 16, 16, 16, 17, 17, 18, 14, 16, 20, 16, 15, 15, 15, 16, 16, 15, 16, 14, 16, 16, 15, 16, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 303
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 302 280 [18, 17, 15, 14, 14, 16, 15, 17, 15, 14, 16, 14, 15, 15, 16, 16, 16, 15, 15, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 303
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 303 0 [17, 16, 14, 15, 15, 16, 16, 16, 17, 15, 14, 15, 17, 16, 15, 14, 14, 16, 16, 16, 15, 16, 16, 16, 18, 18, 16, 14, 15, 14, 15, 17, 15, 15, 16, 15, 15, 20, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 303 40 [18, 17, 16, 15, 14, 17, 15, 16, 15, 15, 15, 16, 16, 18, 16, 14, 16, 16, 16, 16, 18, 15, 17, 16, 16, 15, 15, 14, 18, 15, 15, 17, 15, 14, 17, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 303 80 [16, 18, 16, 15, 15, 15, 17, 15, 16, 16, 15, 16, 17, 15, 15, 13, 16, 17, 14, 15, 15, 16, 15, 16, 16, 15, 16, 13, 18, 18, 17, 18, 15, 17, 18, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 303 120 [15, 18, 17, 20, 15, 15, 16, 16, 15, 16, 16, 17, 17, 16, 15, 17, 15, 15, 15, 14, 16, 17, 15, 15, 16, 16, 16, 17, 16, 16, 14, 15, 15, 17, 15, 15, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 303 160 [13, 15, 14, 18, 16, 17, 15, 16, 15, 16, 16, 15, 16, 16, 17, 18, 17, 15, 16, 16, 15, 15, 16, 15, 16, 15, 15, 17, 14, 15, 17, 16, 16, 17, 17, 14, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 303 200 [14, 15, 15, 15, 18, 16, 18, 17, 18, 15, 15, 18, 14, 16, 17, 15, 15, 16, 15, 15, 15, 15, 18, 18, 15, 15, 15, 14, 15, 15, 16, 18, 16, 15, 16, 17, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 303 240 [16, 15, 15, 16, 15, 16, 15, 16, 17, 16, 15, 17, 14, 17, 17, 20, 14, 15, 18, 14, 16, 14, 15, 14, 16, 18, 15, 17, 18, 16, 15, 15, 14, 14, 15, 15, 19, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 304
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 303 280 [17, 16, 13, 17, 15, 16, 15, 16, 16, 17, 15, 16, 16, 15, 16, 15, 15, 18, 17, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 304
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 304 0 [19, 16, 18, 16, 14, 13, 15, 15, 15, 17, 16, 15, 18, 15, 16, 15, 14, 15, 15, 16, 15, 15, 14, 15, 16, 17, 18, 17, 15, 15, 14, 15, 18, 15, 17, 17, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 304 40 [16, 15, 16, 14, 15, 14, 18, 17, 15, 15, 15, 17, 14, 16, 17, 15, 14, 15, 15, 15, 15, 14, 15, 19, 16, 16, 15, 14, 15, 14, 16, 16, 17, 16, 16, 16, 17, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 304 80 [15, 18, 16, 15, 15, 16, 16, 15, 15, 15, 18, 16, 15, 17, 16, 16, 15, 16, 15, 16, 15, 15, 19, 18, 15, 16, 16, 17, 15, 17, 15, 16, 17, 17, 15, 16, 17, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 304 120 [17, 16, 15, 15, 17, 16, 18, 16, 15, 18, 15, 15, 18, 17, 15, 17, 17, 13, 14, 16, 16, 16, 19, 16, 15, 15, 18, 15, 15, 15, 14, 16, 15, 17, 15, 19, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 304 160 [18, 18, 15, 16, 20, 15, 19, 17, 16, 16, 16, 15, 16, 17, 14, 16, 16, 15, 15, 16, 15, 15, 15, 17, 15, 15, 15, 16, 14, 16, 18, 17, 15, 17, 16, 15, 14, 17, 13, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 304 200 [14, 15, 20, 17, 17, 15, 15, 15, 16, 16, 15, 15, 17, 16, 15, 17, 18, 16, 15, 16, 16, 15, 16, 15, 17, 19, 19, 16, 15, 15, 17, 14, 15, 18, 16, 15, 16, 14, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 304 240 [17, 16, 16, 17, 17, 16, 16, 19, 14, 14, 15, 17, 15, 15, 15, 16, 19, 16, 15, 15, 16, 15, 15, 16, 16, 18, 16, 14, 14, 16, 18, 14, 17, 17, 17, 16, 16, 16, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 305
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 304 280 [17, 16, 15, 17, 16, 20, 14, 16, 17, 15, 15, 16, 17, 16, 15, 16, 16, 16, 16, 15, 15, 15, 17, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 305
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 305 0 [15, 16, 15, 15, 15, 15, 16, 16, 16, 16, 16, 14, 15, 18, 16, 17, 14, 15, 16, 17, 16, 16, 15, 17, 15, 15, 14, 15, 16, 16, 19, 18, 15, 17, 15, 15, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 305 40 [15, 15, 14, 15, 16, 13, 16, 15, 16, 17, 18, 16, 17, 15, 16, 14, 15, 16, 16, 17, 15, 19, 16, 20, 17, 16, 15, 14, 15, 16, 16, 15, 14, 16, 17, 16, 17, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 305 80 [17, 15, 16, 15, 15, 15, 17, 18, 15, 18, 16, 15, 18, 15, 17, 16, 15, 17, 15, 22, 16, 17, 16, 15, 15, 14, 14, 16, 16, 15, 16, 15, 15, 15, 15, 14, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 305 120 [17, 15, 15, 15, 15, 16, 14, 20, 16, 17, 15, 20, 16, 15, 14, 16, 16, 17, 14, 15, 16, 16, 14, 16, 17, 18, 13, 15, 16, 16, 15, 16, 18, 16, 15, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 305 160 [16, 16, 16, 16, 14, 19, 16, 14, 16, 18, 16, 14, 15, 16, 17, 15, 13, 18, 14, 15, 16, 16, 22, 15, 16, 17, 15, 16, 14, 15, 14, 16, 16, 14, 15, 14, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 305 200 [14, 16, 14, 15, 17, 15, 17, 16, 16, 15, 16, 18, 16, 17, 16, 15, 17, 15, 13, 15, 14, 15, 15, 17, 15, 14, 19, 17, 16, 18, 16, 16, 15, 19, 14, 16, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 305 240 [16, 14, 15, 17, 15, 19, 16, 16, 15, 14, 16, 15, 16, 18, 15, 16, 15, 16, 15, 17, 14, 17, 16, 17, 16, 15, 17, 18, 15, 17, 17, 16, 15, 15, 17, 18, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 306
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 305 280 [17, 14, 20, 19, 17, 14, 15, 17, 15, 16, 16, 18, 17, 15, 15, 16, 17, 15, 13, 15, 18, 17, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 306
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 306 0 [23, 16, 17, 14, 15, 14, 14, 17, 16, 15, 16, 17, 17, 15, 16, 16, 15, 14, 17, 18, 16, 15, 16, 18, 16, 15, 15, 15, 19, 19, 15, 15, 19, 16, 15, 15, 18, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 306 40 [16, 16, 16, 14, 15, 15, 15, 15, 22, 18, 18, 15, 15, 17, 15, 14, 16, 15, 15, 16, 14, 14, 16, 18, 19, 15, 15, 14, 14, 15, 16, 16, 15, 17, 16, 18, 15, 13, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 306 80 [16, 16, 17, 17, 15, 16, 17, 18, 15, 16, 16, 16, 16, 17, 16, 14, 17, 15, 14, 16, 15, 15, 18, 18, 15, 16, 15, 15, 17, 15, 17, 17, 17, 15, 17, 18, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 306 120 [16, 18, 15, 16, 17, 17, 16, 18, 17, 16, 15, 15, 16, 16, 16, 16, 17, 15, 15, 15, 14, 15, 17, 15, 17, 17, 15, 16, 17, 16, 15, 16, 14, 16, 16, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 306 160 [21, 15, 15, 18, 17, 16, 15, 17, 14, 17, 15, 15, 16, 15, 15, 16, 15, 15, 16, 14, 16, 16, 15, 15, 15, 18, 15, 16, 15, 16, 15, 18, 16, 15, 17, 16, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 306 200 [16, 14, 16, 16, 16, 16, 15, 17, 17, 16, 15, 16, 17, 14, 16, 17, 16, 14, 16, 17, 17, 16, 15, 15, 15, 17, 16, 15, 17, 19, 16, 14, 15, 16, 15, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 306 240 [15, 15, 18, 14, 16, 15, 16, 14, 15, 15, 15, 15, 17, 16, 16, 15, 15, 14, 16, 15, 17, 14, 15, 16, 15, 17, 14, 15, 17, 15, 15, 15, 15, 16, 15, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 307
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 306 280 [16, 16, 16, 21, 15, 16, 15, 17, 17, 17, 18, 19, 18, 17, 15, 15, 19, 15, 17, 15, 13, 15, 15, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 307
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 307 0 [15, 17, 14, 16, 15, 14, 15, 16, 17, 15, 17, 15, 15, 17, 15, 14, 15, 18, 16, 18, 15, 16, 16, 18, 19, 16, 16, 16, 16, 13, 16, 16, 15, 19, 14, 18, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 307 40 [16, 16, 19, 16, 15, 15, 15, 17, 17, 17, 15, 15, 18, 16, 18, 15, 16, 16, 15, 15, 16, 17, 16, 16, 19, 15, 15, 16, 16, 17, 17, 17, 15, 14, 16, 15, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 307 80 [15, 16, 17, 17, 15, 17, 16, 16, 15, 14, 17, 15, 16, 14, 15, 15, 17, 19, 16, 15, 16, 18, 15, 16, 19, 15, 15, 14, 15, 16, 15, 17, 18, 17, 18, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 307 120 [19, 16, 15, 16, 17, 17, 17, 17, 15, 15, 15, 18, 15, 17, 15, 15, 18, 16, 19, 16, 15, 17, 15, 16, 15, 16, 16, 16, 17, 13, 15, 14, 16, 16, 16, 14, 16, 17, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 307 160 [16, 17, 15, 15, 16, 15, 16, 15, 15, 18, 15, 17, 17, 17, 16, 19, 15, 17, 16, 15, 17, 16, 16, 14, 18, 15, 16, 18, 14, 15, 16, 16, 18, 15, 16, 21, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 307 200 [14, 18, 16, 16, 16, 15, 16, 17, 16, 15, 17, 16, 14, 16, 15, 14, 17, 16, 14, 16, 17, 14, 14, 15, 17, 15, 17, 15, 15, 18, 15, 20, 15, 18, 17, 16, 18, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 307 240 [15, 16, 14, 16, 15, 15, 17, 16, 20, 15, 15, 15, 16, 17, 16, 17, 15, 16, 15, 14, 17, 15, 16, 17, 15, 14, 16, 14, 17, 17, 16, 17, 15, 16, 14, 19, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 308
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 307 280 [17, 18, 14, 17, 16, 17, 16, 15, 15, 16, 15, 15, 16, 16, 16, 18, 19, 15, 15, 16, 16, 16, 16, 14, 19, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 308
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 308 0 [15, 17, 17, 17, 16, 17, 16, 14, 16, 16, 17, 14, 15, 17, 15, 17, 14, 14, 15, 17, 15, 17, 16, 15, 15, 20, 14, 17, 15, 16, 14, 14, 17, 15, 15, 14, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 308 40 [14, 15, 17, 15, 15, 17, 15, 15, 17, 14, 17, 16, 16, 16, 15, 15, 16, 14, 16, 17, 17, 15, 15, 16, 16, 17, 18, 15, 15, 17, 15, 17, 16, 16, 19, 18, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 308 80 [17, 15, 15, 16, 18, 14, 16, 15, 15, 20, 15, 15, 15, 15, 16, 15, 15, 15, 14, 15, 16, 15, 16, 17, 14, 16, 15, 16, 17, 16, 16, 16, 16, 17, 18, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 308 120 [17, 16, 16, 16, 15, 16, 16, 17, 16, 15, 15, 16, 18, 19, 15, 15, 17, 16, 15, 16, 17, 16, 15, 15, 16, 15, 16, 15, 14, 17, 15, 15, 24, 15, 14, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 308 160 [15, 15, 15, 16, 16, 17, 14, 15, 17, 17, 17, 15, 15, 16, 16, 17, 16, 19, 15, 15, 17, 16, 16, 16, 15, 15, 17, 14, 17, 15, 16, 16, 15, 16, 16, 15, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 308 200 [14, 16, 16, 16, 14, 17, 15, 18, 17, 14, 16, 15, 17, 16, 16, 16, 17, 17, 13, 17, 16, 15, 16, 16, 17, 17, 16, 14, 15, 20, 18, 19, 15, 15, 17, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 308 240 [16, 16, 17, 14, 17, 16, 16, 16, 15, 15, 16, 16, 16, 15, 15, 14, 16, 15, 15, 17, 16, 14, 15, 16, 16, 16, 15, 18, 16, 15, 14, 16, 15, 14, 16, 16, 18, 19, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 309
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 308 280 [15, 16, 16, 19, 13, 15, 16, 16, 15, 16, 15, 17, 16, 17, 14, 19, 16, 18, 17, 15, 17, 17, 16, 16, 17, 16, 17, 15, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 309
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 309 0 [18, 16, 15, 14, 17, 16, 17, 17, 19, 16, 14, 15, 15, 16, 16, 17, 15, 16, 15, 15, 16, 19, 16, 16, 14, 15, 17, 16, 14, 17, 17, 16, 17, 16, 15, 17, 15, 17, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 309 40 [17, 14, 16, 14, 17, 15, 16, 15, 15, 15, 16, 15, 17, 17, 15, 18, 16, 16, 16, 18, 15, 15, 16, 14, 19, 16, 14, 16, 14, 16, 15, 15, 15, 16, 16, 18, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 309 80 [16, 15, 15, 17, 16, 15, 18, 16, 15, 16, 18, 16, 17, 18, 15, 14, 15, 16, 16, 16, 14, 16, 16, 16, 15, 16, 15, 15, 15, 15, 15, 15, 15, 15, 17, 21, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 309 120 [16, 14, 17, 14, 17, 16, 15, 15, 18, 15, 16, 16, 15, 18, 15, 15, 15, 15, 15, 15, 14, 17, 15, 15, 15, 18, 16, 16, 18, 14, 15, 17, 20, 19, 16, 14, 14, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 309 160 [17, 15, 16, 19, 16, 17, 16, 15, 17, 16, 16, 15, 16, 16, 17, 21, 15, 18, 15, 17, 15, 16, 15, 14, 17, 16, 15, 16, 15, 15, 14, 16, 16, 14, 16, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 309 200 [16, 14, 17, 17, 14, 16, 15, 15, 17, 18, 18, 15, 16, 16, 17, 17, 17, 14, 17, 14, 14, 16, 15, 17, 19, 15, 14, 14, 16, 15, 17, 16, 15, 15, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 309 240 [17, 15, 16, 15, 14, 16, 16, 17, 16, 16, 15, 16, 15, 14, 14, 17, 16, 15, 17, 16, 15, 16, 16, 15, 16, 16, 16, 17, 14, 17, 17, 16, 14, 17, 19, 16, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 310
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 309 280 [16, 15, 15, 16, 15, 15, 16, 16, 17, 16, 15, 19, 15, 15, 14, 19, 15, 16, 17, 17, 16, 18, 16, 15, 15, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 310
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 310 0 [17, 16, 14, 20, 19, 15, 16, 16, 14, 15, 15, 15, 17, 16, 15, 17, 15, 16, 16, 17, 15, 16, 15, 16, 18, 16, 16, 16, 19, 16, 15, 18, 17, 16, 17, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 310 40 [16, 16, 15, 16, 15, 14, 17, 15, 16, 15, 18, 15, 16, 16, 18, 15, 15, 17, 16, 18, 16, 15, 14, 15, 17, 17, 15, 16, 16, 16, 17, 17, 15, 17, 14, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 310 80 [16, 17, 20, 16, 17, 17, 14, 18, 18, 16, 15, 15, 15, 18, 16, 15, 16, 17, 18, 14, 16, 15, 16, 18, 15, 16, 16, 17, 18, 14, 16, 15, 15, 17, 15, 17, 14, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 310 120 [16, 13, 19, 16, 14, 17, 15, 17, 17, 15, 17, 16, 14, 17, 18, 14, 16, 16, 15, 16, 16, 16, 15, 15, 15, 15, 16, 16, 17, 17, 14, 16, 17, 17, 16, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 310 160 [19, 16, 16, 18, 18, 15, 17, 15, 16, 16, 16, 17, 15, 15, 16, 19, 16, 15, 16, 15, 16, 23, 15, 15, 13, 15, 16, 19, 15, 18, 15, 16, 16, 15, 15, 15, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 310 200 [17, 15, 16, 17, 15, 17, 17, 16, 18, 15, 16, 15, 16, 19, 17, 15, 14, 17, 18, 16, 20, 15, 16, 16, 15, 16, 24, 17, 16, 18, 16, 15, 14, 14, 15, 17, 15, 14, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 310 240 [16, 16, 14, 14, 14, 15, 17, 16, 13, 17, 14, 15, 18, 17, 15, 16, 16, 14, 16, 18, 18, 14, 16, 17, 14, 18, 16, 17, 15, 16, 17, 15, 15, 17, 18, 17, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 311
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 310 280 [17, 18, 16, 16, 16, 16, 18, 15, 15, 20, 17, 16, 15, 16, 16, 13, 18, 16, 16, 15, 15, 15, 16, 14, 18, 15, 14, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 311
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 311 0 [17, 15, 15, 18, 16, 16, 16, 15, 16, 15, 15, 14, 16, 14, 15, 16, 15, 16, 17, 15, 18, 18, 16, 16, 16, 15, 17, 16, 18, 16, 18, 14, 15, 16, 17, 16, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 311 40 [13, 16, 17, 16, 17, 20, 14, 15, 15, 14, 13, 14, 16, 16, 15, 15, 15, 18, 16, 16, 15, 15, 14, 16, 15, 17, 19, 14, 15, 16, 16, 15, 16, 17, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 311 80 [14, 17, 15, 15, 16, 17, 16, 16, 16, 16, 14, 16, 15, 15, 17, 16, 15, 19, 16, 17, 15, 16, 18, 16, 17, 14, 15, 16, 16, 15, 15, 14, 16, 18, 17, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 311 120 [14, 16, 15, 16, 17, 15, 15, 16, 16, 15, 16, 16, 21, 20, 16, 16, 14, 17, 15, 16, 17, 17, 15, 15, 15, 15, 15, 16, 15, 20, 15, 14, 17, 14, 15, 17, 19, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 311 160 [18, 14, 15, 17, 17, 19, 16, 16, 15, 14, 16, 15, 14, 18, 14, 15, 14, 13, 15, 15, 15, 16, 15, 14, 15, 15, 16, 15, 15, 15, 16, 17, 16, 16, 15, 14, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 311 200 [15, 17, 15, 17, 13, 15, 18, 15, 15, 15, 14, 21, 16, 17, 16, 14, 16, 15, 17, 15, 16, 17, 18, 14, 16, 19, 17, 15, 16, 15, 16, 15, 15, 14, 17, 15, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 311 240 [15, 15, 14, 14, 16, 16, 15, 18, 15, 19, 14, 15, 16, 16, 17, 15, 16, 16, 16, 15, 17, 14, 17, 14, 18, 15, 15, 16, 17, 20, 16, 17, 16, 16, 16, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 312
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 311 280 [18, 15, 15, 15, 15, 17, 16, 17, 15, 16, 15, 18, 15, 14, 15, 14, 15, 16, 16, 15, 15, 16, 16, 14, 14, 14, 14, 15, 16, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
