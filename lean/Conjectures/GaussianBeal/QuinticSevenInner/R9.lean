import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL9 : List Nat := [269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283]

set_option maxHeartbeats 0 in
theorem rowsOK9 : ∀ t ∈ rowsL9, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 269
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 269 0 [17, 16, 18, 15, 15, 16, 15, 15, 19, 16, 20, 16, 16, 16, 14, 15, 16, 19, 14, 15, 15, 15, 16, 17, 16, 14, 15, 16, 15, 16, 17, 16, 16, 15, 15, 16, 15, 13, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 269 40 [15, 17, 17, 16, 16, 15, 14, 18, 16, 17, 17, 17, 15, 15, 16, 15, 15, 16, 15, 15, 15, 17, 19, 16, 14, 14, 16, 18, 17, 16, 18, 16, 17, 14, 16, 16, 17, 15, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 269 80 [15, 15, 16, 16, 17, 14, 14, 14, 17, 16, 15, 15, 15, 16, 16, 16, 14, 15, 16, 13, 14, 22, 17, 15, 16, 17, 17, 17, 14, 14, 15, 19, 15, 16, 15, 15, 18, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 269 120 [15, 18, 18, 16, 17, 16, 15, 16, 15, 15, 17, 18, 17, 17, 18, 16, 15, 15, 18, 16, 16, 16, 17, 16, 15, 14, 15, 15, 16, 17, 15, 16, 15, 14, 16, 17, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 269 160 [15, 15, 15, 14, 15, 17, 17, 17, 16, 16, 14, 15, 16, 17, 16, 16, 15, 15, 18, 14, 15, 17, 15, 15, 16, 16, 17, 15, 16, 16, 15, 15, 16, 16, 16, 15, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 269 200 [16, 19, 15, 15, 17, 16, 14, 14, 15, 15, 16, 14, 14, 16, 15, 14, 16, 16, 14, 15, 15, 13, 16, 15, 15, 14, 18, 15, 19, 17, 14, 15, 18, 15, 17, 14, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 270
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 269 240 [16, 16, 16, 17, 15, 16, 18, 16, 15, 15, 16, 16, 16, 16, 16, 17, 14, 16, 13, 15, 18, 16, 16, 16, 15, 15, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 270
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 270 0 [17, 15, 15, 14, 18, 15, 16, 16, 15, 17, 17, 16, 14, 16, 15, 14, 15, 15, 16, 16, 15, 16, 15, 15, 17, 14, 14, 16, 15, 16, 16, 16, 18, 20, 17, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 270 40 [15, 15, 17, 15, 17, 18, 15, 15, 15, 15, 16, 17, 18, 16, 16, 15, 16, 19, 14, 15, 15, 15, 16, 15, 17, 19, 16, 23, 16, 14, 18, 16, 19, 15, 16, 16, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 270 80 [16, 18, 15, 17, 17, 15, 16, 16, 16, 15, 14, 15, 17, 18, 16, 16, 15, 17, 16, 16, 16, 19, 15, 17, 16, 16, 15, 14, 18, 16, 18, 16, 15, 16, 17, 14, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 270 120 [17, 18, 16, 16, 17, 15, 17, 14, 22, 14, 16, 18, 17, 16, 17, 16, 17, 16, 18, 16, 14, 17, 14, 17, 17, 17, 16, 14, 14, 15, 15, 16, 15, 16, 16, 15, 16, 15, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 270 160 [15, 17, 16, 16, 15, 14, 17, 16, 14, 17, 17, 15, 19, 16, 17, 16, 15, 16, 17, 17, 15, 18, 16, 15, 16, 16, 15, 16, 16, 16, 15, 16, 15, 15, 19, 19, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 270 200 [16, 16, 15, 15, 15, 18, 15, 16, 16, 15, 16, 18, 15, 14, 19, 16, 16, 15, 14, 15, 15, 16, 14, 17, 17, 16, 15, 17, 16, 17, 15, 16, 16, 15, 15, 14, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 271
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 270 240 [17, 15, 14, 15, 17, 17, 16, 16, 16, 16, 16, 14, 15, 17, 15, 16, 17, 15, 16, 16, 16, 17, 15, 16, 15, 18, 16, 14, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 271
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 271 0 [15, 15, 14, 14, 17, 18, 15, 16, 16, 16, 15, 17, 17, 18, 16, 15, 16, 17, 14, 15, 16, 16, 16, 17, 16, 15, 18, 17, 16, 15, 17, 22, 15, 15, 15, 14, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 271 40 [15, 15, 17, 15, 16, 17, 15, 15, 15, 14, 17, 16, 14, 16, 16, 18, 15, 16, 15, 15, 16, 16, 15, 16, 15, 16, 15, 15, 18, 15, 18, 16, 17, 15, 17, 14, 16, 13, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 271 80 [14, 17, 17, 16, 16, 16, 16, 16, 16, 16, 17, 16, 17, 15, 16, 15, 16, 18, 14, 17, 16, 16, 15, 15, 14, 17, 14, 17, 15, 16, 15, 15, 16, 15, 15, 16, 16, 16, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 271 120 [16, 18, 16, 15, 15, 17, 16, 16, 18, 16, 17, 15, 16, 15, 16, 16, 17, 16, 15, 17, 16, 15, 19, 17, 17, 16, 17, 14, 15, 14, 16, 15, 18, 16, 14, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 271 160 [16, 16, 15, 16, 15, 15, 16, 15, 15, 18, 18, 15, 16, 16, 17, 15, 19, 16, 16, 15, 15, 16, 14, 15, 15, 15, 18, 14, 20, 16, 16, 15, 15, 16, 16, 13, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 271 200 [17, 15, 16, 16, 16, 17, 15, 15, 18, 16, 17, 16, 16, 17, 16, 15, 17, 17, 16, 17, 17, 18, 16, 15, 16, 15, 15, 16, 14, 16, 16, 15, 15, 19, 16, 16, 17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 272
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 271 240 [15, 15, 14, 16, 16, 16, 15, 16, 14, 16, 15, 18, 15, 18, 15, 17, 15, 18, 15, 14, 15, 17, 16, 22, 15, 15, 17, 18, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 272
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 272 0 [17, 16, 14, 16, 14, 16, 17, 16, 15, 14, 16, 15, 16, 14, 16, 16, 16, 15, 17, 16, 18, 15, 17, 15, 16, 16, 15, 17, 17, 23, 17, 19, 15, 17, 16, 14, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 272 40 [18, 16, 16, 19, 15, 16, 16, 16, 14, 16, 16, 17, 16, 15, 16, 16, 16, 17, 15, 16, 15, 16, 17, 15, 17, 17, 16, 20, 17, 14, 17, 15, 16, 17, 15, 14, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 272 80 [15, 16, 16, 15, 15, 16, 16, 15, 15, 17, 15, 17, 20, 14, 17, 16, 19, 15, 15, 18, 15, 15, 16, 15, 17, 18, 16, 16, 16, 17, 18, 17, 15, 16, 16, 15, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 272 120 [16, 15, 17, 16, 16, 15, 16, 15, 18, 16, 16, 15, 20, 17, 17, 13, 14, 15, 16, 17, 19, 16, 16, 16, 17, 15, 15, 16, 17, 18, 19, 16, 16, 15, 15, 19, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 272 160 [15, 20, 15, 15, 17, 17, 17, 16, 16, 16, 14, 18, 19, 15, 17, 16, 18, 16, 15, 14, 15, 15, 16, 16, 16, 15, 14, 15, 15, 16, 15, 15, 14, 15, 14, 18, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 272 200 [16, 16, 15, 17, 15, 15, 17, 19, 15, 15, 17, 17, 15, 16, 19, 15, 16, 19, 16, 15, 17, 14, 18, 15, 17, 15, 17, 17, 15, 16, 16, 15, 16, 15, 15, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 273
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 272 240 [14, 15, 14, 17, 17, 15, 15, 15, 14, 15, 16, 14, 17, 15, 16, 16, 15, 15, 15, 16, 15, 17, 19, 14, 17, 14, 16, 16, 16, 18, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 273
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 273 0 [16, 17, 14, 16, 16, 14, 15, 16, 14, 17, 14, 18, 15, 15, 19, 16, 16, 17, 16, 15, 16, 15, 16, 15, 16, 16, 16, 15, 15, 15, 16, 14, 17, 16, 16, 16, 14, 16, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 273 40 [15, 15, 20, 17, 15, 15, 15, 19, 16, 15, 16, 14, 16, 14, 16, 15, 16, 18, 18, 18, 15, 16, 16, 15, 16, 15, 18, 16, 17, 19, 14, 16, 17, 15, 18, 20, 18, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 273 80 [17, 16, 18, 15, 16, 17, 17, 14, 18, 15, 15, 14, 16, 20, 15, 17, 15, 15, 16, 15, 16, 16, 17, 18, 17, 18, 15, 15, 18, 15, 15, 16, 16, 16, 17, 14, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 273 120 [17, 18, 16, 17, 15, 15, 15, 17, 15, 15, 16, 17, 17, 16, 16, 19, 16, 16, 18, 16, 16, 17, 16, 15, 15, 18, 17, 16, 16, 18, 15, 17, 16, 15, 17, 15, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 273 160 [15, 15, 15, 15, 16, 16, 17, 18, 16, 17, 14, 18, 16, 16, 16, 16, 15, 14, 16, 16, 15, 15, 15, 16, 24, 16, 15, 16, 16, 16, 15, 15, 16, 16, 19, 15, 14, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 273 200 [19, 15, 15, 14, 15, 16, 16, 15, 15, 14, 16, 15, 16, 17, 16, 17, 15, 16, 16, 18, 17, 17, 16, 14, 16, 15, 16, 18, 16, 17, 16, 16, 15, 16, 16, 17, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 274
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 273 240 [15, 14, 18, 18, 16, 15, 15, 14, 18, 13, 15, 14, 14, 16, 14, 18, 17, 17, 15, 17, 15, 16, 16, 15, 14, 19, 16, 18, 18, 15, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 274
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 274 0 [15, 15, 16, 15, 16, 16, 16, 16, 18, 15, 19, 18, 16, 16, 15, 17, 16, 14, 15, 15, 13, 16, 18, 15, 16, 15, 15, 16, 16, 16, 15, 16, 15, 16, 15, 15, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 274 40 [16, 14, 15, 17, 15, 16, 15, 15, 15, 16, 18, 18, 18, 16, 16, 16, 18, 19, 16, 16, 14, 17, 16, 15, 15, 16, 15, 15, 16, 16, 16, 15, 20, 16, 16, 17, 18, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 274 80 [16, 15, 14, 16, 15, 14, 19, 14, 15, 14, 14, 16, 15, 14, 17, 18, 15, 16, 16, 16, 15, 15, 17, 14, 15, 15, 17, 16, 17, 17, 17, 15, 16, 16, 16, 16, 17, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 274 120 [17, 14, 15, 16, 17, 15, 16, 17, 16, 16, 15, 15, 16, 17, 15, 15, 15, 17, 18, 13, 17, 15, 14, 17, 15, 15, 15, 18, 14, 16, 19, 15, 16, 15, 17, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 274 160 [18, 16, 16, 17, 15, 18, 16, 15, 16, 15, 16, 18, 15, 15, 15, 17, 16, 16, 16, 17, 15, 15, 17, 20, 18, 20, 18, 16, 16, 17, 15, 16, 14, 15, 18, 15, 17, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 274 200 [16, 17, 17, 15, 17, 17, 15, 15, 16, 16, 15, 17, 15, 14, 16, 14, 15, 17, 16, 15, 16, 16, 17, 15, 17, 15, 16, 16, 19, 15, 14, 14, 18, 16, 15, 15, 16, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 275
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 274 240 [17, 16, 17, 19, 18, 15, 16, 18, 17, 14, 17, 17, 20, 14, 15, 17, 17, 16, 16, 16, 16, 15, 15, 16, 15, 19, 16, 17, 16, 14, 16, 17, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 275
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 275 0 [20, 16, 17, 15, 17, 17, 17, 16, 16, 15, 15, 16, 16, 15, 15, 15, 17, 18, 14, 16, 16, 15, 16, 15, 17, 17, 16, 17, 15, 14, 14, 17, 14, 16, 18, 14, 16, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 275 40 [16, 15, 17, 16, 16, 19, 16, 15, 16, 19, 18, 17, 13, 17, 17, 15, 17, 16, 16, 15, 16, 17, 16, 16, 16, 16, 16, 15, 17, 15, 14, 16, 16, 16, 16, 18, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 275 80 [16, 15, 17, 18, 19, 14, 18, 15, 18, 17, 16, 15, 15, 15, 16, 17, 14, 14, 17, 17, 16, 20, 13, 16, 15, 14, 17, 15, 16, 15, 19, 16, 16, 14, 15, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 275 120 [18, 15, 19, 13, 18, 16, 16, 17, 15, 16, 16, 15, 17, 16, 17, 16, 16, 15, 16, 15, 16, 17, 16, 17, 17, 17, 17, 15, 15, 16, 16, 13, 17, 14, 15, 17, 17, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 275 160 [16, 17, 15, 15, 14, 15, 17, 16, 17, 17, 16, 17, 17, 15, 15, 15, 15, 16, 15, 17, 15, 16, 15, 16, 15, 15, 15, 16, 16, 19, 17, 16, 14, 17, 16, 17, 17, 17, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 275 200 [16, 14, 17, 15, 16, 17, 16, 16, 18, 15, 15, 17, 13, 14, 16, 16, 15, 16, 16, 16, 14, 15, 17, 15, 14, 17, 15, 16, 15, 16, 15, 16, 16, 17, 17, 15, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 276
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 275 240 [16, 17, 16, 16, 18, 15, 16, 16, 19, 16, 16, 16, 16, 15, 16, 18, 17, 17, 16, 16, 15, 17, 16, 15, 16, 16, 18, 17, 16, 18, 14, 15, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 276
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 276 0 [23, 17, 15, 15, 15, 16, 14, 14, 16, 18, 17, 16, 16, 15, 15, 15, 16, 16, 15, 15, 15, 17, 17, 15, 17, 15, 15, 17, 16, 17, 15, 15, 17, 16, 15, 15, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 276 40 [16, 15, 16, 16, 15, 16, 14, 16, 15, 16, 17, 15, 15, 15, 16, 15, 17, 16, 16, 14, 17, 16, 15, 14, 16, 15, 17, 14, 15, 14, 20, 17, 16, 15, 16, 16, 16, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 276 80 [16, 17, 13, 16, 14, 15, 18, 18, 17, 17, 16, 14, 13, 16, 16, 14, 16, 16, 15, 16, 18, 16, 15, 16, 15, 15, 18, 15, 16, 18, 17, 16, 15, 15, 14, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 276 120 [14, 18, 17, 19, 17, 17, 17, 17, 15, 16, 15, 19, 15, 17, 14, 16, 15, 19, 16, 15, 16, 15, 14, 17, 17, 14, 16, 16, 17, 15, 15, 17, 16, 15, 17, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 276 160 [16, 17, 15, 15, 17, 15, 19, 16, 15, 16, 15, 16, 17, 15, 16, 15, 16, 15, 14, 15, 15, 13, 16, 16, 15, 15, 17, 15, 15, 14, 17, 15, 17, 14, 17, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 276 200 [16, 14, 17, 15, 14, 17, 14, 16, 15, 16, 16, 17, 17, 14, 14, 16, 15, 16, 15, 15, 16, 16, 16, 16, 14, 15, 16, 17, 15, 16, 15, 16, 15, 15, 14, 14, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 277
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 276 240 [16, 16, 17, 17, 17, 16, 15, 17, 18, 17, 17, 15, 15, 17, 15, 18, 15, 14, 15, 16, 17, 15, 17, 18, 15, 14, 16, 16, 15, 14, 16, 18, 18, 19, 18, 19, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 277
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 277 0 [15, 16, 15, 18, 14, 15, 16, 14, 15, 14, 16, 15, 16, 14, 15, 15, 15, 15, 15, 16, 15, 15, 16, 16, 15, 16, 16, 17, 16, 19, 16, 15, 15, 16, 15, 17, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 277 40 [17, 15, 15, 15, 15, 14, 17, 14, 15, 19, 14, 15, 16, 20, 16, 17, 15, 15, 16, 21, 14, 18, 17, 18, 16, 15, 15, 16, 15, 15, 14, 18, 20, 19, 19, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 277 80 [16, 16, 15, 15, 14, 16, 18, 16, 17, 16, 16, 16, 15, 17, 17, 19, 16, 16, 16, 16, 18, 17, 15, 15, 17, 15, 14, 15, 15, 15, 17, 16, 14, 15, 19, 15, 19, 15, 13, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 277 120 [14, 15, 17, 17, 15, 14, 14, 16, 16, 18, 16, 14, 15, 16, 20, 14, 16, 17, 15, 16, 16, 14, 15, 16, 16, 16, 16, 17, 16, 15, 19, 17, 15, 15, 16, 18, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 277 160 [19, 16, 21, 17, 16, 17, 15, 18, 15, 15, 16, 16, 16, 15, 15, 15, 14, 17, 15, 14, 15, 14, 16, 14, 15, 15, 15, 15, 15, 15, 16, 14, 15, 17, 15, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 277 200 [17, 17, 15, 15, 16, 15, 16, 17, 15, 16, 18, 17, 15, 16, 16, 16, 16, 16, 16, 15, 15, 17, 16, 23, 16, 15, 16, 17, 14, 15, 19, 14, 17, 17, 16, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 278
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 277 240 [16, 17, 14, 16, 15, 16, 16, 15, 13, 17, 16, 16, 15, 15, 15, 18, 17, 15, 15, 16, 18, 16, 17, 15, 15, 15, 15, 14, 14, 16, 15, 17, 17, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 278
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 278 0 [17, 14, 14, 16, 16, 17, 15, 17, 15, 14, 15, 15, 14, 16, 17, 16, 17, 17, 15, 15, 16, 16, 16, 16, 14, 16, 19, 15, 15, 16, 15, 15, 16, 17, 14, 16, 16, 18, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 278 40 [21, 17, 15, 16, 17, 16, 14, 16, 18, 18, 15, 16, 16, 17, 16, 16, 18, 14, 14, 18, 16, 16, 15, 17, 14, 17, 15, 15, 22, 14, 15, 15, 15, 16, 16, 14, 18, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 278 80 [15, 16, 17, 17, 17, 15, 15, 15, 15, 15, 17, 18, 17, 16, 16, 14, 17, 17, 15, 17, 16, 16, 16, 16, 14, 16, 16, 15, 16, 18, 16, 15, 18, 14, 14, 16, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 278 120 [14, 16, 17, 17, 15, 17, 16, 16, 16, 17, 16, 15, 16, 17, 17, 16, 15, 17, 16, 16, 16, 15, 15, 17, 16, 16, 16, 16, 17, 18, 15, 16, 16, 15, 16, 17, 14, 19, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 278 160 [18, 16, 16, 17, 15, 15, 18, 15, 15, 16, 16, 14, 15, 16, 14, 15, 18, 17, 17, 17, 17, 16, 17, 15, 14, 14, 17, 15, 19, 16, 16, 15, 16, 18, 16, 16, 18, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 278 200 [16, 14, 16, 17, 17, 16, 16, 14, 18, 18, 17, 15, 18, 17, 16, 15, 16, 15, 16, 15, 16, 19, 17, 15, 18, 18, 14, 18, 16, 16, 15, 15, 16, 16, 16, 15, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 279
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 278 240 [15, 15, 14, 14, 15, 16, 15, 16, 14, 15, 15, 15, 15, 20, 16, 15, 15, 23, 16, 15, 14, 15, 14, 16, 16, 17, 17, 17, 18, 16, 15, 14, 15, 17, 18, 16, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 279
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 279 0 [17, 15, 14, 15, 18, 15, 18, 20, 16, 17, 16, 18, 15, 15, 15, 14, 14, 16, 15, 15, 16, 15, 15, 16, 17, 15, 14, 15, 16, 17, 17, 16, 15, 17, 16, 17, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 279 40 [16, 16, 19, 14, 17, 16, 15, 17, 16, 15, 17, 16, 16, 16, 15, 15, 17, 18, 16, 15, 20, 15, 15, 16, 16, 18, 15, 19, 15, 15, 14, 16, 16, 15, 16, 14, 15, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 279 80 [16, 16, 16, 16, 14, 18, 15, 14, 16, 15, 16, 15, 15, 15, 17, 16, 13, 16, 16, 15, 17, 16, 15, 15, 14, 16, 16, 15, 15, 17, 17, 16, 15, 16, 14, 15, 17, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 279 120 [15, 16, 14, 16, 15, 17, 18, 15, 16, 14, 14, 16, 17, 15, 15, 15, 17, 15, 17, 16, 16, 15, 15, 15, 16, 15, 15, 15, 14, 15, 16, 16, 14, 14, 15, 15, 17, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 279 160 [16, 14, 17, 15, 17, 18, 16, 15, 17, 16, 17, 15, 15, 15, 15, 15, 15, 17, 15, 19, 15, 19, 15, 15, 16, 17, 16, 16, 15, 20, 16, 16, 15, 18, 21, 13, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 279 200 [16, 14, 15, 14, 15, 15, 15, 19, 13, 14, 15, 17, 16, 13, 15, 16, 17, 17, 14, 15, 16, 17, 17, 16, 14, 17, 15, 16, 17, 17, 15, 15, 16, 15, 19, 14, 15, 15, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 279 240 [15, 14, 19, 15, 14, 17, 15, 18, 15, 16, 18, 17, 16, 17, 17, 15, 17, 14, 17, 15, 15, 16, 15, 15, 15, 17, 17, 15, 17, 15, 13, 16, 16, 16, 14, 14, 16, 23, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 280
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 280 0 [17, 16, 17, 15, 15, 15, 16, 16, 15, 16, 16, 15, 18, 16, 15, 15, 18, 16, 16, 17, 16, 19, 16, 15, 14, 16, 15, 14, 16, 16, 16, 17, 14, 17, 16, 19, 15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 280 40 [16, 13, 15, 17, 15, 15, 16, 13, 14, 16, 15, 15, 17, 16, 15, 16, 18, 16, 15, 16, 16, 17, 17, 17, 15, 14, 19, 14, 16, 17, 16, 18, 14, 16, 18, 15, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 280 80 [15, 16, 17, 16, 14, 16, 16, 14, 15, 16, 15, 15, 15, 18, 15, 15, 17, 17, 15, 14, 16, 16, 17, 15, 15, 15, 20, 14, 14, 17, 15, 18, 17, 16, 15, 16, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 280 120 [17, 16, 16, 16, 17, 15, 15, 15, 16, 15, 16, 15, 17, 16, 17, 19, 14, 16, 15, 15, 17, 14, 16, 18, 17, 15, 15, 14, 16, 15, 15, 17, 15, 15, 18, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 280 160 [15, 17, 16, 18, 15, 15, 18, 17, 15, 14, 18, 17, 15, 16, 17, 16, 15, 17, 17, 16, 15, 15, 19, 18, 16, 17, 16, 16, 16, 16, 15, 17, 18, 16, 15, 17, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 280 200 [16, 15, 15, 15, 16, 17, 14, 15, 14, 16, 17, 16, 16, 16, 16, 15, 16, 16, 15, 17, 14, 14, 15, 15, 16, 16, 15, 17, 17, 15, 16, 15, 15, 16, 16, 18, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 280 240 [17, 17, 20, 18, 16, 16, 19, 15, 17, 16, 19, 15, 15, 17, 15, 15, 16, 16, 15, 14, 17, 15, 16, 14, 16, 15, 17, 15, 14, 14, 17, 15, 16, 15, 15, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 281
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 280 280 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 281
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 281 0 [14, 16, 15, 17, 14, 17, 15, 16, 15, 16, 16, 16, 15, 16, 17, 15, 16, 16, 17, 17, 16, 17, 17, 23, 15, 14, 18, 18, 16, 15, 16, 17, 15, 15, 15, 16, 16, 15, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 281 40 [16, 18, 18, 17, 15, 15, 14, 14, 16, 16, 17, 18, 15, 15, 15, 15, 16, 15, 17, 17, 17, 17, 16, 15, 16, 14, 17, 15, 15, 15, 15, 15, 17, 15, 15, 14, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 281 80 [15, 16, 15, 14, 16, 18, 15, 17, 16, 17, 17, 15, 17, 15, 16, 15, 17, 14, 15, 15, 16, 14, 16, 15, 15, 14, 14, 16, 15, 15, 18, 16, 16, 16, 16, 17, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 281 120 [16, 15, 14, 18, 16, 18, 15, 15, 15, 17, 16, 15, 15, 16, 15, 15, 14, 14, 16, 17, 17, 15, 16, 15, 15, 18, 14, 15, 17, 17, 15, 16, 16, 16, 16, 19, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 281 160 [18, 14, 15, 16, 15, 16, 16, 17, 17, 15, 18, 15, 15, 17, 16, 15, 18, 17, 18, 15, 18, 16, 15, 15, 16, 16, 16, 17, 15, 15, 16, 15, 15, 18, 16, 17, 18, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 281 200 [17, 17, 16, 17, 15, 15, 15, 16, 16, 15, 16, 22, 19, 15, 15, 16, 17, 16, 15, 14, 15, 15, 17, 16, 17, 15, 18, 15, 16, 22, 17, 15, 15, 18, 15, 15, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 281 240 [14, 16, 17, 17, 18, 15, 15, 16, 14, 17, 15, 14, 15, 18, 15, 17, 15, 15, 18, 14, 18, 16, 18, 17, 17, 16, 17, 15, 16, 13, 15, 17, 15, 15, 18, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 282
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 281 280 [15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 282
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 282 0 [21, 14, 14, 16, 16, 14, 16, 17, 15, 16, 14, 15, 17, 18, 16, 16, 16, 14, 17, 14, 14, 16, 17, 19, 16, 15, 15, 19, 14, 18, 15, 15, 16, 15, 16, 14, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 282 40 [17, 15, 16, 16, 16, 15, 14, 15, 15, 17, 16, 16, 16, 14, 18, 16, 16, 16, 14, 15, 16, 17, 14, 14, 14, 16, 17, 16, 15, 16, 16, 14, 15, 16, 17, 15, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 282 80 [15, 16, 16, 16, 15, 16, 15, 15, 18, 16, 16, 20, 17, 15, 15, 19, 14, 15, 16, 17, 17, 16, 16, 21, 16, 15, 15, 16, 17, 14, 15, 16, 15, 17, 15, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 282 120 [16, 15, 18, 17, 16, 16, 15, 17, 18, 15, 16, 15, 14, 15, 17, 17, 16, 14, 16, 15, 16, 17, 15, 15, 20, 15, 18, 19, 14, 17, 15, 16, 17, 16, 18, 17, 18, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 282 160 [16, 18, 16, 17, 16, 16, 15, 17, 14, 17, 15, 17, 15, 14, 16, 15, 17, 18, 16, 16, 16, 13, 15, 15, 14, 16, 16, 15, 16, 15, 16, 14, 19, 15, 14, 16, 14, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 282 200 [16, 14, 17, 17, 15, 18, 16, 16, 15, 15, 17, 15, 15, 16, 16, 17, 16, 16, 16, 14, 16, 17, 17, 15, 16, 15, 16, 19, 15, 17, 16, 15, 17, 15, 17, 15, 17, 14, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 282 240 [17, 15, 15, 15, 15, 16, 15, 14, 17, 15, 16, 14, 16, 16, 18, 17, 16, 16, 16, 14, 15, 15, 16, 15, 16, 15, 16, 15, 15, 15, 16, 16, 15, 16, 16, 19, 16, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 283
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 282 280 [13, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 283
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 283 0 [17, 17, 15, 15, 16, 16, 15, 15, 14, 15, 15, 16, 16, 15, 16, 16, 16, 14, 14, 16, 16, 15, 14, 18, 17, 16, 15, 18, 15, 18, 15, 18, 15, 17, 16, 16, 18, 14, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 283 40 [16, 16, 16, 15, 16, 16, 18, 17, 17, 17, 16, 16, 16, 16, 20, 15, 16, 16, 16, 17, 18, 15, 18, 16, 15, 17, 15, 14, 18, 16, 14, 15, 20, 18, 18, 16, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 283 80 [16, 15, 16, 15, 18, 14, 16, 16, 18, 15, 16, 17, 19, 19, 15, 16, 16, 17, 16, 16, 14, 15, 17, 15, 16, 14, 16, 16, 17, 15, 16, 15, 17, 16, 16, 16, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 283 120 [14, 16, 14, 17, 15, 17, 18, 15, 13, 17, 15, 14, 17, 17, 14, 15, 14, 15, 15, 15, 16, 16, 16, 17, 15, 16, 14, 16, 16, 18, 15, 16, 15, 16, 17, 17, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 283 160 [15, 15, 16, 18, 14, 14, 14, 16, 19, 17, 15, 16, 16, 14, 15, 15, 17, 17, 14, 15, 14, 17, 17, 20, 17, 15, 14, 14, 14, 16, 16, 15, 14, 15, 17, 15, 17, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 283 200 [19, 16, 17, 19, 16, 14, 15, 14, 15, 16, 15, 15, 17, 17, 16, 17, 16, 15, 16, 16, 16, 17, 15, 17, 16, 17, 14, 14, 16, 15, 14, 15, 16, 17, 18, 15, 15, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 283 240 [15, 16, 14, 15, 15, 16, 15, 15, 17, 15, 17, 15, 15, 14, 15, 16, 17, 15, 14, 15, 19, 18, 14, 15, 16, 14, 16, 16, 16, 17, 15, 16, 16, 16, 15, 15, 16, 21, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 284
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 283 280 [17, 15, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
