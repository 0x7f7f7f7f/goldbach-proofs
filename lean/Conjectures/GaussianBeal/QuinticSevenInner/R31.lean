import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL31 : List Nat := [510, 511, 512, 513, 514, 515, 516, 517, 518]

set_option maxHeartbeats 0 in
theorem rowsOK31 : ∀ t ∈ rowsL31, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 510
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 0 [16, 20, 16, 14, 16, 15, 14, 16, 17, 17, 15, 16, 16, 14, 16, 15, 15, 15, 16, 15, 18, 15, 18, 16, 15, 15, 16, 17, 17, 18, 16, 16, 16, 18, 16, 17, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 40 [15, 16, 18, 15, 16, 16, 16, 15, 14, 15, 16, 19, 15, 15, 17, 15, 14, 16, 16, 15, 15, 16, 15, 15, 13, 15, 16, 15, 15, 15, 14, 14, 17, 17, 16, 14, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 80 [15, 16, 15, 15, 16, 18, 15, 15, 17, 17, 16, 16, 17, 17, 15, 19, 16, 15, 15, 20, 16, 14, 18, 15, 15, 15, 16, 15, 19, 15, 17, 16, 13, 15, 16, 17, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 120 [15, 16, 20, 16, 15, 15, 15, 15, 15, 16, 16, 17, 17, 15, 16, 16, 16, 17, 17, 15, 14, 16, 15, 14, 15, 17, 17, 16, 15, 16, 16, 16, 17, 17, 16, 15, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 160 [16, 16, 15, 16, 15, 14, 16, 15, 15, 15, 15, 16, 18, 16, 15, 14, 16, 15, 15, 14, 15, 15, 19, 16, 16, 16, 15, 16, 17, 16, 16, 16, 15, 15, 17, 15, 14, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 200 [15, 16, 14, 16, 15, 14, 18, 15, 17, 15, 15, 15, 15, 18, 18, 17, 15, 15, 16, 20, 15, 16, 17, 16, 15, 16, 13, 19, 18, 16, 15, 15, 15, 17, 14, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 240 [15, 14, 19, 16, 15, 19, 17, 18, 16, 15, 16, 16, 16, 15, 15, 16, 15, 17, 13, 15, 15, 15, 16, 16, 16, 15, 18, 18, 16, 16, 15, 16, 14, 17, 19, 15, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 280 [18, 17, 17, 16, 14, 16, 17, 15, 15, 16, 17, 16, 17, 15, 17, 16, 15, 14, 16, 15, 17, 18, 15, 15, 16, 16, 16, 17, 16, 15, 15, 14, 15, 16, 13, 15, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 320 [16, 16, 15, 16, 16, 17, 15, 14, 16, 16, 14, 18, 18, 14, 17, 19, 17, 16, 16, 21, 15, 16, 16, 17, 15, 15, 15, 15, 16, 17, 16, 17, 16, 18, 15, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 360 [14, 16, 16, 17, 18, 16, 15, 16, 14, 14, 15, 17, 15, 15, 16, 15, 16, 15, 15, 16, 15, 16, 17, 17, 16, 14, 18, 15, 15, 15, 16, 17, 15, 17, 16, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 400 [14, 17, 15, 15, 18, 16, 17, 16, 16, 15, 15, 16, 16, 14, 17, 15, 16, 14, 14, 15, 17, 15, 17, 18, 16, 15, 16, 16, 16, 14, 16, 17, 15, 15, 17, 14, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 510 440 [17, 15, 16, 17, 16, 14, 15, 15, 19, 17, 15, 14, 17, 15, 16, 15, 16, 16, 19, 15, 16, 16, 15, 15, 16, 17, 14, 15, 15, 14, 14, 16, 16, 16, 17, 15, 16, 15, 18, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 511
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 510 480 [16, 15, 15, 17, 15, 14, 15, 17, 15, 15, 17, 17, 16, 14, 14, 16, 17, 15, 13, 20, 14, 15, 16, 15, 16, 14, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 511
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 0 [16, 15, 15, 15, 17, 17, 16, 16, 16, 16, 14, 17, 17, 15, 17, 18, 17, 15, 16, 16, 16, 16, 18, 17, 14, 16, 15, 19, 17, 16, 16, 18, 15, 15, 20, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 40 [15, 15, 15, 16, 14, 15, 15, 16, 14, 16, 15, 16, 18, 13, 18, 15, 16, 16, 14, 15, 15, 16, 15, 14, 15, 16, 17, 17, 16, 14, 17, 14, 15, 17, 17, 16, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 80 [15, 17, 17, 17, 17, 16, 15, 16, 18, 16, 16, 16, 16, 16, 14, 16, 14, 14, 15, 16, 16, 17, 15, 18, 16, 14, 14, 14, 15, 15, 18, 16, 15, 15, 15, 14, 15, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 120 [14, 15, 16, 17, 18, 15, 15, 15, 17, 14, 15, 17, 15, 14, 16, 14, 16, 17, 16, 16, 15, 16, 17, 16, 16, 15, 16, 15, 17, 16, 15, 17, 16, 15, 15, 14, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 160 [17, 16, 15, 15, 16, 15, 15, 15, 15, 16, 15, 16, 15, 15, 16, 17, 14, 17, 15, 16, 16, 18, 15, 16, 15, 15, 16, 15, 15, 16, 15, 16, 18, 14, 15, 16, 15, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 200 [15, 16, 15, 15, 17, 17, 17, 17, 16, 16, 15, 16, 16, 21, 17, 16, 15, 16, 15, 17, 16, 17, 17, 16, 16, 15, 16, 20, 19, 15, 18, 17, 16, 19, 15, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 240 [16, 18, 14, 15, 17, 14, 16, 15, 15, 15, 19, 14, 15, 16, 16, 15, 17, 15, 16, 15, 17, 16, 17, 14, 15, 15, 15, 17, 16, 13, 14, 17, 18, 16, 16, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 280 [16, 17, 15, 16, 16, 15, 14, 17, 17, 17, 18, 15, 16, 17, 18, 16, 16, 14, 15, 16, 16, 18, 16, 14, 15, 15, 17, 14, 17, 16, 15, 16, 18, 15, 17, 15, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 320 [20, 15, 14, 15, 16, 19, 19, 16, 16, 17, 16, 14, 18, 14, 15, 18, 15, 14, 15, 17, 14, 14, 16, 15, 16, 17, 14, 14, 16, 17, 18, 14, 16, 15, 17, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 360 [16, 17, 17, 15, 15, 16, 16, 15, 14, 14, 16, 15, 15, 15, 15, 17, 16, 15, 15, 13, 16, 15, 16, 14, 15, 15, 16, 16, 17, 17, 18, 13, 15, 16, 15, 17, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 400 [17, 17, 14, 16, 18, 16, 16, 16, 16, 16, 15, 16, 17, 17, 14, 17, 15, 15, 19, 15, 14, 16, 17, 15, 16, 16, 15, 18, 16, 14, 16, 16, 16, 16, 15, 15, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 511 440 [15, 16, 15, 15, 14, 15, 19, 18, 15, 15, 18, 16, 14, 14, 19, 15, 16, 15, 16, 17, 14, 16, 16, 17, 16, 17, 16, 15, 15, 16, 18, 17, 15, 16, 16, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 512
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 511 480 [15, 14, 16, 16, 16, 15, 19, 16, 17, 14, 14, 15, 19, 14, 19, 14, 15, 16, 16, 14, 16, 15, 20, 15, 15, 15, 15, 16, 18, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 512
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 41
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 1 [19, 16, 16, 14, 16, 16, 18, 15, 16, 14, 17, 16, 15, 14, 17, 16, 15, 17, 18, 17, 15, 17, 16, 18, 15, 16, 17, 17, 17, 14, 14, 15, 15, 15, 17, 15, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 81
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 41 [15, 17, 16, 18, 15, 15, 16, 14, 15, 18, 17, 15, 15, 14, 18, 20, 15, 16, 16, 17, 14, 19, 15, 16, 16, 17, 15, 15, 16, 15, 17, 15, 18, 17, 16, 17, 18, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 121
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 81 [15, 14, 16, 15, 18, 15, 16, 16, 15, 15, 14, 16, 16, 17, 16, 20, 14, 14, 15, 17, 16, 18, 16, 15, 15, 15, 15, 15, 15, 15, 17, 18, 15, 14, 17, 17, 18, 14, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 161
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 121 [16, 15, 16, 16, 16, 15, 16, 16, 14, 15, 15, 16, 16, 17, 15, 18, 15, 17, 16, 18, 16, 16, 15, 17, 17, 17, 14, 15, 15, 16, 16, 15, 15, 19, 16, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 201
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 161 [15, 15, 19, 15, 15, 15, 17, 14, 14, 16, 15, 18, 16, 15, 15, 17, 15, 19, 14, 17, 16, 17, 15, 16, 18, 16, 15, 16, 15, 16, 15, 16, 15, 16, 18, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 241
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 201 [21, 16, 17, 16, 15, 16, 16, 15, 15, 15, 17, 16, 15, 16, 15, 18, 16, 16, 16, 15, 16, 15, 16, 15, 15, 16, 16, 17, 18, 16, 14, 16, 16, 15, 15, 15, 16, 17, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 281
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 241 [17, 16, 17, 16, 19, 15, 16, 15, 16, 16, 15, 15, 15, 15, 17, 16, 15, 16, 17, 16, 15, 16, 15, 17, 16, 17, 16, 14, 15, 14, 15, 15, 16, 15, 14, 17, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 321
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 281 [16, 17, 15, 15, 18, 15, 16, 17, 16, 18, 17, 14, 16, 17, 17, 15, 16, 17, 16, 16, 15, 14, 16, 16, 14, 18, 16, 16, 14, 17, 18, 14, 17, 16, 16, 18, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h321 : y < 361
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 321 [18, 17, 17, 15, 15, 15, 19, 15, 19, 15, 16, 14, 16, 16, 14, 14, 15, 16, 15, 16, 16, 15, 15, 15, 18, 19, 15, 19, 18, 15, 14, 16, 15, 16, 17, 16, 17, 17, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h361 : y < 401
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 361 [16, 14, 16, 16, 15, 14, 16, 16, 16, 14, 16, 16, 17, 15, 17, 17, 17, 17, 15, 17, 15, 16, 15, 16, 14, 15, 15, 15, 15, 18, 14, 16, 16, 18, 16, 15, 16, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h401 : y < 441
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 401 [16, 15, 15, 16, 16, 15, 18, 16, 14, 15, 16, 16, 15, 17, 17, 18, 19, 14, 15, 15, 15, 17, 15, 18, 17, 16, 18, 16, 15, 15, 14, 17, 15, 16, 16, 17, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h441 : y < 481
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 512 441 [15, 17, 15, 14, 16, 15, 18, 15, 15, 16, 16, 14, 17, 15, 16, 15, 17, 16, 17, 15, 14, 19, 15, 15, 17, 15, 17, 17, 15, 16, 15, 16, 15, 15, 15, 16, 17, 18, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h481 : y < 512
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 512 481 [15, 16, 18, 16, 14, 16, 16, 15, 15, 15, 15, 15, 16, 15, 16, 17, 18, 16, 16, 15, 17, 14, 14, 16, 18, 15, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 512 * 512 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 513
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 0 [17, 22, 15, 16, 15, 15, 15, 15, 16, 17, 16, 14, 15, 15, 16, 14, 17, 17, 15, 15, 16, 18, 18, 15, 14, 16, 16, 16, 17, 22, 16, 14, 16, 15, 17, 15, 14, 19, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 40 [15, 17, 15, 16, 18, 17, 15, 15, 15, 15, 17, 15, 15, 16, 17, 18, 17, 14, 16, 17, 16, 19, 15, 17, 18, 16, 17, 15, 17, 18, 18, 16, 17, 17, 18, 15, 15, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 80 [15, 18, 16, 15, 15, 14, 16, 17, 15, 16, 15, 17, 15, 17, 15, 14, 14, 15, 15, 14, 17, 18, 14, 17, 18, 17, 15, 16, 14, 15, 15, 17, 15, 18, 15, 17, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 120 [15, 16, 17, 16, 17, 16, 16, 16, 16, 15, 16, 18, 18, 15, 16, 16, 15, 15, 17, 17, 16, 16, 14, 16, 15, 15, 14, 15, 14, 17, 16, 16, 14, 15, 16, 15, 20, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 160 [14, 16, 15, 15, 14, 16, 15, 19, 15, 14, 15, 15, 14, 17, 16, 15, 16, 17, 16, 16, 16, 16, 17, 17, 15, 17, 16, 16, 17, 15, 15, 16, 16, 17, 15, 15, 18, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 200 [16, 15, 16, 17, 18, 15, 16, 15, 16, 14, 15, 15, 18, 16, 16, 15, 17, 15, 16, 15, 14, 14, 19, 15, 17, 16, 15, 14, 15, 15, 15, 16, 14, 18, 20, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 240 [16, 14, 16, 16, 16, 16, 16, 16, 14, 15, 17, 16, 18, 17, 17, 14, 18, 15, 13, 18, 17, 15, 14, 16, 15, 16, 20, 13, 15, 16, 17, 19, 16, 16, 15, 16, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 280 [16, 14, 15, 17, 18, 16, 16, 18, 16, 16, 19, 15, 17, 17, 15, 15, 17, 18, 17, 18, 15, 16, 17, 16, 15, 16, 16, 15, 16, 17, 16, 15, 16, 15, 18, 17, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 320 [17, 18, 15, 16, 15, 15, 15, 16, 16, 16, 17, 14, 15, 16, 16, 17, 17, 16, 16, 15, 13, 15, 15, 14, 15, 16, 15, 14, 14, 16, 17, 16, 15, 17, 15, 14, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 360 [17, 16, 16, 15, 15, 16, 19, 16, 16, 15, 14, 15, 16, 17, 19, 15, 17, 15, 18, 16, 16, 15, 14, 16, 17, 17, 16, 16, 16, 15, 15, 16, 15, 15, 18, 20, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 400 [17, 17, 14, 13, 15, 15, 15, 16, 18, 15, 16, 16, 16, 15, 15, 15, 15, 17, 18, 18, 16, 18, 17, 15, 16, 15, 16, 18, 17, 16, 15, 17, 15, 16, 16, 19, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 513 440 [16, 16, 15, 17, 17, 16, 15, 15, 15, 14, 13, 14, 18, 17, 15, 15, 16, 16, 17, 15, 16, 16, 14, 14, 15, 13, 16, 15, 16, 14, 15, 15, 17, 16, 15, 18, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 511
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 513 480 [14, 18, 15, 17, 16, 16, 17, 16, 21, 16, 16, 14, 14, 16, 16, 16, 14, 18, 14, 15, 16, 16, 15, 15, 17, 16, 17, 14, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 511 * 511 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 514
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 0 [14, 16, 17, 14, 15, 15, 15, 15, 16, 17, 16, 16, 17, 16, 14, 15, 16, 16, 17, 18, 16, 16, 16, 15, 16, 15, 15, 15, 17, 15, 14, 15, 16, 16, 15, 16, 19, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 40 [16, 16, 15, 15, 18, 15, 16, 14, 17, 15, 15, 19, 15, 16, 16, 15, 16, 19, 14, 15, 15, 16, 15, 15, 15, 16, 16, 18, 13, 16, 17, 17, 16, 16, 15, 18, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 80 [16, 15, 16, 16, 14, 17, 14, 14, 16, 18, 17, 15, 15, 16, 16, 15, 16, 15, 16, 14, 16, 15, 15, 19, 16, 17, 16, 16, 17, 16, 19, 17, 16, 19, 15, 15, 16, 15, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 120 [15, 16, 15, 16, 16, 14, 17, 16, 18, 16, 17, 15, 16, 15, 14, 16, 15, 15, 16, 16, 15, 17, 16, 16, 15, 16, 16, 15, 14, 16, 16, 15, 14, 17, 17, 16, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 160 [15, 15, 16, 15, 16, 14, 15, 16, 18, 17, 15, 17, 15, 16, 15, 15, 15, 17, 17, 15, 18, 15, 17, 16, 17, 16, 14, 17, 16, 16, 15, 17, 15, 16, 16, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 200 [17, 17, 16, 18, 16, 17, 14, 15, 17, 15, 15, 17, 17, 16, 16, 14, 17, 18, 14, 17, 14, 14, 15, 16, 16, 15, 15, 16, 16, 15, 16, 15, 16, 16, 19, 15, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 240 [15, 15, 17, 17, 15, 16, 16, 15, 19, 16, 16, 15, 14, 17, 16, 16, 15, 15, 16, 16, 15, 15, 15, 16, 16, 15, 18, 16, 16, 14, 15, 18, 16, 16, 16, 14, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 280 [15, 15, 14, 15, 15, 15, 16, 15, 17, 16, 15, 16, 16, 17, 16, 16, 15, 15, 15, 19, 16, 17, 14, 17, 16, 14, 17, 16, 14, 16, 16, 16, 16, 14, 16, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 320 [17, 15, 17, 17, 16, 16, 17, 15, 14, 15, 14, 17, 15, 16, 15, 14, 16, 15, 16, 18, 14, 15, 16, 15, 15, 15, 15, 17, 15, 16, 15, 16, 16, 16, 17, 16, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 360 [16, 16, 15, 15, 16, 17, 15, 16, 16, 14, 16, 16, 18, 15, 15, 15, 16, 16, 16, 16, 14, 15, 16, 16, 15, 16, 14, 16, 17, 15, 18, 14, 15, 15, 17, 15, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 400 [16, 16, 16, 16, 16, 15, 16, 15, 19, 15, 18, 15, 16, 19, 16, 15, 16, 19, 16, 15, 16, 15, 16, 16, 14, 16, 15, 19, 16, 16, 15, 18, 15, 17, 14, 14, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 514 440 [15, 16, 13, 15, 15, 14, 16, 15, 15, 17, 16, 15, 15, 15, 16, 16, 16, 15, 14, 15, 15, 16, 14, 14, 15, 17, 14, 16, 15, 17, 15, 18, 16, 14, 15, 16, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 510
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 514 480 [15, 15, 20, 18, 15, 14, 16, 14, 17, 15, 15, 15, 17, 15, 16, 15, 16, 15, 15, 16, 15, 15, 17, 19, 15, 15, 14, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 510 * 510 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 515
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 0 [17, 17, 16, 15, 17, 16, 21, 16, 14, 17, 16, 15, 16, 16, 15, 16, 16, 17, 14, 17, 18, 16, 16, 17, 16, 15, 16, 15, 16, 17, 16, 16, 15, 17, 13, 16, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 40 [16, 15, 16, 16, 17, 15, 16, 15, 15, 14, 15, 15, 15, 15, 16, 16, 15, 16, 16, 16, 14, 14, 16, 18, 14, 16, 18, 16, 18, 15, 14, 20, 17, 15, 18, 15, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 80 [16, 17, 16, 17, 16, 19, 17, 18, 17, 17, 15, 17, 16, 16, 18, 16, 15, 17, 15, 16, 16, 16, 13, 16, 15, 17, 15, 16, 16, 17, 15, 18, 16, 15, 15, 16, 15, 18, 13, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 120 [16, 15, 20, 15, 15, 14, 15, 15, 17, 16, 14, 16, 16, 16, 16, 15, 15, 16, 14, 16, 15, 15, 15, 21, 15, 16, 15, 15, 14, 16, 16, 17, 15, 17, 18, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 160 [18, 22, 15, 16, 14, 14, 18, 16, 16, 15, 15, 15, 16, 15, 14, 15, 15, 17, 17, 14, 21, 14, 17, 16, 15, 16, 15, 16, 17, 15, 16, 15, 15, 15, 16, 14, 16, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 200 [16, 15, 16, 17, 16, 17, 17, 15, 16, 15, 15, 16, 16, 16, 19, 17, 15, 16, 17, 18, 14, 18, 17, 15, 16, 14, 15, 18, 15, 15, 15, 16, 14, 17, 15, 14, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 240 [15, 16, 15, 20, 15, 15, 15, 19, 15, 16, 15, 16, 16, 14, 17, 17, 15, 15, 14, 16, 17, 18, 14, 16, 16, 17, 18, 19, 16, 18, 15, 14, 15, 15, 17, 16, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 280 [15, 16, 15, 16, 15, 20, 16, 17, 16, 17, 17, 16, 15, 17, 16, 16, 15, 17, 15, 16, 17, 16, 15, 14, 18, 15, 15, 14, 17, 14, 16, 14, 16, 14, 14, 16, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 320 [17, 16, 17, 15, 16, 20, 21, 17, 20, 17, 14, 15, 14, 16, 15, 16, 17, 18, 16, 15, 18, 16, 15, 17, 18, 18, 17, 15, 19, 17, 17, 14, 14, 17, 15, 17, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 360 [17, 17, 17, 15, 14, 16, 15, 17, 14, 16, 15, 16, 16, 16, 14, 14, 15, 17, 16, 18, 16, 16, 16, 18, 14, 16, 16, 16, 17, 16, 15, 18, 16, 16, 15, 17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 400 [13, 15, 15, 14, 17, 16, 17, 15, 17, 15, 18, 16, 15, 15, 15, 16, 15, 16, 16, 15, 14, 16, 16, 17, 14, 14, 19, 14, 16, 15, 14, 14, 17, 16, 16, 14, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 515 440 [18, 15, 15, 16, 17, 15, 17, 17, 18, 16, 16, 15, 14, 16, 16, 16, 18, 15, 16, 18, 16, 16, 16, 15, 15, 15, 16, 16, 14, 14, 16, 17, 16, 15, 16, 16, 15, 19, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 509
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 515 480 [14, 18, 16, 16, 15, 14, 14, 15, 18, 16, 16, 16, 16, 16, 18, 17, 15, 16, 16, 15, 15, 15, 15, 14, 18, 18, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 509 * 509 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 516
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 0 [15, 15, 15, 15, 15, 16, 16, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 15, 16, 15, 16, 18, 18, 15, 16, 17, 17, 15, 16, 14, 15, 16, 15, 16, 15, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 40 [15, 16, 15, 16, 16, 21, 17, 15, 14, 16, 18, 17, 16, 14, 17, 17, 17, 13, 15, 15, 15, 16, 16, 14, 15, 16, 15, 15, 18, 15, 18, 20, 15, 16, 15, 15, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 80 [15, 15, 15, 15, 15, 16, 17, 16, 15, 19, 16, 18, 16, 18, 17, 16, 18, 17, 16, 14, 17, 16, 16, 16, 16, 15, 16, 16, 13, 16, 16, 19, 15, 15, 15, 18, 16, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 120 [16, 15, 15, 14, 14, 16, 14, 15, 15, 15, 14, 16, 15, 14, 16, 15, 20, 17, 16, 15, 17, 14, 16, 16, 16, 14, 16, 17, 15, 16, 23, 16, 16, 14, 16, 17, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 160 [15, 17, 15, 18, 15, 16, 14, 16, 14, 17, 17, 18, 15, 16, 16, 18, 15, 16, 14, 15, 14, 16, 18, 15, 16, 16, 15, 14, 16, 15, 15, 16, 16, 14, 15, 17, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 200 [15, 20, 14, 16, 15, 16, 14, 16, 16, 16, 17, 16, 16, 15, 15, 17, 17, 15, 17, 15, 14, 14, 15, 17, 16, 15, 16, 15, 19, 16, 15, 14, 15, 16, 18, 15, 14, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 240 [16, 15, 16, 17, 16, 15, 16, 17, 14, 16, 16, 16, 16, 19, 16, 19, 16, 14, 17, 17, 15, 16, 18, 15, 15, 19, 16, 15, 17, 15, 17, 16, 16, 15, 16, 16, 19, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 280 [16, 16, 15, 15, 17, 17, 16, 18, 18, 15, 16, 14, 14, 16, 16, 15, 16, 16, 16, 19, 17, 15, 15, 15, 15, 16, 14, 15, 17, 18, 15, 16, 17, 17, 15, 16, 15, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 320 [15, 17, 15, 16, 15, 17, 16, 15, 14, 16, 16, 18, 16, 16, 15, 15, 17, 17, 17, 15, 19, 17, 17, 18, 16, 15, 15, 18, 16, 15, 18, 16, 15, 14, 21, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 360 [17, 17, 15, 16, 16, 13, 16, 14, 15, 16, 15, 15, 16, 18, 15, 15, 15, 16, 16, 17, 14, 15, 15, 15, 16, 16, 15, 16, 17, 14, 18, 18, 17, 17, 17, 15, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 400 [15, 16, 16, 19, 16, 19, 15, 16, 18, 19, 16, 16, 15, 15, 15, 17, 15, 16, 16, 14, 16, 20, 15, 15, 16, 15, 14, 16, 16, 15, 16, 14, 15, 16, 16, 15, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 516 440 [16, 16, 15, 16, 16, 15, 14, 16, 15, 16, 17, 17, 16, 17, 15, 19, 16, 20, 16, 15, 16, 15, 15, 17, 14, 16, 15, 17, 17, 14, 15, 17, 19, 16, 15, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 508
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 516 480 [16, 18, 17, 16, 15, 17, 15, 18, 16, 17, 15, 15, 15, 16, 19, 15, 14, 17, 14, 15, 16, 14, 15, 16, 16, 16, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 508 * 508 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 517
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 0 [15, 16, 14, 15, 18, 16, 17, 20, 16, 15, 14, 17, 15, 14, 18, 16, 17, 16, 16, 16, 14, 16, 15, 18, 16, 15, 17, 16, 14, 17, 16, 15, 16, 16, 17, 17, 17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 40 [15, 16, 15, 17, 19, 16, 15, 17, 15, 15, 18, 15, 15, 15, 16, 15, 18, 18, 17, 15, 16, 17, 15, 14, 16, 18, 16, 14, 15, 16, 15, 16, 17, 14, 15, 15, 16, 16, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 80 [14, 14, 13, 16, 16, 15, 15, 17, 16, 14, 16, 14, 14, 16, 16, 16, 16, 18, 15, 16, 16, 15, 15, 17, 16, 19, 20, 16, 15, 16, 16, 21, 15, 17, 15, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 120 [14, 16, 16, 15, 15, 17, 17, 18, 14, 14, 15, 18, 16, 17, 16, 16, 16, 18, 17, 15, 16, 16, 16, 16, 16, 15, 16, 15, 14, 17, 16, 16, 14, 20, 16, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 160 [15, 15, 13, 14, 15, 15, 20, 17, 16, 16, 14, 15, 15, 21, 15, 15, 15, 15, 17, 15, 15, 15, 17, 18, 15, 15, 17, 16, 15, 18, 16, 19, 17, 15, 17, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 200 [15, 16, 15, 17, 14, 17, 16, 16, 17, 14, 14, 16, 18, 13, 16, 17, 19, 17, 20, 16, 17, 18, 16, 15, 15, 15, 16, 15, 18, 15, 16, 15, 15, 15, 13, 16, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 240 [17, 14, 15, 16, 16, 19, 14, 18, 16, 16, 15, 14, 16, 15, 14, 17, 16, 15, 17, 15, 16, 17, 16, 15, 15, 15, 17, 15, 14, 15, 16, 16, 16, 14, 22, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 280 [16, 16, 15, 16, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 15, 16, 15, 15, 16, 16, 16, 15, 17, 18, 19, 16, 15, 15, 17, 16, 15, 16, 17, 16, 14, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 320 [18, 15, 17, 18, 16, 16, 17, 15, 16, 17, 16, 16, 17, 15, 16, 17, 15, 15, 15, 18, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 16, 15, 15, 16, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 360 [14, 17, 17, 16, 17, 15, 15, 15, 14, 13, 15, 18, 16, 17, 15, 17, 16, 17, 17, 16, 17, 15, 21, 18, 15, 17, 15, 14, 17, 15, 15, 16, 18, 16, 16, 16, 17, 15, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 400 [15, 19, 15, 16, 15, 17, 14, 16, 15, 16, 19, 17, 17, 14, 15, 15, 16, 15, 16, 14, 15, 16, 15, 16, 15, 14, 16, 17, 15, 15, 14, 16, 15, 17, 15, 16, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 517 440 [15, 16, 16, 19, 17, 16, 16, 16, 15, 16, 16, 16, 15, 16, 16, 16, 15, 15, 15, 17, 16, 16, 14, 14, 16, 16, 18, 14, 15, 16, 16, 19, 16, 16, 15, 15, 15, 18, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 507
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 517 480 [18, 15, 16, 16, 16, 15, 16, 17, 16, 16, 14, 15, 15, 17, 15, 14, 15, 14, 14, 16, 15, 14, 16, 14, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 507 * 507 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 518
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 0 [19, 15, 15, 15, 17, 16, 16, 18, 15, 16, 16, 17, 15, 15, 15, 15, 16, 14, 16, 16, 14, 16, 16, 15, 15, 16, 18, 16, 15, 13, 14, 18, 16, 16, 20, 16, 14, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 40 [18, 14, 14, 16, 15, 15, 15, 16, 15, 16, 16, 16, 13, 16, 17, 17, 15, 18, 19, 16, 15, 18, 15, 16, 19, 15, 15, 18, 18, 18, 15, 16, 17, 15, 17, 16, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 80 [16, 15, 18, 16, 18, 14, 17, 14, 16, 17, 19, 15, 15, 15, 16, 16, 17, 16, 15, 17, 15, 16, 13, 16, 14, 14, 17, 15, 15, 18, 17, 18, 17, 15, 17, 18, 18, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 120 [17, 15, 16, 14, 17, 16, 16, 16, 17, 16, 17, 15, 17, 15, 16, 16, 17, 17, 16, 14, 15, 17, 14, 15, 16, 15, 15, 14, 15, 15, 16, 14, 14, 14, 14, 15, 18, 14, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 160 [15, 15, 18, 15, 17, 17, 15, 16, 17, 17, 14, 14, 20, 16, 18, 14, 18, 15, 17, 16, 16, 17, 15, 19, 16, 16, 14, 16, 16, 15, 19, 16, 16, 14, 19, 17, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 200 [16, 15, 14, 14, 14, 16, 18, 16, 14, 14, 15, 17, 15, 16, 14, 17, 14, 16, 16, 16, 17, 17, 16, 16, 17, 15, 15, 15, 16, 18, 18, 15, 15, 17, 16, 17, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 240 [16, 15, 15, 14, 17, 16, 18, 18, 19, 16, 16, 17, 17, 14, 16, 17, 16, 14, 15, 18, 16, 18, 15, 16, 14, 17, 15, 16, 15, 16, 15, 16, 16, 13, 16, 17, 14, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 280 [18, 15, 16, 15, 16, 14, 15, 15, 16, 16, 15, 16, 17, 17, 17, 16, 15, 16, 16, 16, 14, 16, 17, 14, 16, 17, 15, 20, 16, 17, 16, 17, 16, 18, 14, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 320 [19, 16, 15, 17, 19, 14, 15, 15, 16, 14, 15, 14, 16, 16, 13, 16, 15, 13, 15, 16, 14, 15, 19, 16, 16, 16, 14, 14, 15, 16, 16, 16, 18, 16, 17, 20, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 360 [16, 15, 16, 16, 16, 15, 18, 15, 15, 15, 18, 18, 16, 15, 16, 14, 15, 16, 17, 15, 15, 17, 18, 16, 17, 16, 14, 16, 16, 16, 15, 15, 17, 16, 15, 16, 14, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 400 [17, 16, 13, 13, 16, 15, 15, 15, 16, 15, 15, 17, 15, 16, 15, 17, 18, 16, 15, 16, 18, 16, 15, 17, 15, 17, 16, 18, 15, 17, 15, 16, 16, 15, 15, 16, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 518 440 [17, 15, 14, 16, 14, 17, 14, 14, 15, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 16, 14, 20, 14, 20, 15, 15, 18, 15, 14, 14, 16, 16, 16, 14, 15, 17, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 506
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 518 480 [16, 17, 17, 16, 16, 15, 18, 15, 17, 16, 16, 16, 17, 17, 15, 17, 16, 14, 17, 17, 15, 14, 15, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 506 * 506 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
