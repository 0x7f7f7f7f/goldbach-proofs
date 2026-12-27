import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS9 : List (Nat × Nat × Nat) := [(7,26880,100),(7,26880,101),(7,26880,102),(7,26880,103),(7,26880,104),(7,26880,105),(7,26880,106),(7,26880,107)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS9 : ∀ t ∈ rowsS9, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 100) (u := 151) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h12 : y < 36
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 12 [13,13,13,14,12,13,14,11,12,14,15,11,15,14,14,15,14,15,11,13,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 60
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 36 [15,13,14,14,15,15,13,13,15,14,12,13,14,13,12,14,14,15,13,16,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 60 [11,12,14,15,11,15,14,14,16,15,16,11,15,14,13,11,14,14,12,17,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 84 [13,13,16,12,16,14,13,12,12,14,15,16,13,14,12,14,16,11,12,14,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 108 [13,17,13,13,11,12,16,14,11,14,14,15,16,13,13,13,14,14,14,14,12,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 132 [12,13,13,13,15,13,14,12,15,14,11,12,15,13,11,14,13,13,14,15,12,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 156 [17,11,14,15,14,13,17,14,17,14,13,16,14,12,17,14,12,12,12,16,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 180 [12,14,16,11,12,14,16,11,13,14,15,14,13,14,11,14,15,14,11,14,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 204 [13,13,15,15,13,14,12,13,15,12,12,13,13,17,13,13,14,12,14,13,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 228 [11,14,14,15,15,14,12,11,13,14,15,11,15,13,14,14,13,13,12,17,12,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 276
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 252 [13,14,15,12,15,15,15,13,13,15,12,15,13,11,12,14,13,11,14,15,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h276 : y < 300
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 100 276 [11,13,14,14,11,14,15,14,13,15,15,14,13,14,15,14,12,13,14,13,12,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h300 : y < 315
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 100 300 [13,13,15,12,15,13,11,12,14,14,11,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 101) (u := 151) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h12 : y < 36
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 12 [14,15,15,16,14,14,16,13,12,14,13,14,13,16,16,14,11,13,15,14,11,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 60
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 36 [14,12,14,11,12,12,14,11,16,14,14,13,12,12,15,12,12,14,14,14,15,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 60 [12,12,14,13,16,15,16,14,14,11,12,14,15,11,14,15,14,16,12,13,11,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 84 [11,15,14,15,13,12,14,15,13,12,14,15,15,13,13,14,15,12,13,14,14,15,15,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 108 [13,13,11,12,14,15,11,14,14,17,14,12,14,11,12,12,14,11,14,14,15,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 132 [15,12,12,14,18,15,14,14,17,13,13,13,15,15,13,14,15,14,15,11,16,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 156 [14,15,15,14,12,14,11,12,12,13,11,14,15,16,13,12,14,14,15,12,16,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 180 [13,15,15,13,14,14,18,14,13,15,17,14,11,12,16,12,11,14,16,14,13,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 204 [12,12,13,11,13,17,14,13,12,15,14,12,12,14,14,18,15,15,14,14,14,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 228 [14,14,15,15,14,11,13,15,13,11,14,15,14,16,12,13,11,13,12,14,11,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 276
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 252 [14,12,16,13,12,12,13,14,15,16,15,13,13,12,12,14,16,14,15,14,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h276 : y < 300
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 101 276 [16,12,11,14,14,14,15,12,13,11,12,12,13,11,14,15,14,14,12,14,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h300 : y < 315
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 101 300 [15,15,14,13,13,14,12,14,15,13,13,15,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 102) (u := 152) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h11 : y < 35
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 11 [11,16,15,15,14,13,15,14,13,12,14,13,15,14,16,14,13,12,13,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 35 [13,13,11,14,12,13,11,13,12,14,14,14,14,11,13,13,13,11,17,15,15,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 59 [16,14,13,12,13,13,14,14,14,14,12,14,15,15,12,15,16,14,14,11,14,12,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 83 [14,12,15,15,14,14,11,13,14,12,11,16,15,13,13,14,14,14,12,12,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 107 [13,14,14,12,13,14,12,12,15,14,17,15,11,14,12,13,11,13,12,15,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 131 [13,13,13,11,14,16,14,14,14,14,13,13,14,14,15,13,14,14,15,13,12,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 155 [12,14,13,15,14,11,13,12,12,11,13,12,14,15,14,14,11,12,14,12,11,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 179 [14,14,15,13,13,13,13,13,13,14,14,15,14,12,14,14,13,12,13,14,14,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 203 [12,14,11,14,12,15,17,14,15,11,12,14,13,11,14,14,14,14,13,13,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 227 [14,13,14,14,15,15,12,12,14,14,12,13,14,15,15,11,14,12,12,11,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 251 [15,15,11,15,16,13,11,13,13,14,14,13,14,12,13,13,16,14,13,15,15,16,17,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 299
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 102 275 [13,14,13,12,14,14,14,14,11,13,12,14,11,13,12,14,14,14,14,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h299 : y < 316
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 102 299 [13,14,15,14,15,14,13,12,14,14,15,14,14,16,16,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 103) (u := 152) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h11 : y < 35
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 11 [14,14,13,15,16,11,13,13,12,11,15,16,12,13,14,14,13,14,12,12,14,17,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 35 [15,14,14,13,16,14,15,14,13,14,16,11,15,15,14,11,13,14,15,13,15,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 59 [14,12,11,15,13,12,15,14,17,15,16,13,12,13,14,13,12,16,14,14,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 83 [15,13,14,14,11,15,14,15,11,13,14,14,14,13,14,11,13,16,12,11,15,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 107 [14,13,15,13,14,12,14,15,13,12,14,14,13,13,13,15,13,14,15,12,17,11,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 131 [12,11,15,16,13,15,14,13,11,13,16,12,11,15,13,12,15,14,14,15,16,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 155 [14,14,12,16,15,13,14,16,17,15,13,13,15,15,11,14,14,13,11,13,15,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 179 [16,11,14,15,12,11,15,14,12,13,14,15,13,15,15,12,12,15,13,12,17,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 203 [13,15,13,13,14,14,14,11,14,16,14,11,13,14,15,14,13,15,11,14,16,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 227 [14,12,13,13,14,14,13,14,12,15,14,15,12,14,13,13,16,13,13,13,14,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 251 [11,13,13,13,11,13,15,16,17,13,16,11,13,15,12,11,13,13,12,14,15,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 299
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 103 275 [13,12,13,15,15,12,15,14,13,13,16,14,15,13,13,14,15,11,13,17,13,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h299 : y < 316
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 103 299 [14,13,14,14,11,15,15,12,11,14,13,12,15,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 104) (u := 152) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h11 : y < 35
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 11 [14,14,13,11,13,14,14,11,13,14,12,13,15,14,11,12,14,15,11,13,16,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 35 [13,14,16,13,15,14,15,12,16,17,12,12,14,15,14,13,12,14,14,13,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 59 [11,15,14,12,13,13,14,11,15,17,13,11,13,15,15,14,13,14,14,13,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 83 [12,14,14,13,13,13,14,15,13,12,15,15,13,11,13,14,13,11,15,15,12,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 107 [11,14,18,14,11,14,14,15,12,13,16,15,13,14,14,14,14,13,13,14,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 131 [16,13,12,15,15,14,11,14,14,16,11,15,14,12,16,14,13,11,14,15,15,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 155 [14,12,12,14,14,14,13,14,15,13,13,14,14,13,12,12,14,13,13,12,15,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 179 [14,14,15,11,14,15,12,15,14,14,11,14,15,15,11,13,15,14,13,13,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 203 [14,14,14,13,13,15,15,14,12,16,14,14,12,13,17,13,11,12,15,13,11,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 227 [13,14,13,11,14,15,15,11,14,15,14,13,14,14,14,13,12,15,14,14,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 251 [14,14,15,15,14,12,13,17,15,11,13,14,13,11,14,15,12,13,13,13,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 299
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 104 275 [11,14,13,16,13,12,12,17,15,12,15,14,15,13,15,13,13,13,13,14,16,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h299 : y < 316
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 104 299 [14,12,11,14,16,13,11,14,13,12,13,14,14,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 105) (u := 153) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h10 : y < 34
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 10 [15,13,12,13,13,13,12,13,14,15,14,15,12,11,13,12,13,11,13,14,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 34 [11,15,14,14,11,17,15,13,12,15,14,14,12,14,14,15,16,14,13,12,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 58 [14,15,15,15,13,15,11,14,13,15,11,14,13,16,15,15,14,11,16,13,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 82 [14,12,12,14,13,12,13,14,14,15,14,15,12,13,13,13,12,13,14,16,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 106 [13,13,13,11,16,14,14,15,14,13,11,12,14,13,11,15,14,15,12,14,13,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 130 [15,19,14,14,13,12,15,13,13,12,13,13,14,15,14,13,11,14,13,13,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 154 [15,14,14,11,15,14,13,11,15,15,15,12,14,14,15,12,13,14,15,13,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 178 [14,13,12,14,13,15,14,13,13,11,13,13,15,11,14,13,13,19,16,14,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 202 [11,15,13,15,12,13,14,12,12,14,14,15,14,13,15,12,13,13,14,12,13,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 226 [14,14,11,14,14,13,11,15,14,15,13,14,13,11,14,14,12,11,14,15,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 250 [15,12,13,16,16,15,14,14,12,16,13,13,12,15,14,15,15,15,14,11,15,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 298
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 105 274 [14,14,15,15,13,13,11,13,13,16,11,13,16,17,12,13,14,15,12,13,16,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h298 : y < 317
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 105 298 [14,12,13,12,14,12,12,16,14,15,13,13,11,13,13,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 106) (u := 153) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h10 : y < 34
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 10 [14,13,14,13,15,12,15,14,14,15,14,17,15,14,13,13,14,13,15,15,13,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 34 [13,16,11,12,16,14,15,14,15,11,12,14,13,11,12,14,15,14,12,13,16,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 58 [16,16,16,13,14,18,13,13,14,14,13,13,14,14,16,11,12,13,15,11,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 82 [14,15,11,12,13,14,11,12,15,15,13,13,15,14,14,14,13,13,14,15,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 106 [13,14,16,14,14,15,14,15,11,12,14,14,11,12,15,13,14,16,14,11,12,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 130 [12,14,13,14,14,12,14,14,13,12,14,14,14,13,15,14,14,13,14,14,12,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 154 [15,11,12,14,13,11,12,13,15,16,15,14,11,12,14,14,11,12,15,15,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 178 [14,13,14,14,16,14,14,14,13,12,13,13,13,12,14,14,14,14,11,12,13,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 202 [13,15,13,14,15,11,12,13,13,11,12,16,14,15,13,14,15,13,14,13,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 226 [14,13,14,13,14,14,15,14,14,15,15,11,12,14,13,11,12,15,13,14,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 250 [15,14,11,12,15,13,14,14,13,14,14,14,13,17,14,14,15,15,15,14,12,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 298
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 106 274 [12,14,15,14,11,12,13,13,11,12,15,14,15,14,16,11,12,15,14,11,12,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h298 : y < 317
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 106 298 [16,13,14,13,13,13,15,17,14,15,14,13,15,12,15,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 107) (u := 154) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h9 : y < 33
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 9 [14,14,11,16,15,14,11,13,15,15,14,14,18,15,13,12,14,15,14,12,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 33 [14,15,12,13,14,15,12,14,11,14,13,14,11,13,12,14,13,15,15,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 57 [14,14,16,14,13,14,15,14,12,14,14,12,12,15,14,16,14,14,13,12,15,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 81 [15,11,14,14,12,11,13,13,13,14,14,14,11,15,16,14,11,15,16,14,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 105 [14,12,13,13,13,12,13,15,13,14,13,15,12,14,15,13,12,16,11,13,16,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 129 [13,14,14,14,14,11,15,16,14,11,14,15,14,13,13,13,15,13,12,14,14,15,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 153 [13,14,13,14,15,12,13,15,14,12,17,11,14,15,13,11,15,13,14,13,13,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 177 [14,13,11,13,16,13,13,14,13,16,13,12,13,15,16,12,14,14,14,14,13,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 201 [15,14,12,15,11,14,15,13,11,15,13,13,13,15,14,11,13,14,13,11,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 225 [14,13,15,15,12,13,15,15,12,14,13,13,14,13,13,12,12,14,14,12,15,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 249 [15,11,14,13,13,15,14,15,11,12,14,14,11,14,15,14,13,13,15,14,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 297
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 107 273 [13,12,15,16,14,14,11,13,12,13,14,14,12,14,11,15,14,13,11,15,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h297 : y < 318
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 107 297 [13,11,14,15,13,11,14,16,17,13,13,15,15,14,12,14,15,15,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
