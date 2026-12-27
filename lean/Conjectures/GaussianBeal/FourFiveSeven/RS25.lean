import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS25 : List (Nat × Nat × Nat) := [(7,26880,222),(7,26880,223),(7,26880,224),(7,26880,225),(7,26880,226),(7,26880,227),(7,26880,228),(7,26880,229)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS25 : ∀ t ∈ rowsS25, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 222) (u := 152) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h11 : y < 35
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 11 [15,15,14,11,14,14,12,12,14,14,11,12,14,13,11,13,15,15,12,14,13,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 35 [15,16,16,14,14,14,14,13,15,14,14,12,13,15,13,13,11,15,15,13,11,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 59 [12,15,17,11,13,14,14,11,13,14,13,12,13,16,13,14,13,13,15,14,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 83 [13,14,16,14,13,13,14,16,13,11,14,14,13,11,13,13,12,12,15,16,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 107 [11,13,15,14,12,14,13,14,14,12,15,13,15,12,13,16,13,13,14,14,13,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 131 [14,14,11,13,16,13,11,13,14,12,12,14,15,11,13,14,13,11,15,14,13,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 155 [15,13,12,14,14,12,12,15,14,16,12,12,13,14,12,14,15,14,12,11,14,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 179 [14,14,13,12,15,13,11,12,14,14,11,13,15,14,12,13,13,14,15,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 203 [13,15,14,12,15,14,15,12,13,13,14,13,11,14,16,13,11,13,15,12,12,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 227 [12,14,14,11,13,14,14,12,13,15,14,14,13,14,15,13,13,14,14,15,13,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 251 [14,13,14,15,13,11,14,13,13,11,13,14,14,12,17,15,11,13,14,14,11,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 299
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 222 275 [12,13,13,15,13,12,14,13,15,13,13,14,13,13,15,15,15,12,14,16,14,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h299 : y < 316
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 222 299 [15,14,11,13,14,12,12,13,13,11,12,14,13,11,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 223) (u := 152) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h11 : y < 35
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 11 [13,15,14,13,13,12,15,13,11,12,14,14,11,14,14,15,13,13,13,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 35 [17,13,13,15,13,14,16,14,14,14,14,12,16,14,15,12,12,14,14,13,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 59 [16,11,12,15,13,11,13,16,13,15,13,13,11,13,13,16,11,14,14,13,12,13,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 83 [18,13,15,14,12,14,14,13,12,13,13,15,15,15,14,12,14,13,11,12,15,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 107 [14,15,13,14,13,11,14,15,14,11,17,13,13,15,13,14,13,13,12,13,13,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 131 [13,12,14,14,14,14,14,13,12,12,19,11,12,13,13,11,13,14,14,13,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 155 [15,14,11,15,15,14,14,14,14,14,14,14,15,15,12,13,15,12,12,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 179 [13,12,13,14,11,12,19,12,11,13,13,13,14,13,13,11,13,15,13,11,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 203 [13,13,13,15,14,14,18,12,14,16,14,12,14,13,14,15,14,13,12,13,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 227 [14,11,14,15,16,16,14,14,11,13,13,14,11,14,15,14,17,13,17,14,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 251 [12,15,14,13,12,13,14,16,14,15,14,12,13,16,11,12,15,13,11,13,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 299
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 223 275 [12,11,15,13,15,11,14,13,14,14,15,14,13,15,13,13,17,12,13,13,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h299 : y < 316
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 223 299 [14,15,13,14,12,13,13,11,12,14,16,11,14,13,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 224) (u := 152) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h11 : y < 35
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 11 [12,14,16,14,14,14,15,14,12,13,16,16,14,13,15,14,14,11,13,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 35 [14,15,12,14,11,13,12,14,11,14,13,14,13,12,13,13,13,12,13,16,14,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 59 [14,13,14,17,13,13,13,15,14,13,11,14,15,15,11,13,14,14,15,12,13,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 83 [14,11,15,14,18,14,12,13,15,14,12,13,14,15,15,14,13,13,12,14,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 107 [14,14,13,11,12,15,14,11,15,14,16,14,12,13,11,12,12,14,11,14,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 131 [13,16,14,12,13,15,13,14,15,13,14,12,13,15,15,14,15,15,15,14,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 155 [11,13,14,15,13,12,13,11,15,12,13,11,14,16,13,13,12,14,14,13,12,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 179 [15,14,16,15,13,12,13,14,15,13,14,16,13,11,13,15,13,11,14,14,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 203 [11,12,12,13,11,13,15,14,16,12,13,16,12,12,14,14,14,15,13,14,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 227 [13,13,15,16,14,14,11,13,15,13,11,14,17,13,15,12,14,11,12,12,14,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 251 [14,13,12,16,15,13,12,14,14,15,13,14,13,18,13,13,13,13,13,15,14,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 299
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 224 275 [13,14,14,11,14,14,13,14,12,13,11,14,12,14,11,15,13,14,14,12,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h299 : y < 316
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 224 299 [14,14,15,13,13,15,15,14,12,13,15,14,14,13,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 225) (u := 151) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h12 : y < 36
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 12 [15,14,14,13,15,15,14,13,13,14,16,14,14,14,14,16,12,14,13,13,12,15,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 60
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 36 [13,11,14,12,12,11,13,12,15,14,16,13,11,13,13,13,11,15,16,15,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 60 [13,12,15,13,15,14,22,14,14,12,14,14,13,12,15,14,14,13,11,15,12,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 84 [12,14,16,14,15,11,12,14,13,11,14,15,16,17,13,14,13,15,12,13,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 108 [14,14,12,13,14,17,12,16,14,17,13,11,15,12,15,11,14,12,13,14,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 132 [15,14,11,15,15,14,14,16,14,14,13,12,14,13,13,14,14,15,13,12,13,17,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 156 [15,13,15,15,11,13,12,12,11,13,12,15,15,14,15,11,14,17,14,11,14,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 180 [14,13,13,12,14,14,13,15,13,14,15,15,12,13,15,14,12,14,14,14,13,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 204 [15,11,16,12,13,17,14,15,11,17,14,14,11,14,13,15,13,13,14,13,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 228 [13,18,15,15,13,12,13,14,12,12,15,14,15,14,11,14,12,13,11,16,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 276
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 252 [15,11,14,14,13,11,13,14,21,13,16,13,16,12,13,13,13,14,15,15,15,16,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h276 : y < 300
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 225 276 [13,14,12,14,15,13,15,11,14,12,12,11,13,12,13,18,14,15,11,14,13,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h300 : y < 315
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 225 300 [14,14,14,13,15,13,13,13,14,15,16,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 226) (u := 151) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h12 : y < 36
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 12 [13,15,12,15,11,16,15,12,11,14,14,12,14,13,17,14,13,13,12,14,14,14,12,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 60
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 36 [13,13,13,13,15,14,14,12,14,13,11,15,16,14,11,13,13,14,15,13,15,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 60 [12,11,14,13,12,15,14,13,14,14,15,12,14,14,14,12,14,16,13,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 84 [13,14,14,11,13,14,14,11,14,12,14,13,13,17,11,13,14,12,11,15,13,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 108 [13,15,12,13,12,13,15,13,12,15,14,13,14,13,13,13,12,12,14,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 132 [11,13,13,13,14,13,13,11,13,17,12,11,14,14,12,14,13,14,13,15,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 156 [13,12,15,15,13,13,19,15,19,14,13,15,16,11,14,14,14,11,13,15,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 180 [11,13,14,12,11,17,13,12,14,14,14,13,14,14,12,14,14,13,12,13,13,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 204 [14,13,13,14,14,16,11,14,15,13,11,13,12,16,14,13,15,11,13,16,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 228 [12,18,14,14,13,12,13,12,14,14,13,12,14,13,13,13,14,13,14,14,13,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 276
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 252 [14,13,13,11,15,13,14,14,13,16,11,14,14,12,11,15,13,12,15,14,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h276 : y < 300
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 226 276 [12,14,15,15,12,14,14,12,13,13,15,14,13,13,14,17,11,13,13,13,11,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h300 : y < 315
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 226 300 [18,14,14,11,13,14,12,11,15,15,12,15,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 227) (u := 150) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h13 : y < 37
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 13 [13,11,13,15,12,11,16,14,12,13,14,14,11,13,18,13,11,13,13,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 37 [13,13,15,15,14,15,14,14,14,12,14,14,14,14,12,14,14,13,11,16,19,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 61 [14,12,13,17,13,11,12,16,13,11,13,15,13,13,12,13,16,13,12,13,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 85 [16,13,15,13,14,14,16,12,13,15,14,11,14,14,12,11,17,14,12,18,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 109 [15,13,11,13,13,13,16,14,14,14,14,14,14,15,14,14,15,15,13,12,16,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 133 [12,15,15,13,11,13,14,13,11,14,15,12,13,15,13,11,12,14,14,11,13,16,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 157 [13,14,14,13,13,16,15,15,13,14,14,14,14,13,15,15,13,12,13,13,12,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 181 [14,11,15,13,12,13,14,14,11,13,16,16,11,14,14,14,15,12,13,15,15,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 205 [14,13,13,14,13,13,15,14,13,13,12,14,15,14,11,13,14,17,11,14,17,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 229 [14,11,13,16,13,11,15,14,13,14,15,14,15,13,14,15,14,14,12,13,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 253 [14,15,14,12,14,15,12,11,14,17,13,11,14,13,12,13,19,15,11,13,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 301
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 227 277 [14,14,13,12,14,13,13,15,14,15,15,13,14,14,13,13,14,14,14,14,12,14,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h301 : y < 314
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 227 301 [11,14,14,13,11,13,15,12,12,15,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 228) (u := 150) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h13 : y < 37
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 13 [13,14,15,12,16,14,16,14,14,14,11,13,15,13,11,14,14,14,16,13,14,11,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 37 [13,11,13,16,13,12,14,15,13,12,12,13,14,14,14,13,12,13,13,13,12,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 61 [14,13,13,11,12,13,12,11,16,15,15,13,14,12,11,14,14,14,11,20,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 85 [15,13,12,15,13,14,15,15,14,12,14,13,14,12,14,13,13,14,13,15,11,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 109 [11,14,14,13,14,14,13,11,13,14,13,11,14,15,16,12,12,14,12,12,13,15,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 133 [14,15,12,12,16,14,12,15,12,14,15,13,13,11,13,13,12,11,14,13,16,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 157 [11,13,14,15,11,15,17,15,12,15,13,13,12,13,14,13,15,14,13,12,12,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 181 [14,14,15,14,12,15,11,14,15,12,11,15,14,15,15,16,13,11,12,13,12,11,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 205 [13,12,14,13,13,12,14,13,14,13,14,13,12,13,12,14,12,16,14,14,14,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 229 [13,14,13,11,14,15,16,13,13,15,11,13,15,13,11,13,14,19,12,13,14,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 253 [14,14,16,15,15,12,12,14,12,12,14,14,14,15,13,15,11,13,14,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 301
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 228 277 [14,14,12,11,14,15,13,11,14,15,14,12,13,13,16,12,14,14,15,13,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h301 : y < 314
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 228 301 [15,13,12,13,13,13,15,14,15,11,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 229) (u := 150) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h13 : y < 37
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 13 [15,12,13,12,13,14,16,15,14,16,13,12,13,13,13,14,15,14,14,11,12,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 37 [12,14,15,15,13,15,11,12,15,13,11,12,16,16,14,14,16,15,15,13,13,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 61 [15,15,13,13,12,13,14,13,15,13,14,14,11,12,16,15,11,12,14,14,15,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 85 [12,13,14,11,12,14,14,14,13,13,14,13,12,13,14,14,15,15,14,14,12,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 109 [14,14,14,14,15,11,12,13,13,11,12,13,13,15,15,13,11,12,13,14,11,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 133 [14,14,13,15,14,13,13,14,13,15,13,18,13,13,13,13,13,15,15,15,16,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 157 [14,13,11,12,14,14,13,14,13,11,12,14,14,11,12,14,15,16,15,15,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 181 [14,17,13,15,14,14,13,14,13,15,14,14,14,14,14,11,12,14,14,11,12,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 205 [14,13,11,12,13,14,11,12,16,13,14,13,13,14,13,15,12,13,14,15,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 229 [12,13,14,13,14,14,14,14,11,12,14,14,11,12,14,13,15,14,14,11,12,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 253 [12,14,14,14,15,13,14,14,12,13,14,15,15,13,15,16,13,13,15,15,15,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 301
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 229 277 [15,11,12,13,15,11,12,15,13,16,15,14,11,12,13,14,11,12,14,14,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h301 : y < 314
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 229 301 [13,12,13,15,14,16,15,14,14,12,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
