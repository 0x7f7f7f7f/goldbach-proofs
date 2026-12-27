import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS14 : List (Nat × Nat × Nat) := [(7,26880,140),(7,26880,141),(7,26880,142),(7,26880,143),(7,26880,144),(7,26880,145),(7,26880,146)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS14 : ∀ t ∈ rowsS14, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 140) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 1 [12,14,13,13,14,13,13,13,18,11,13,15,13,11,15,13,16,12,15,15,11,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 25 [11,13,13,15,12,13,13,15,14,12,13,15,14,13,14,13,14,13,14,14,13,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 49 [14,13,11,14,14,13,11,14,14,13,12,13,13,11,14,15,14,11,14,15,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 73 [13,14,12,15,19,14,13,15,14,14,13,14,14,13,13,13,17,14,13,11,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 97 [13,15,13,12,15,13,11,13,14,13,11,13,15,16,12,15,13,13,12,13,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 121 [13,14,13,13,14,16,16,13,14,18,14,17,11,14,15,14,11,15,15,13,12,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 145 [13,13,15,11,13,15,14,12,12,15,14,15,13,12,15,14,13,15,15,15,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 169 [13,15,14,15,12,11,13,15,13,11,15,14,13,12,16,13,11,13,16,16,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 193 [12,18,14,17,13,13,15,15,13,13,14,14,13,15,13,15,14,13,12,13,14,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 217 [15,14,11,13,14,14,12,14,15,11,14,15,14,11,14,16,14,12,13,13,17,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 241 [14,14,13,13,14,16,13,14,19,16,12,13,14,14,13,11,14,15,13,11,13,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 265 [14,14,11,13,14,13,11,14,14,13,12,13,13,15,15,14,13,13,14,13,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 140 289 [14,15,13,12,13,16,14,14,11,15,14,14,11,12,16,14,12,16,16,11,15,14,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 140 313 [13,16,14,12,17,14,13,14,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 141) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 1 [13,14,14,15,12,13,15,14,12,12,13,14,13,16,13,12,13,14,11,12,14,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 25 [14,14,14,12,13,11,13,14,13,11,16,16,14,14,16,15,13,15,13,15,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 49 [18,12,13,12,15,16,13,14,12,14,15,11,12,14,15,11,13,13,14,15,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 73 [13,14,11,14,16,14,13,14,13,13,15,13,13,15,12,13,14,14,12,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 97 [15,12,13,13,11,12,15,14,11,15,16,13,14,13,13,11,13,14,16,11,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 121 [12,15,13,14,13,14,14,12,13,15,13,12,13,13,14,14,13,16,12,14,15,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 145 [13,11,15,12,16,13,15,13,11,13,15,16,11,16,14,13,16,13,14,14,15,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 169 [12,15,16,14,12,13,15,13,15,12,16,12,14,14,11,12,15,13,11,15,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 193 [14,11,14,16,14,11,14,14,14,13,13,16,12,13,14,15,14,12,15,13,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 217 [14,14,15,15,12,13,15,11,12,13,13,11,15,14,13,13,13,13,11,14,14,13,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 241 [14,13,16,14,13,13,14,13,15,13,12,13,14,14,12,14,13,15,13,14,13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 265 [11,12,15,13,11,13,14,15,15,12,13,11,17,16,13,11,14,15,14,15,14,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 141 289 [14,15,15,12,13,13,14,12,13,12,14,14,13,14,12,15,13,11,12,14,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 141 313 [14,13,14,12,11,13,15,13,11,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 142) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 1 [14,11,14,13,13,14,12,12,14,15,12,15,16,15,15,14,14,14,13,12,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 25 [15,14,16,11,13,14,12,11,13,14,13,13,12,16,11,12,12,14,11,12,14,15,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 49 [13,15,14,12,16,15,14,14,13,14,15,14,12,13,14,14,14,13,15,14,11,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 73 [11,17,14,14,14,12,15,11,12,12,14,11,13,15,14,14,12,14,20,13,12,13,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 97 [15,14,14,14,13,12,13,14,13,14,15,14,13,11,15,15,13,11,14,15,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 121 [11,14,12,14,11,13,15,14,14,12,13,16,13,12,17,14,16,13,14,15,16,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 145 [16,16,15,14,14,13,11,16,15,13,11,14,16,14,14,12,13,11,17,12,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 169 [15,14,12,13,15,15,12,13,14,14,15,15,15,13,12,12,15,15,13,14,15,14,18,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 193 [13,15,13,11,14,13,16,14,12,14,11,13,12,13,11,16,14,16,14,12,13,16,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 217 [14,14,15,14,14,14,14,12,13,13,14,14,16,14,17,14,11,14,19,13,11,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 241 [14,12,13,11,12,12,15,11,13,14,14,17,12,13,14,14,12,13,16,13,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 265 [12,13,16,14,13,13,14,15,15,11,14,15,13,11,15,16,14,12,12,13,11,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 142 289 [11,13,14,14,13,12,12,14,13,12,15,14,15,14,14,13,14,12,14,13,13,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 142 313 [15,15,11,15,13,12,11,14,13,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 143) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 1 [14,12,15,14,14,13,11,12,15,14,11,14,16,14,14,14,14,13,14,12,17,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 25 [16,16,15,12,13,14,13,12,15,13,13,14,11,14,12,13,11,14,12,13,16,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 49 [13,15,15,11,13,13,15,14,14,14,13,14,12,13,15,14,15,13,15,13,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 73 [12,14,14,14,13,11,13,12,13,11,12,12,13,13,13,14,11,13,13,12,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 97 [14,15,13,13,13,12,14,14,13,13,13,14,14,12,13,15,13,12,14,14,16,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 121 [12,14,11,13,12,13,16,14,14,11,14,18,13,11,13,15,14,14,13,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 145 [14,14,14,14,14,15,12,13,16,13,12,13,14,15,13,11,13,12,12,11,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 169 [14,14,11,14,15,14,11,16,14,14,13,13,13,14,13,13,14,14,14,14,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 193 [13,17,14,12,14,13,15,14,11,14,12,14,11,13,12,16,16,13,13,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 217 [13,14,14,14,14,13,13,12,14,13,13,15,14,13,14,13,12,12,14,14,12,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 241 [14,11,12,12,13,11,14,12,14,14,13,14,11,13,14,15,11,14,16,13,15,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 265 [12,14,14,13,13,14,16,13,14,12,15,16,13,12,16,14,15,14,11,13,12,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 143 289 [12,13,14,14,16,11,14,14,13,11,15,15,15,15,15,14,17,12,14,14,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 143 313 [16,14,12,13,16,12,12,14,14,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 144) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 1 [15,15,14,16,11,13,14,15,11,12,14,14,15,14,14,11,14,15,12,11,15,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 25 [14,13,14,14,14,12,14,15,15,12,13,13,14,13,15,13,13,13,14,16,14,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 49 [13,11,13,14,13,13,14,13,11,13,15,12,11,15,15,12,15,13,15,15,14,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 73 [14,14,12,14,15,14,13,15,14,12,15,12,15,15,11,13,14,14,11,13,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 97 [12,11,13,14,12,11,13,14,12,14,14,14,15,18,13,12,14,15,13,12,16,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 121 [13,15,14,13,14,14,14,11,13,14,11,11,13,18,14,13,13,14,11,14,13,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 145 [14,12,14,13,16,15,16,12,12,14,15,13,12,14,14,14,13,13,15,14,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 169 [11,13,15,13,11,12,15,15,15,13,14,11,14,15,12,11,14,13,12,13,14,13,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 193 [13,12,12,14,14,12,14,14,14,13,13,15,13,14,14,13,16,11,14,15,14,11,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 217 [15,13,14,14,11,13,14,12,11,13,14,12,12,13,16,13,13,13,12,13,13,13,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 241 [16,12,16,12,14,16,13,13,15,14,11,13,14,12,11,13,14,16,15,13,16,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 265 [12,11,15,13,12,14,14,13,13,14,14,12,14,15,13,12,14,15,13,13,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 144 289 [14,14,13,11,15,15,13,11,13,13,14,14,13,15,11,14,16,12,11,15,14,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 144 313 [15,13,14,12,12,15,14,14,12,15,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 145) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 1 [14,12,14,13,15,13,14,14,13,12,14,14,14,11,14,15,13,11,14,17,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 25 [11,13,13,13,11,13,15,13,15,15,15,14,14,14,15,14,16,13,16,15,15,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 49 [14,13,12,14,14,15,11,14,13,15,11,15,13,12,12,13,13,11,13,14,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 73 [14,15,12,14,14,19,16,15,16,14,12,15,15,14,14,15,15,15,13,12,16,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 97 [14,16,12,11,15,14,12,12,13,15,11,13,14,14,11,13,16,13,13,14,13,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 121 [14,14,14,13,14,13,14,14,14,15,14,13,12,14,14,13,11,14,15,15,11,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 145 [15,14,14,11,15,16,14,11,14,14,13,13,12,14,16,15,13,13,14,14,13,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 169 [12,13,14,14,13,12,14,15,15,11,13,14,16,11,14,15,12,16,15,14,11,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 193 [11,14,14,15,13,13,13,14,14,13,13,13,14,12,16,15,14,13,14,13,16,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 217 [14,14,11,15,14,12,11,13,15,12,12,15,14,11,13,14,15,11,13,15,15,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 241 [15,15,12,14,15,15,15,20,14,13,12,15,14,15,13,12,14,14,13,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 265 [14,15,12,15,14,14,11,15,13,14,11,14,13,15,14,12,15,16,15,13,15,13,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 145 289 [14,14,15,15,16,14,15,13,12,13,14,13,11,15,14,13,11,18,13,12,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 145 313 [13,14,14,11,13,14,14,14,15,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 146) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 0 [14,12,14,15,12,12,14,14,15,13,15,13,12,12,14,13,12,14,13,15,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 24 [14,16,14,11,14,14,15,14,13,12,11,13,13,15,11,15,16,15,12,14,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 48 [14,14,14,13,14,12,14,12,14,12,14,14,13,15,13,14,11,12,14,13,11,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 72 [15,15,14,11,15,13,14,11,14,14,15,12,15,14,14,12,13,13,14,15,15,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 96 [16,13,12,14,19,13,15,14,15,11,12,14,16,11,14,14,16,14,14,14,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 120 [11,15,16,15,12,12,13,17,12,15,14,13,14,14,16,12,14,14,14,12,13,13,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 144 [13,14,11,13,13,14,11,14,13,17,14,14,12,11,14,14,13,11,13,16,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 168 [13,12,12,14,14,18,14,14,12,13,13,14,12,13,14,14,15,14,14,11,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 192 [15,14,14,14,14,15,11,18,13,12,11,15,15,15,12,13,14,13,12,13,13,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 216 [13,12,15,13,12,12,15,13,15,14,19,14,11,13,16,14,11,15,16,16,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 240 [13,13,16,11,15,14,14,12,13,14,15,12,13,15,16,14,15,14,12,13,13,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 264 [14,16,14,13,14,11,13,12,13,11,14,13,14,13,13,14,11,13,14,14,11,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 146 288 [12,15,14,13,12,12,14,14,16,14,14,12,13,15,13,12,14,14,14,16,13,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 146 312 [14,12,11,14,15,14,15,13,13,11,12,15,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
