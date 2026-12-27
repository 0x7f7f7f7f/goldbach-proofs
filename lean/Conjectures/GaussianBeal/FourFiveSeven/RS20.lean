import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS20 : List (Nat × Nat × Nat) := [(7,26880,182),(7,26880,183),(7,26880,184),(7,26880,185),(7,26880,186),(7,26880,187),(7,26880,188),(7,26880,189)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS20 : ∀ t ∈ rowsS20, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 182) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 1 [16,14,13,14,12,14,14,15,12,13,13,15,13,13,14,12,14,14,11,12,15,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 25 [13,14,16,14,14,11,12,16,13,11,13,13,14,13,13,13,15,13,13,14,15,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 49 [13,12,13,14,14,14,13,16,12,13,14,11,12,15,13,11,13,15,13,14,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 73 [15,13,11,14,14,13,14,13,13,13,14,12,14,15,12,13,15,14,12,14,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 97 [14,12,14,14,11,12,14,13,11,14,13,13,15,14,13,11,14,15,12,11,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 121 [13,14,12,12,13,14,13,12,13,13,15,12,14,12,15,14,13,14,12,17,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 145 [12,11,17,13,14,15,13,14,11,12,14,13,11,14,15,13,13,13,14,13,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 169 [12,13,14,12,12,13,13,16,13,13,18,12,12,14,11,12,15,17,11,14,13,13,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 193 [13,11,16,14,13,11,14,13,14,12,12,14,14,12,13,15,14,12,12,16,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 217 [15,14,14,14,12,14,14,11,12,14,13,11,13,14,14,14,13,13,11,13,16,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 241 [13,12,14,13,13,13,14,13,14,13,12,13,15,13,12,13,14,14,13,15,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 265 [11,12,14,13,11,15,14,14,13,14,13,11,14,15,13,11,16,14,13,13,16,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 182 289 [13,14,14,12,14,15,12,12,14,13,15,14,14,14,12,14,15,11,12,14,13,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 182 313 [14,15,13,13,11,16,14,14,11,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 183) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 1 [13,11,14,13,14,14,12,14,13,13,12,13,15,16,16,13,15,15,12,12,14,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 25 [14,16,14,11,15,14,14,11,16,17,14,14,12,14,11,12,12,12,11,14,15,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 49 [16,15,13,12,15,16,16,15,14,14,16,13,14,15,14,13,14,15,13,15,11,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 73 [11,14,14,14,16,12,13,11,12,12,14,11,14,15,14,15,12,12,13,14,12,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 97 [13,13,13,15,12,12,14,14,16,14,16,14,15,11,13,14,14,11,14,14,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 121 [11,13,12,13,11,15,14,14,14,12,14,15,14,12,14,14,14,15,13,14,16,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 145 [14,13,14,14,13,13,11,12,14,15,11,15,14,14,15,12,13,11,14,12,13,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 169 [14,15,12,15,13,12,12,14,14,14,13,13,13,15,12,15,15,14,13,15,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 193 [13,15,13,11,14,14,13,15,12,14,11,13,12,13,11,14,14,14,14,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 217 [16,14,15,14,15,13,14,12,12,16,14,13,14,14,14,16,11,13,14,12,11,16,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 241 [13,12,13,11,12,12,14,11,15,14,13,14,12,13,15,13,12,15,14,16,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 265 [14,13,15,13,14,15,15,15,16,11,14,15,15,11,15,15,15,13,12,12,11,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 183 289 [11,14,13,18,15,12,14,13,15,12,14,15,13,13,15,14,13,12,12,15,15,14,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 183 313 [15,14,11,14,14,13,11,14,14,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 184) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 1 [13,12,14,13,15,14,11,13,16,12,11,13,15,14,13,16,13,13,12,13,13,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 25 [14,16,13,12,15,14,12,12,13,15,13,15,11,15,12,14,11,13,12,15,15,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 49 [12,14,13,11,14,18,15,15,14,15,14,14,12,14,14,13,14,13,14,14,12,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 73 [12,15,14,16,13,11,13,12,12,11,17,12,14,14,15,15,11,13,13,13,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 97 [13,14,16,17,13,12,14,14,14,14,15,14,16,12,12,16,13,12,15,14,13,16,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 121 [12,13,11,14,12,14,14,13,13,11,13,15,14,11,16,15,17,16,13,13,15,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 145 [16,15,14,14,14,16,12,14,15,13,12,14,15,14,15,11,14,12,13,11,14,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 169 [15,14,11,13,15,13,11,15,14,14,14,16,15,13,15,12,15,14,13,15,17,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 193 [13,15,14,12,13,14,14,13,11,14,12,14,11,14,12,15,13,14,15,11,13,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 217 [15,14,15,14,14,14,13,12,13,17,15,13,14,14,14,14,12,13,14,14,12,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 241 [14,11,17,12,12,11,13,12,14,15,14,16,11,13,15,12,11,13,14,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 265 [12,13,14,16,14,16,16,17,14,12,14,14,12,12,14,14,15,15,11,14,12,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 184 289 [12,15,13,15,13,11,12,14,15,11,13,16,14,13,15,13,13,14,12,14,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 184 313 [15,13,12,12,15,13,12,13,15,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 185) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 1 [14,14,13,14,11,13,16,14,11,13,14,15,14,13,13,11,14,14,12,11,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 25 [13,13,16,14,13,12,13,14,13,12,15,15,14,13,13,13,14,13,14,15,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 49 [14,11,13,14,14,13,14,13,11,15,14,12,11,13,14,12,15,13,13,13,13,12,12,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 73 [16,15,12,15,14,13,13,13,14,12,14,14,14,13,11,13,15,16,11,14,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 97 [14,11,13,14,12,11,15,15,12,16,15,13,15,14,13,12,15,14,17,12,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 121 [12,14,13,13,14,14,14,11,13,15,13,11,12,14,14,14,14,17,11,13,16,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 145 [14,12,14,16,15,15,14,13,12,13,13,13,12,15,15,14,13,14,14,13,14,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 169 [11,14,14,13,11,13,13,16,15,15,14,11,13,13,12,11,15,13,12,18,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 193 [12,12,14,15,13,12,14,13,14,14,14,13,12,13,13,14,14,11,17,14,15,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 217 [15,13,15,15,11,15,15,12,11,14,13,12,13,14,13,14,14,13,12,15,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 241 [14,13,13,12,13,13,14,14,13,15,11,16,15,17,11,12,14,14,14,13,15,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 265 [12,11,13,16,12,14,13,14,14,13,13,12,13,14,13,12,14,16,13,13,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 185 289 [13,16,15,11,13,14,14,11,13,13,15,14,14,13,11,13,14,12,11,14,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 185 313 [14,16,14,14,12,13,15,13,12,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 186) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 1 [12,13,14,14,13,16,14,15,13,12,13,14,13,11,13,14,13,11,15,16,12,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 25 [11,13,14,13,11,14,15,15,13,13,14,15,14,15,16,13,15,13,14,13,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 49 [13,13,12,14,17,16,11,14,15,13,11,13,13,12,14,15,13,11,14,14,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 73 [14,14,16,14,15,15,13,14,16,14,12,12,14,13,12,13,15,14,15,12,15,17,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 97 [14,16,12,11,14,14,12,12,15,14,11,14,17,16,11,15,16,15,12,13,14,13,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 121 [14,15,14,13,14,15,14,13,13,15,13,13,12,15,16,14,11,13,14,12,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 145 [13,14,14,11,13,14,14,11,14,13,15,15,13,13,15,16,12,14,15,14,12,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 169 [13,15,15,13,13,12,13,14,14,11,13,14,13,11,14,14,12,12,14,13,11,14,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 193 [11,13,14,15,13,14,14,15,13,13,14,15,14,13,15,14,13,13,12,15,15,16,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 217 [17,13,11,13,15,12,11,13,13,12,12,15,13,11,13,17,15,11,15,14,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 241 [14,12,12,14,15,14,13,16,16,13,15,14,14,14,14,12,14,13,14,11,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 265 [14,14,12,13,16,14,11,15,18,13,11,13,13,16,14,12,13,14,14,14,15,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 186 289 [14,15,13,14,13,15,15,13,12,13,14,14,11,14,14,13,11,15,16,12,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 186 313 [14,14,14,11,13,15,13,15,13,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 187) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 1 [12,15,15,15,12,13,14,15,14,14,14,12,13,14,14,12,14,15,15,14,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 25 [13,12,11,14,14,13,15,13,14,11,13,13,14,11,14,15,14,12,14,13,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 49 [14,14,15,14,12,13,14,15,12,15,14,13,14,16,15,11,14,14,13,11,13,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 73 [16,13,11,15,13,13,11,15,15,13,12,13,14,13,12,12,14,16,13,13,14,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 97 [15,12,16,14,18,15,13,14,11,15,14,12,11,16,14,15,13,15,14,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 121 [15,14,15,12,16,14,12,12,15,14,14,16,14,15,12,13,14,13,12,16,14,16,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 145 [14,11,13,16,13,11,14,13,14,14,14,15,11,13,15,14,11,14,19,13,12,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 169 [12,16,14,14,14,13,14,12,13,15,14,12,13,16,14,15,14,15,11,13,13,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 193 [14,16,13,14,15,11,12,13,15,11,15,14,15,12,14,13,13,12,13,15,14,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 217 [12,12,14,15,12,14,14,16,17,14,15,11,15,14,12,11,14,14,14,15,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 241 [14,14,11,14,15,16,12,14,13,15,12,13,15,14,16,13,14,12,13,13,14,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 265 [14,14,14,15,11,16,13,13,11,14,15,13,14,16,13,11,13,13,13,11,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 187 289 [13,13,13,12,13,14,15,14,14,13,12,12,14,15,12,13,14,14,16,15,14,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 187 313 [14,11,14,13,14,15,13,13,11,15,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 188) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 1 [13,11,12,16,15,11,12,14,14,14,13,14,14,13,13,13,13,15,15,14,15,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 25 [14,17,15,14,14,14,14,11,12,15,13,11,12,14,14,15,14,13,11,12,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 49 [17,14,14,13,14,14,14,12,13,13,14,14,14,14,14,13,12,15,13,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 73 [11,12,15,13,11,12,15,14,15,14,14,11,12,16,14,11,12,13,18,15,14,13,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 97 [12,13,14,15,14,15,17,16,16,13,13,13,14,13,14,13,14,11,12,14,15,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 121 [16,16,15,16,11,12,14,14,11,12,14,15,15,13,13,15,14,12,13,15,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 145 [14,14,13,13,14,13,15,14,14,13,11,12,13,13,11,12,14,15,17,15,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 169 [14,11,12,14,14,14,15,13,14,14,13,13,14,13,14,14,14,15,13,12,14,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 193 [15,15,14,11,12,14,13,11,12,15,15,15,15,13,11,12,15,13,11,12,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 217 [13,14,14,13,15,15,17,15,13,15,13,13,12,17,14,13,13,15,17,14,11,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 241 [11,12,14,14,15,14,15,11,12,14,15,11,12,14,14,14,14,13,14,15,12,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 265 [13,14,14,13,13,12,13,14,13,13,14,14,17,11,12,15,13,11,12,13,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 188 289 [11,12,13,16,11,12,13,13,14,14,15,17,14,13,13,14,15,14,15,15,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 188 313 [14,13,13,14,14,14,11,12,15,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 189) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 2 [14,13,11,13,14,14,13,16,13,11,14,14,14,11,15,14,13,13,13,14,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 26 [14,14,12,14,13,14,13,14,17,12,13,16,15,12,15,11,16,14,13,11,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 50 [14,14,11,14,15,14,11,12,15,13,13,13,14,14,13,12,14,16,14,12,13,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 74 [13,15,12,12,15,18,12,14,11,13,14,14,11,14,14,15,14,14,17,11,14,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 98 [14,14,13,13,14,16,16,13,12,17,16,13,12,15,14,15,13,14,14,12,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 122 [14,11,17,14,12,11,13,14,13,14,15,16,11,13,14,13,11,13,15,12,14,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 146 [13,12,14,14,14,12,15,13,14,13,12,14,12,12,14,14,12,14,11,13,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 170 [12,14,14,14,16,11,14,13,13,11,14,16,14,14,14,12,16,13,12,14,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 194 [15,14,13,13,14,12,12,14,18,12,14,11,13,14,13,11,14,13,13,15,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 218 [15,17,11,13,15,15,13,14,13,13,14,12,13,15,14,12,17,14,14,15,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 242 [14,14,12,14,11,17,15,12,11,16,13,14,13,15,14,11,13,15,13,11,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 266 [14,14,15,12,12,13,16,14,12,13,14,14,13,14,14,12,14,14,15,12,15,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 189 290 [13,11,17,14,13,13,14,14,11,13,14,14,11,14,14,14,13,14,13,14,15,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 189 314 [13,12,14,15,14,13,14,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
