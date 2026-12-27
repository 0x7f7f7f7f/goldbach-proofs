import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS7 : List (Nat × Nat × Nat) := [(7,26880,84),(7,26880,85),(7,26880,86),(7,26880,87),(7,26880,88),(7,26880,89),(7,26880,90),(7,26880,91)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS7 : ∀ t ∈ rowsS7, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 84) (u := 143) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h20 : y < 44
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 20 [14,12,12,13,14,14,12,17,14,13,12,14,15,14,12,14,14,12,13,11,14,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h44 : y < 68
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 44 [14,14,14,17,14,13,11,13,15,14,11,15,14,14,14,13,14,14,15,15,13,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 68 [14,15,13,12,13,15,13,14,15,15,12,13,11,15,12,14,11,15,14,13,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 92 [12,14,14,11,14,14,15,13,13,14,14,12,13,14,15,13,12,14,14,12,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 116 [13,14,13,12,13,11,14,12,14,11,13,17,13,16,14,14,11,13,14,15,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 140 [13,13,14,14,13,13,15,15,15,12,16,15,13,12,12,14,13,13,15,16,12,14,11,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 164 [12,13,11,15,15,14,13,14,12,11,13,16,15,11,15,16,16,13,13,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 188 [14,14,12,15,14,13,12,13,14,15,13,17,13,12,13,11,14,12,13,11,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 212 [13,13,11,12,13,13,11,14,16,13,13,12,14,13,14,14,15,14,14,12,13,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 236 [13,14,13,13,14,15,12,13,11,16,12,13,11,16,15,13,14,15,13,11,13,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 84 260 [15,15,14,15,16,13,14,14,14,13,14,15,12,14,15,14,12,13,14,17,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 307
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 84 284 [14,11,13,12,14,11,14,14,12,13,16,13,11,14,13,18,11,14,14,13,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 85) (u := 144) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h19 : y < 43
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 19 [13,15,12,11,14,13,14,17,12,12,15,15,12,12,15,14,15,14,14,14,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h43 : y < 67
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 43 [13,13,13,15,14,11,12,13,16,11,13,13,15,15,15,12,11,15,14,12,11,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h67 : y < 91
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 67 [16,12,12,13,14,12,12,14,16,15,16,14,12,14,13,13,12,14,15,13,15,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 91 [15,12,11,14,15,15,13,16,12,11,14,14,12,11,14,15,16,15,15,12,13,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 115 [14,14,14,14,13,14,13,13,12,13,13,16,14,15,14,11,12,13,14,11,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 139 [13,12,11,14,14,12,11,13,13,14,14,13,12,13,15,15,12,14,15,15,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 163 [12,14,13,14,14,15,15,14,11,15,16,13,11,13,13,14,14,14,12,11,14,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 187 [14,14,14,14,12,12,13,13,12,12,14,15,14,15,13,14,12,13,14,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 211 [13,11,13,12,13,11,15,15,15,15,14,12,11,13,13,12,11,15,14,15,16,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 259
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 235 [15,16,12,14,15,13,15,14,12,14,14,14,12,14,15,15,15,13,11,12,13,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 283
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 259 [15,13,16,14,12,11,13,15,12,11,16,16,15,14,13,12,15,14,12,12,14,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h283 : y < 307
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 85 283 [13,13,14,13,13,13,13,14,15,14,15,11,12,15,15,11,12,17,13,14,13,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h307 : y < 308
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 85 307 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 86) (u := 144) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h19 : y < 43
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 19 [12,11,15,13,12,14,14,16,11,13,16,13,11,13,16,15,17,15,14,14,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h43 : y < 67
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 43 [14,12,16,14,14,13,12,13,14,12,12,15,14,14,11,14,14,12,11,14,16,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h67 : y < 91
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 67 [13,11,13,16,13,11,14,17,13,15,13,13,13,16,13,13,14,15,13,16,13,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 91 [13,14,13,12,13,15,14,11,14,16,12,11,14,15,12,15,14,14,11,12,13,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 115 [14,14,15,14,15,13,13,13,13,13,17,12,14,13,17,16,12,15,14,13,12,15,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 139 [11,16,15,12,11,13,14,12,14,14,16,11,12,14,13,11,12,16,14,16,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 163 [15,14,13,13,13,15,14,16,12,12,14,14,12,12,15,14,14,11,14,14,12,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 187 [12,17,14,16,11,14,14,16,11,15,17,14,14,12,17,14,13,13,13,14,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 211 [13,13,12,13,14,12,12,14,14,16,11,15,14,12,11,15,13,12,14,15,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 259
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 235 [14,11,12,14,14,15,14,16,14,13,13,15,14,13,13,16,14,17,13,12,13,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 283
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 259 [14,14,13,11,15,14,12,11,14,13,12,13,13,16,11,12,13,14,11,14,14,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h283 : y < 307
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 86 283 [14,14,12,13,13,14,13,15,17,15,15,13,12,13,15,14,12,15,14,13,11,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h307 : y < 308
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 86 307 [11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 87) (u := 145) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h18 : y < 42
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 18 [14,13,15,15,14,13,15,11,14,14,13,11,14,14,16,14,14,13,11,13,15,16,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h42 : y < 66
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 42 [14,13,12,14,16,15,12,15,12,12,12,13,13,12,16,13,13,15,14,14,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 66 [11,15,16,13,11,17,13,13,16,13,14,11,14,14,14,11,13,14,14,12,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 90 [14,13,12,13,15,14,12,13,14,13,13,14,13,14,14,13,15,11,15,13,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 114 [14,14,14,13,11,14,14,15,11,15,16,14,12,12,14,13,14,14,14,12,14,13,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 138 [13,15,14,13,13,14,14,14,14,13,11,15,15,15,11,15,14,13,14,15,13,11,18,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 162 [13,11,14,15,17,12,13,15,14,14,13,15,12,15,15,15,12,13,13,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 186 [13,15,14,11,15,14,13,11,13,13,13,14,13,12,11,13,16,15,11,15,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 210 [13,14,14,16,14,12,13,14,15,12,15,14,14,14,13,13,14,13,14,14,11,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 234 [11,13,13,14,14,13,13,11,13,14,14,11,13,14,13,12,14,14,15,14,14,18,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 282
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 258 [15,16,12,13,15,13,15,14,14,16,13,13,15,11,13,13,12,11,12,15,12,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h282 : y < 306
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 87 282 [11,13,14,12,11,15,16,14,12,13,14,14,15,14,14,12,13,14,13,12,16,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h306 : y < 309
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 87 306 [15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 88) (u := 145) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h18 : y < 42
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 18 [12,14,14,16,14,13,13,13,13,15,14,13,15,12,15,13,11,12,14,13,11,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h42 : y < 66
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 42 [12,14,14,11,12,16,14,11,13,14,14,15,14,13,14,12,14,14,14,14,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 66 [12,12,14,16,14,15,12,15,14,11,12,13,13,11,14,14,14,12,15,14,11,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 90 [11,14,13,14,14,12,13,13,13,13,13,14,14,14,13,13,16,13,14,13,16,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 114 [13,14,11,12,14,14,11,14,14,13,12,14,14,11,12,14,13,11,14,15,15,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 138 [13,15,13,13,16,16,14,14,13,15,13,13,14,13,14,13,12,14,14,11,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 162 [16,16,15,12,14,14,11,12,13,13,11,14,13,14,14,13,14,15,14,14,13,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 186 [13,15,14,13,16,15,15,15,14,12,14,13,11,12,14,13,11,13,14,14,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 210 [12,14,14,11,14,14,15,14,13,14,15,13,14,13,14,14,13,14,13,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 234 [14,14,12,14,13,11,12,14,15,11,13,14,14,12,14,14,11,12,14,15,11,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 282
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 258 [14,12,12,13,13,14,13,14,14,14,13,12,14,14,14,16,14,13,14,12,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h282 : y < 306
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 88 282 [13,13,11,14,13,15,12,13,14,11,12,14,15,11,15,14,13,15,13,14,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h306 : y < 309
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 88 306 [14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 89) (u := 146) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h17 : y < 41
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 17 [11,14,15,14,15,12,14,15,13,12,13,16,16,13,14,16,12,12,14,15,12,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 65
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 41 [16,13,11,14,14,13,11,14,15,16,14,14,13,11,14,13,13,11,14,14,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 65 [14,15,12,14,15,14,13,14,13,12,12,14,14,12,16,16,14,14,12,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 89 [13,17,14,13,14,13,11,13,17,13,11,14,14,14,14,12,12,14,12,12,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 113 [13,16,12,12,13,15,12,15,14,13,14,13,11,14,12,15,11,14,14,13,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 137 [13,15,13,11,13,14,14,15,12,17,14,12,12,13,14,14,14,18,14,12,12,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 161 [14,17,14,17,14,11,13,13,12,11,14,17,14,14,14,13,11,12,14,17,11,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 185 [14,12,13,15,13,12,14,14,14,14,14,13,12,16,12,14,12,14,14,13,14,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 209 [14,12,11,15,13,13,14,15,14,11,12,14,12,11,13,14,14,13,12,14,18,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 233 [14,13,13,17,14,12,13,13,14,12,12,13,14,15,15,11,14,13,12,11,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 281
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 257 [16,13,11,15,13,13,11,14,14,14,13,12,14,13,14,12,13,13,14,15,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 305
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 89 281 [13,14,12,14,15,16,13,13,11,16,13,12,11,15,14,14,15,15,14,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h305 : y < 310
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 89 305 [15,14,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 90) (u := 146) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h17 : y < 41
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 17 [12,14,17,14,14,11,14,12,13,11,14,12,13,15,13,14,16,12,14,14,13,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 65
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 41 [15,13,14,13,13,14,15,16,13,14,16,11,13,12,13,11,13,12,13,13,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 65 [12,13,11,14,12,14,16,14,16,14,13,15,13,13,14,15,14,17,14,13,12,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 89 [14,14,14,14,11,13,12,13,11,12,12,15,17,14,15,11,14,12,13,11,14,12,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 113 [15,14,13,14,13,14,13,14,14,14,14,16,14,14,14,13,15,13,13,14,14,11,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 137 [15,11,12,12,16,16,13,13,11,13,12,13,11,14,12,19,14,14,17,14,13,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 161 [19,15,15,15,20,14,12,16,13,14,17,14,14,20,11,14,12,13,11,13,12,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 185 [15,11,12,12,15,11,15,12,14,14,14,13,15,13,14,13,14,15,14,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 209 [13,13,13,13,15,15,15,11,14,12,13,11,13,12,16,14,17,16,11,12,12,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 233 [12,13,13,14,14,14,14,13,12,13,14,17,14,16,14,13,14,15,14,14,15,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 281
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 257 [11,14,12,13,11,14,12,14,14,14,14,11,13,12,13,11,14,12,15,14,13,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 305
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 90 281 [14,14,13,13,15,15,16,13,14,14,13,12,15,14,13,16,14,11,14,12,13,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h305 : y < 310
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 90 305 [13,14,18,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 91) (u := 147) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h16 : y < 40
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 16 [14,14,13,12,11,14,16,12,11,13,16,13,13,14,13,11,13,14,13,11,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 64
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 40 [12,14,14,15,14,12,14,14,13,12,13,14,13,13,14,13,12,13,14,14,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 64 [14,11,13,16,15,12,15,14,11,13,14,17,11,13,14,13,13,13,14,16,17,14,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 88 [15,13,12,14,12,13,15,13,13,12,13,13,14,12,11,16,15,12,11,13,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 112 [15,11,13,16,14,11,13,14,16,13,13,15,17,13,13,12,15,14,14,12,14,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 136 [14,14,12,14,14,18,12,11,13,15,13,11,15,14,14,14,15,14,11,14,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 160 [13,15,15,14,15,15,14,13,12,14,14,13,12,14,15,13,14,14,15,12,13,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 184 [11,18,14,13,11,13,13,13,15,14,13,11,13,14,15,11,13,14,17,15,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 208 [14,12,14,15,14,12,16,14,16,13,14,14,12,12,15,15,12,11,13,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 232 [15,13,12,14,11,13,16,15,11,14,18,15,14,13,14,14,14,14,12,17,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 280
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 256 [15,12,15,15,13,12,14,13,13,12,11,14,14,14,11,14,14,14,13,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 304
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 91 280 [14,11,14,15,14,13,12,14,13,13,14,12,14,14,14,12,13,13,14,14,16,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h304 : y < 311
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 91 304 [15,13,12,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
