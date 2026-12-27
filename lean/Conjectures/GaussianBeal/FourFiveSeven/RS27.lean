import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS27 : List (Nat × Nat × Nat) := [(7,26880,238),(7,26880,239),(7,26880,240),(7,26880,241),(7,26880,242),(7,26880,243),(7,26880,244),(7,26880,245),(7,26880,246)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS27 : ∀ t ∈ rowsS27, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 238) (u := 145) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h18 : y < 42
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 18 [14,15,14,13,14,15,15,14,12,14,14,15,15,11,15,15,12,11,14,14,12,17,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h42 : y < 66
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 42 [11,13,16,12,11,15,15,12,14,15,13,14,13,14,14,13,15,14,14,14,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 66 [13,12,13,15,14,14,11,14,13,12,11,13,13,12,15,13,13,11,14,14,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 90 [12,16,13,13,17,12,13,13,14,13,13,15,16,14,13,14,14,14,12,13,14,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 114 [13,18,12,11,14,13,12,14,13,12,11,15,15,12,11,16,16,12,14,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 138 [14,13,14,14,14,14,15,13,13,15,12,13,14,15,14,14,11,18,16,12,11,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 162 [13,13,14,11,13,16,12,11,15,17,12,14,13,15,14,14,12,15,14,13,15,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 186 [13,13,13,13,13,13,14,13,13,11,15,16,12,11,16,16,12,12,14,13,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 210 [11,17,14,12,14,15,14,14,12,14,14,13,13,13,15,15,13,13,13,14,13,12,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 234 [14,16,11,14,14,12,11,14,13,12,14,14,15,11,13,14,12,11,13,14,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 282
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 258 [14,12,13,14,13,15,14,14,14,13,15,13,13,13,14,14,14,16,14,11,16,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h282 : y < 306
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 238 282 [16,14,12,14,15,17,11,13,13,12,11,15,15,12,15,15,13,14,12,13,15,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h306 : y < 309
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 238 306 [14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 239) (u := 145) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h18 : y < 42
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 18 [13,14,15,15,18,13,13,12,13,14,14,12,14,13,13,13,15,14,12,15,13,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h42 : y < 66
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 42 [14,12,11,13,13,15,13,16,13,11,13,15,14,11,13,17,14,13,13,12,14,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 66 [12,13,14,14,12,13,14,13,14,15,12,12,13,13,15,11,16,15,14,11,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 90 [13,14,11,15,14,14,11,14,14,13,13,14,14,16,14,14,18,12,14,13,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 114 [13,13,14,12,12,13,14,13,11,15,14,12,11,12,16,16,13,14,13,11,14,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 138 [14,14,13,15,13,13,15,13,15,15,12,13,13,13,12,15,13,13,13,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 162 [14,11,14,14,13,11,14,14,13,13,13,15,11,13,14,14,11,16,15,13,15,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 186 [14,13,13,12,14,14,14,12,14,14,13,15,15,12,12,12,13,16,11,14,13,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 210 [14,14,13,14,13,11,14,13,13,11,17,14,14,15,13,13,14,13,13,14,12,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 234 [12,14,13,13,14,14,12,12,13,15,15,11,15,14,14,11,12,16,14,13,13,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 282
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 258 [14,13,11,15,13,13,14,12,14,14,14,17,14,12,13,15,14,12,14,15,13,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h282 : y < 306
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 239 282 [12,12,14,13,11,14,14,16,11,13,15,14,14,14,14,11,13,13,14,11,13,14,17,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h306 : y < 309
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 239 306 [15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 240) (u := 144) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h19 : y < 43
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 19 [11,12,14,13,11,14,14,13,12,13,15,14,12,13,15,13,14,13,18,15,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h43 : y < 67
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 43 [13,12,15,15,15,16,11,14,13,13,11,15,14,14,12,13,15,11,12,15,13,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h67 : y < 91
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 67 [13,12,12,14,14,12,15,13,14,17,13,15,14,13,14,13,16,13,15,16,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 91 [14,14,13,11,13,15,13,12,13,14,11,12,14,13,11,14,14,14,12,13,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 115 [15,14,14,13,14,14,14,14,14,14,13,17,15,15,14,12,11,15,15,13,11,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 139 [12,13,15,11,12,13,14,11,15,13,15,12,13,15,14,12,13,12,14,17,12,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 163 [13,13,16,13,12,18,14,12,13,11,14,15,13,11,15,14,15,12,14,14,11,12,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 187 [11,15,14,13,12,13,16,15,12,12,14,15,15,17,13,14,14,13,14,14,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 211 [16,13,11,13,15,14,11,14,14,14,12,14,14,11,12,13,14,11,14,15,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 259
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 235 [13,12,14,15,14,15,15,13,15,14,13,13,14,16,14,17,14,13,16,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 283
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 259 [14,15,14,12,13,15,11,12,15,14,11,13,14,15,12,14,14,13,12,15,15,16,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h283 : y < 307
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 240 283 [13,13,13,12,13,15,17,14,14,14,15,13,11,14,15,14,11,13,14,14,12,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h307 : y < 308
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 240 307 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 241) (u := 144) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h19 : y < 43
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 19 [12,12,11,12,15,16,15,14,15,11,14,13,13,11,14,16,14,15,13,14,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h43 : y < 67
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 43 [13,16,14,14,14,12,13,14,14,12,13,14,14,15,13,11,12,15,12,11,12,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h67 : y < 91
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 67 [15,13,11,13,15,13,11,13,15,14,14,14,13,15,12,12,13,14,15,14,16,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 91 [13,12,12,15,14,15,14,15,11,12,13,12,11,12,17,15,15,15,12,11,13,12,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 115 [14,14,13,14,14,14,13,13,12,13,13,14,13,15,15,12,15,16,14,12,14,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 139 [14,11,12,12,12,11,12,14,14,13,15,15,11,15,14,13,11,14,13,15,15,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 163 [19,14,15,14,15,15,14,14,12,14,14,15,12,15,16,14,14,14,11,12,12,12,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 187 [14,14,14,15,13,11,13,15,15,11,16,15,14,14,13,14,12,14,13,14,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 211 [14,12,12,12,14,12,12,16,15,16,17,11,12,12,13,11,12,16,14,15,13,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 259
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 235 [14,13,11,15,15,14,15,13,13,12,12,15,13,14,14,14,15,14,12,13,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 283
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 259 [15,13,14,16,11,12,12,16,11,12,14,15,13,14,14,11,13,13,14,11,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h283 : y < 307
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 241 283 [14,14,14,13,15,13,13,15,13,15,13,12,13,13,13,12,15,14,16,15,15,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h307 : y < 308
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 241 307 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 242) (u := 143) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h20 : y < 44
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 20 [13,14,15,14,15,15,11,15,15,12,11,13,14,14,14,13,16,11,13,12,14,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h44 : y < 68
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 44 [14,13,13,13,15,13,12,13,16,14,12,18,14,13,13,15,14,13,13,14,15,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 68 [14,14,12,11,13,15,14,12,15,14,11,14,12,14,11,14,12,14,15,13,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 92 [14,14,15,12,15,15,16,13,13,13,15,15,16,13,16,16,11,14,14,13,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 116 [14,14,14,11,13,12,14,11,13,12,14,13,12,16,14,13,12,12,14,15,12,14,16,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 140 [13,13,14,16,12,14,14,15,15,11,14,13,13,11,12,14,14,13,15,16,11,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 164 [11,15,12,15,15,13,13,14,12,12,14,14,14,12,15,15,14,13,12,15,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 188 [15,14,11,15,14,12,11,14,13,15,12,14,13,11,14,12,14,11,14,12,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 212 [14,13,12,13,14,14,12,15,15,13,15,16,15,13,13,14,15,15,15,11,15,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 236 [13,14,14,13,15,13,11,13,12,14,11,13,12,14,15,12,14,15,14,12,12,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 242 260 [15,15,15,13,13,13,14,16,14,13,14,17,11,13,15,13,11,13,15,14,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 307
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 242 284 [13,12,13,11,13,12,15,14,13,13,14,13,12,12,15,16,12,15,15,14,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 243) (u := 143) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h20 : y < 44
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 20 [13,13,14,13,14,14,13,14,14,14,12,14,13,14,12,11,13,13,13,11,14,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h44 : y < 68
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 44 [14,12,11,13,13,14,11,13,13,14,14,13,13,15,12,15,15,13,13,13,16,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 68 [14,13,13,12,13,15,14,12,11,15,16,13,11,14,12,13,14,14,12,11,13,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 92 [13,15,14,15,13,13,13,13,16,17,13,14,13,15,13,13,12,12,16,14,12,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 116 [12,11,14,14,15,11,14,12,14,14,14,12,11,13,15,17,11,16,14,14,13,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 140 [13,15,13,14,14,13,17,14,12,15,13,15,15,12,15,14,13,12,11,15,16,12,11,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 164 [12,12,15,15,12,11,14,13,16,11,15,15,13,16,12,14,18,13,13,14,14,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 188 [14,14,14,14,14,15,12,17,16,14,12,11,14,13,14,11,13,12,15,13,14,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 212 [14,14,11,13,15,12,12,14,14,15,14,14,14,17,15,13,14,14,13,16,14,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 236 [15,14,14,12,11,13,14,14,11,14,12,14,15,15,12,11,14,15,14,11,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 243 260 [13,14,15,14,14,13,16,15,12,15,14,13,13,13,14,13,12,14,14,13,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 307
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 243 284 [16,11,13,12,14,14,14,12,11,13,14,13,11,14,14,13,13,13,14,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 244) (u := 142) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h21 : y < 45
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 21 [12,14,14,14,12,14,14,14,14,13,17,12,14,13,12,12,14,15,14,15,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h45 : y < 69
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 45 [12,14,14,11,16,15,15,13,13,14,11,14,13,14,11,15,14,12,14,13,15,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h69 : y < 93
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 69 [13,15,15,13,12,13,14,13,12,14,14,13,13,14,13,13,11,15,14,13,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 93 [17,13,14,11,12,15,14,11,13,14,12,13,13,13,12,13,13,16,13,14,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 117 [13,12,15,14,13,14,14,14,14,11,13,14,13,11,13,14,13,13,13,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 163
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 244 141 [11,14,14,12,15,14,13,12,14,13,14,13,14,13,12,15,14,12,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 244) (y := 163) (n := 17) gsOK [⟨1351,1351,81,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 164 [13,14,15,11,12,14,15,11,13,14,14,13,14,13,11,13,14,15,11,13,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 188 [13,12,13,13,14,14,14,13,12,13,13,14,12,14,13,13,14,13,14,15,11,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 212 [11,14,14,14,15,13,14,11,13,14,13,11,14,14,12,14,15,12,12,13,14,17,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 236 [13,12,13,13,16,12,13,13,13,14,13,14,14,11,13,13,14,11,13,15,16,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 244 260 [11,16,13,14,11,14,15,12,14,13,13,12,13,14,14,16,15,15,12,13,13,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 306
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 244 284 [13,13,15,13,16,14,11,12,13,13,11,17,14,14,14,13,14,11,13,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 245) (u := 141) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h22 : y < 46
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 22 [13,11,12,16,14,11,15,15,15,15,14,14,13,16,12,14,14,14,13,15,17,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h46 : y < 70
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 46 [15,14,13,14,14,14,15,11,15,14,13,11,14,14,13,14,16,14,11,12,17,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 70 [16,15,15,12,14,17,12,15,13,15,15,14,14,15,13,12,14,13,13,15,14,13,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 94 [11,15,14,12,11,13,14,14,13,15,13,11,13,14,13,11,14,14,14,14,12,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 118 [13,12,14,16,13,13,14,13,12,12,15,15,14,13,15,15,15,11,13,16,17,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 142 [13,14,13,13,11,12,14,14,11,14,15,14,15,13,13,14,12,13,13,15,14,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 166 [13,14,12,13,14,13,15,14,15,13,11,14,14,12,11,13,14,14,14,13,14,11,17,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 190 [13,11,15,15,15,13,13,16,16,12,12,13,14,14,14,15,14,12,14,12,15,16,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 214 [14,14,14,11,13,14,14,11,13,15,14,14,14,14,11,12,14,16,11,17,14,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 262
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 238 [14,14,13,12,14,15,14,13,15,16,13,16,12,18,14,12,15,15,16,14,11,14,17,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h262 : y < 286
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 245 262 [11,14,16,13,13,14,14,11,14,13,15,11,15,14,13,14,13,13,15,13,13,14,18,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h286 : y < 305
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 245 286 [14,14,14,13,12,15,13,13,13,15,16,15,16,11,14,15,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 246) (u := 141) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h22 : y < 46
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 22 [13,13,12,11,14,13,13,13,13,15,11,13,13,13,11,14,16,13,13,14,15,15,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h46 : y < 70
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 46 [15,13,12,15,15,15,15,13,13,12,13,14,14,12,15,15,11,13,15,14,11,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 70 [14,14,14,11,16,14,14,11,15,15,13,15,14,14,13,12,13,14,13,12,14,16,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 94 [13,15,12,14,13,15,12,14,14,11,13,13,12,11,13,13,15,16,16,13,11,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 118 [11,14,15,14,14,14,13,15,12,12,14,13,12,14,15,13,13,12,13,12,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 142 [14,14,11,13,13,13,11,13,13,13,14,15,14,11,15,13,13,11,17,15,14,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 166 [17,12,14,13,16,12,14,16,14,14,14,14,12,14,14,14,12,14,14,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 190 [13,12,14,14,15,13,11,13,13,12,11,15,14,14,14,14,16,14,12,14,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 214 [15,15,15,14,14,12,12,14,13,12,13,14,11,15,13,13,11,15,13,15,12,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 262
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 238 [14,14,14,11,14,13,14,15,14,15,16,12,13,13,15,12,13,14,13,14,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h262 : y < 286
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 246 262 [15,14,12,15,15,11,14,13,14,11,14,13,15,16,15,15,11,13,15,12,11,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h286 : y < 305
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 246 286 [14,14,15,13,12,14,13,14,12,15,14,14,13,13,14,12,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
