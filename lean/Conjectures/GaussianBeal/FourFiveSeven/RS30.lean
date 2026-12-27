import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS30 : List (Nat × Nat × Nat) := [(7,26880,265),(7,26880,266),(7,26880,267),(7,26880,268),(7,26880,269),(7,26880,270),(7,26880,271),(7,26880,272),(7,26880,273),(7,26880,274)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS30 : ∀ t ∈ rowsS30, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 265) (u := 128) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 35 [13,14,12,13,11,13,12,14,11,15,14,18,13,12,13,14,14,12,13,15,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 59 [13,13,14,14,15,15,15,15,14,13,11,13,13,14,11,14,15,13,14,12,14,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 83 [13,11,14,13,14,16,12,13,15,13,12,13,14,14,15,15,14,15,12,13,14,14,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 107 [15,15,14,11,13,15,13,11,14,14,15,14,12,15,11,12,12,13,11,13,15,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 131 [16,16,14,12,15,14,14,14,16,13,16,12,12,15,13,14,14,16,14,14,11,15,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 155 [11,14,16,16,14,12,14,11,15,12,13,11,13,15,15,14,12,12,15,16,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 179 [14,14,14,16,12,12,15,13,15,14,14,14,15,11,13,15,15,11,14,13,16,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 203 [11,12,12,15,11,13,16,14,14,12,14,15,14,12,13,15,15,17,13,14,13,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 227 [13,16,15,13,14,14,11,13,16,13,11,15,14,14,14,12,14,11,12,12,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 265 251 [15,13,12,13,14,14,12,14,14,15,15,15,15,13,13,13,14,13,14,14,14,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 292
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 265 275 [13,13,13,11,14,17,14,15,12,13,11,13,12,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 266) (u := 127) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h36 : y < 60
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 36 [14,11,13,12,12,11,13,12,14,14,17,13,11,12,14,14,11,13,18,14,15,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 60 [13,13,14,14,14,14,13,13,14,12,12,14,13,12,15,14,14,14,11,12,12,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 84 [12,13,15,16,15,11,13,13,14,11,16,14,14,13,14,14,14,15,12,13,14,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 108 [17,16,12,12,15,13,12,14,14,13,13,11,13,12,12,11,14,12,14,16,15,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 132 [14,14,11,13,16,13,13,13,14,13,12,13,14,16,14,14,14,15,14,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 156 [14,14,15,14,11,12,12,19,11,12,12,14,15,13,14,11,13,14,14,11,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 180 [14,15,13,14,12,14,14,13,14,14,15,13,12,13,14,13,12,16,15,15,14,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 204 [12,11,14,12,14,14,14,14,11,14,15,12,11,15,18,14,14,15,14,13,12,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 228 [14,13,14,14,15,12,13,14,13,12,16,15,15,14,11,14,12,13,11,12,12,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 276
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 266 252 [15,11,13,13,12,11,13,14,13,14,13,14,14,13,13,15,13,13,16,14,17,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h276 : y < 291
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 266 276 [14,12,12,13,17,14,14,11,13,12,12,11,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 267) (u := 126) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 37 [13,13,13,13,12,13,12,14,14,11,13,16,13,11,13,13,14,14,13,15,11,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 61 [11,15,13,12,14,14,14,15,13,14,12,14,15,16,12,13,14,12,14,13,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 85 [15,14,11,14,14,14,11,13,13,14,14,14,13,11,13,14,12,11,14,13,12,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 109 [14,14,13,12,13,13,13,12,15,15,13,13,13,13,13,13,15,13,14,11,15,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 133 [13,14,14,14,14,14,11,13,15,12,11,14,13,12,13,13,13,13,13,13,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 157 [12,14,17,13,14,13,13,14,13,13,18,14,11,16,16,13,11,14,13,14,14,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 181 [13,14,12,11,15,14,12,13,13,13,14,13,13,12,13,16,15,12,13,14,16,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 205 [14,13,14,16,15,11,13,14,14,11,14,13,14,12,14,15,11,14,13,12,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 229 [14,14,14,14,13,13,12,13,14,14,12,14,16,13,13,14,13,14,13,12,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 267 253 [15,13,11,14,13,15,13,13,14,11,13,16,12,11,14,14,12,16,13,13,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 290
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 267 277 [14,15,14,12,14,14,12,13,12,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 268) (u := 125) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 38 [12,14,14,15,14,14,14,13,13,13,15,15,15,12,14,15,14,11,13,15,15,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 62 [12,12,13,15,11,14,14,15,11,14,17,14,15,12,14,14,13,13,13,14,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 86 [14,15,13,14,14,14,12,14,15,15,11,14,14,15,11,13,14,12,13,14,12,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 110 [16,11,13,14,16,13,15,14,15,14,13,14,14,14,14,13,16,14,13,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 134 [13,14,13,11,13,16,12,11,15,14,12,15,15,13,11,14,15,15,11,13,13,16,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 158 [13,14,13,13,14,16,14,13,13,14,14,12,15,15,14,14,12,15,15,13,11,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 182 [11,13,15,12,12,15,13,11,13,14,14,11,13,13,14,13,13,13,15,14,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 206 [14,13,15,14,15,14,15,13,14,12,15,15,13,11,12,14,13,11,14,14,12,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 230 [11,15,15,13,11,14,14,13,14,16,14,14,15,14,14,13,14,13,14,14,13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 268 254 [17,14,12,15,13,14,11,15,14,12,11,15,13,12,15,16,14,11,14,16,14,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 289
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 268 278 [15,13,13,14,14,14,13,16,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 269) (u := 125) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 38 [11,13,15,15,12,13,14,15,12,14,16,15,14,14,13,12,13,15,13,12,13,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 62 [14,14,11,13,14,14,11,16,15,13,14,15,13,11,13,13,12,11,14,15,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 86 [13,12,15,15,16,14,15,14,12,13,16,14,12,14,15,13,14,13,15,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 110 [14,14,14,14,13,15,11,14,14,13,11,14,14,15,12,13,13,13,12,12,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 134 [14,12,14,13,13,12,16,14,13,14,14,13,11,13,15,13,11,14,14,13,16,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 158 [14,16,12,11,14,15,14,12,12,15,14,12,13,14,15,14,14,14,12,14,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 182 [14,14,14,13,15,11,14,14,13,11,14,14,16,14,14,12,11,14,13,14,11,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 206 [12,14,14,13,12,15,14,14,13,13,13,12,13,13,14,12,15,13,14,13,15,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 230 [15,13,11,13,16,14,15,15,16,11,14,14,13,11,14,16,13,12,12,14,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 269 254 [14,13,15,15,12,14,13,13,12,13,14,13,13,15,13,11,13,15,13,11,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 289
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 269 278 [15,14,11,15,13,13,11,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 270) (u := 124) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h39 : y < 63
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 39 [14,13,15,13,11,12,13,14,11,12,14,14,14,13,12,14,13,12,13,13,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h63 : y < 87
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 63 [15,14,12,13,15,13,13,14,16,14,11,12,15,13,11,12,15,14,15,14,12,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 87 [14,11,12,16,15,14,13,13,15,13,12,13,13,14,16,13,14,15,13,13,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 111 [13,14,14,11,12,16,12,11,12,14,15,14,13,13,11,12,15,14,11,12,14,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 135 [13,13,15,12,13,15,15,16,14,15,14,14,13,14,14,13,15,14,14,14,11,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 159 [11,12,15,14,15,14,15,11,12,14,14,11,12,14,14,13,15,14,13,13,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 183 [14,15,15,15,14,12,16,14,14,13,16,15,14,11,12,14,15,11,12,14,13,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 207 [11,12,12,15,11,12,14,14,13,13,13,15,14,14,13,15,14,14,15,14,13,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 255
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 231 [15,14,14,14,15,15,11,12,14,12,11,12,12,14,15,14,16,11,12,13,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h255 : y < 279
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 270 255 [15,14,14,14,15,14,12,13,15,14,14,13,15,14,13,12,14,14,12,14,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h279 : y < 288
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 270 279 [12,14,14,11,12,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 271) (u := 123) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h40 : y < 64
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 40 [16,11,16,14,14,11,14,13,15,14,13,15,11,16,14,13,11,14,14,14,14,15,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 64 [14,12,13,13,13,12,14,15,13,13,14,14,12,12,14,13,12,13,11,14,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 88 [13,13,15,14,15,11,14,14,13,11,14,15,14,13,14,14,14,14,12,17,14,15,12,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 112 [15,14,13,16,14,12,12,15,16,12,13,11,14,14,13,11,13,15,13,15,15,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 136 [15,15,11,14,15,13,14,15,14,14,13,12,15,14,14,12,15,14,13,12,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 160 [13,15,12,17,11,15,14,13,11,13,13,12,14,14,15,11,13,14,15,11,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 184 [13,14,15,13,12,15,16,13,12,15,15,16,13,15,14,12,14,14,14,12,14,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 208 [12,11,13,15,14,14,15,17,11,15,14,18,11,13,14,14,13,14,13,15,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 232 [13,12,16,14,15,13,14,13,12,14,14,14,12,14,11,13,14,12,11,14,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 280
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 271 256 [14,11,13,14,13,11,14,13,15,15,14,13,14,13,12,13,13,15,12,15,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 287
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 271 280 [13,12,13,14,16,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 272) (u := 122) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h41 : y < 65
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 41 [13,15,14,14,16,13,13,14,15,11,13,15,13,11,14,12,14,14,14,12,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 65 [11,14,12,14,15,13,12,13,14,13,13,14,14,14,13,13,14,14,13,14,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 89 [15,15,11,15,16,13,11,13,12,13,15,12,12,11,13,15,17,11,16,12,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 113 [14,13,13,13,14,15,13,16,13,14,13,13,14,14,15,13,16,13,14,11,15,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 137 [14,12,14,13,15,12,11,13,15,14,11,15,12,14,14,14,12,14,14,15,15,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 161 [13,13,13,14,14,14,15,16,15,15,13,13,11,13,13,14,11,16,12,14,16,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 185 [15,14,13,11,14,12,13,14,15,12,13,13,15,13,15,14,14,13,13,14,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 209 [13,14,14,13,14,11,14,14,14,11,15,12,17,15,13,12,11,12,15,13,11,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 233 [16,15,12,15,16,14,14,13,16,13,14,13,13,14,14,14,14,14,14,13,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 281
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 272 257 [15,13,11,13,12,14,14,13,12,11,13,14,13,11,13,12,14,15,13,12,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 286
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 272 281 [15,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 273) (u := 121) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h42 : y < 66
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 42 [14,13,15,17,14,12,14,14,15,12,14,14,13,13,14,16,12,11,13,14,12,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 66 [14,15,13,14,11,12,14,15,11,14,14,14,14,13,14,13,13,12,13,14,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 90 [14,12,12,15,13,13,14,14,16,12,11,14,14,12,11,15,14,14,13,14,15,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 114 [14,11,14,16,13,14,13,13,15,12,13,14,13,15,18,12,14,14,12,12,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 138 [16,15,12,11,14,14,12,11,18,14,17,15,15,13,11,12,14,15,11,14,15,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 162 [14,15,14,13,14,14,16,13,12,15,14,12,12,13,15,15,17,13,17,12,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 186 [11,16,15,16,13,15,14,11,12,13,13,11,17,16,14,13,13,12,15,13,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 210 [13,12,13,13,13,12,16,14,13,13,13,16,12,11,13,14,12,11,15,14,14,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 234 [11,12,14,13,11,14,14,14,13,12,14,14,14,13,14,14,14,14,12,15,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 282
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 273 258 [13,15,13,14,15,12,11,14,14,12,11,15,14,14,14,14,14,11,16,14,14,11,14,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h282 : y < 285
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 273 282 [15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 274) (u := 120) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h43 : y < 67
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 43 [13,14,14,14,15,14,12,12,13,12,12,13,13,17,14,14,14,13,14,13,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h67 : y < 91
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 67 [15,11,15,13,14,11,14,15,17,15,15,14,11,13,14,13,11,13,14,13,16,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 91 [13,12,16,12,15,15,16,13,17,15,13,13,14,14,15,15,15,14,11,13,13,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 115 [14,13,17,16,14,11,13,14,15,11,13,15,15,14,13,15,12,13,12,13,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 139 [13,13,14,15,14,14,13,14,14,14,14,11,14,12,12,11,14,13,14,14,16,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 163 [17,14,11,14,15,14,13,13,13,12,12,12,13,12,14,14,14,14,14,13,13,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 187 [14,14,14,13,11,14,12,13,11,15,13,14,15,15,14,11,15,14,13,11,14,15,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 211 [14,14,12,12,13,14,12,14,15,15,16,14,14,14,13,15,17,14,15,16,15,11,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 259
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 235 [13,11,16,14,16,14,14,13,11,13,13,13,11,14,15,15,17,15,13,12,13,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 283
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 274 259 [16,15,14,15,13,14,13,14,14,13,14,17,13,14,11,12,14,12,11,14,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h283 : y < 284
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 274 283 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
