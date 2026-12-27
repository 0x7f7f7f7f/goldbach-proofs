import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS4 : List (Nat × Nat × Nat) := [(7,26880,56),(7,26880,57),(7,26880,58),(7,26880,59),(7,26880,60),(7,26880,61),(7,26880,62),(7,26880,63),(7,26880,64),(7,26880,65)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS4 : ∀ t ∈ rowsS4, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 56) (u := 124) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h39 : y < 63
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 39 [16,13,13,14,12,11,13,15,12,11,13,15,14,13,14,14,13,12,14,14,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h63 : y < 87
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 63 [15,12,13,14,13,12,13,15,15,15,12,11,14,13,12,11,13,15,13,13,14,12,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 87 [15,12,11,14,17,15,15,13,14,13,14,13,14,14,14,14,16,12,12,14,15,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 111 [16,14,14,12,11,15,14,12,11,14,14,14,13,14,12,11,15,19,12,11,14,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 135 [13,14,13,12,12,13,14,14,13,14,16,12,13,13,13,12,14,14,15,15,12,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 159 [12,11,14,13,14,13,13,12,11,13,14,12,11,15,15,13,14,12,14,14,13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 183 [14,14,14,13,12,12,14,13,13,13,14,15,14,12,11,20,15,12,11,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 207 [12,11,14,15,12,11,13,14,15,15,13,14,15,14,12,12,16,13,13,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 255
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 231 [13,13,15,15,17,14,12,11,16,12,12,11,14,13,13,15,13,12,11,13,14,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h255 : y < 279
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 56 255 [16,16,14,12,13,14,14,12,15,15,14,13,13,14,14,12,14,13,13,14,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h279 : y < 288
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 56 279 [11,15,14,12,11,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 57) (u := 125) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 38 [12,14,14,14,11,13,15,13,11,14,14,14,15,15,14,11,13,15,13,11,15,13,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 62 [14,16,12,16,13,14,12,13,13,13,16,14,14,12,15,15,13,12,14,14,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 86 [13,11,12,14,14,16,14,15,11,12,14,14,11,14,13,14,14,13,14,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 110 [14,15,14,14,13,14,12,17,14,14,12,15,14,15,11,13,15,14,11,12,15,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 134 [13,11,12,13,14,11,13,14,15,16,14,14,12,13,13,12,12,14,14,14,14,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 158 [15,14,15,12,16,14,15,11,15,14,16,11,15,15,13,14,14,14,11,12,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 182 [14,15,15,14,14,12,14,13,12,12,13,13,16,15,16,12,12,14,15,13,12,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 206 [11,13,14,17,11,13,14,14,14,15,14,11,14,13,14,11,13,14,13,14,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 230 [14,12,12,16,13,15,13,14,12,12,13,15,13,12,14,13,13,11,13,15,15,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 57 254 [15,14,14,14,11,13,13,15,11,15,14,14,17,13,15,12,13,16,13,12,13,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 289
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 57 278 [14,13,12,14,15,13,12,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 58) (u := 125) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 38 [15,15,14,15,14,14,14,13,13,12,14,15,13,11,14,13,14,11,14,14,12,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 62 [11,15,13,15,11,12,14,15,12,13,14,16,13,12,14,14,12,13,16,14,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 86 [13,12,13,14,14,15,11,15,16,14,11,13,15,14,12,14,15,11,14,13,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 110 [14,12,13,14,14,13,12,15,15,14,15,16,14,15,14,12,14,12,14,13,15,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 134 [13,14,13,11,14,14,14,12,13,14,11,12,14,14,11,15,15,14,12,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 158 [13,15,14,13,14,13,14,14,13,16,13,13,13,14,14,13,11,14,15,15,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 182 [12,13,13,11,13,14,14,11,13,14,14,12,14,14,15,13,13,12,13,12,14,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 206 [15,13,15,15,12,13,13,14,13,11,14,14,13,11,14,14,13,12,15,13,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 230 [11,13,15,15,12,15,14,14,14,12,13,16,14,13,14,13,15,13,12,14,13,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 58 254 [14,13,11,16,14,12,11,15,14,16,12,15,14,11,12,13,14,11,13,14,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 289
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 58 278 [14,12,13,13,14,14,13,15,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 59) (u := 126) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 37 [14,14,15,14,13,13,14,14,14,12,12,14,14,12,13,15,14,13,14,15,12,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 61 [12,14,14,11,14,14,14,14,15,12,11,13,15,14,11,13,15,13,15,13,16,17,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 85 [14,13,12,15,15,13,12,13,15,13,14,13,14,12,13,14,11,12,15,13,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 109 [14,13,13,11,13,14,16,11,14,13,13,13,13,13,13,13,15,14,15,12,14,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 133 [13,14,13,15,13,13,12,13,13,11,12,14,13,11,14,13,14,13,15,13,11,13,18,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 157 [11,14,14,14,15,14,15,14,15,13,13,14,12,15,17,14,12,13,15,14,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 181 [14,14,11,12,14,13,11,14,14,16,14,14,14,11,14,15,14,11,15,13,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 205 [13,13,13,13,13,12,15,13,14,12,13,13,13,14,13,14,12,14,15,11,12,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 229 [13,13,13,14,15,14,11,13,15,16,11,14,14,14,14,18,15,13,16,13,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 59 253 [16,13,12,12,15,14,14,14,13,12,13,13,11,12,15,14,11,15,13,13,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 290
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 59 277 [13,13,12,11,14,14,14,14,14,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 60) (u := 127) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h36 : y < 60
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 36 [14,12,14,11,12,12,14,11,13,13,13,14,12,13,13,13,12,14,15,14,14,17,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 60 [13,13,14,14,14,14,16,15,14,11,12,14,13,11,14,13,13,15,12,14,11,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 84 [11,13,15,14,14,12,13,15,13,12,13,14,17,15,15,15,13,12,13,14,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 108 [14,14,11,14,14,12,11,14,14,14,13,12,16,11,13,12,13,11,14,14,16,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 132 [14,13,12,15,14,14,13,14,14,14,12,13,13,14,18,14,14,16,13,11,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 156 [15,13,14,14,12,14,11,12,12,14,11,13,13,14,16,12,14,14,12,12,14,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 180 [17,13,14,13,12,13,13,13,14,14,14,15,11,13,14,14,11,14,15,14,14,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 204 [13,12,15,11,14,14,14,14,12,12,13,13,12,13,14,14,16,14,14,13,14,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 228 [16,15,17,14,13,11,13,15,13,11,14,14,15,14,12,12,11,13,12,14,11,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 276
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 60 252 [13,12,13,13,12,12,13,15,15,13,13,14,14,13,13,16,15,17,14,14,15,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h276 : y < 291
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 60 276 [14,14,11,14,14,14,13,12,14,11,12,12,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 61) (u := 128) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h35 : y < 59
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 35 [13,17,11,13,12,12,11,15,12,13,13,13,13,11,15,14,13,11,13,15,16,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 59 [13,13,14,14,15,15,14,15,15,14,12,15,14,13,12,14,14,18,16,11,13,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 83 [14,12,14,14,13,14,11,13,14,13,11,15,15,14,15,14,13,14,12,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 107 [14,15,14,12,14,13,14,12,15,14,14,14,11,14,12,12,11,13,12,14,14,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 131 [13,16,13,11,16,14,15,17,13,14,14,12,13,16,14,13,14,15,14,14,12,15,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 155 [12,16,13,13,14,11,15,12,15,11,15,12,14,14,13,15,11,13,18,16,11,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 179 [14,14,14,15,13,12,13,14,13,17,16,14,15,12,13,15,13,12,16,15,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 203 [12,12,11,13,12,14,13,14,15,11,13,14,13,11,14,15,14,14,13,14,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 227 [13,14,16,14,16,15,12,13,14,13,12,13,14,13,14,11,14,12,15,11,14,12,15,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 275
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 61 251 [14,13,11,13,14,15,11,13,15,15,13,15,16,13,13,13,14,14,14,13,15,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 292
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 61 275 [13,14,15,12,13,13,14,14,11,15,12,12,11,13,12,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 62) (u := 129) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 34 [12,14,15,13,16,14,13,15,12,13,15,14,11,14,14,13,11,12,13,15,14,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 58 [13,15,12,11,14,14,12,15,12,13,15,13,13,12,13,14,13,12,14,14,17,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 82 [13,15,13,15,15,11,14,14,13,11,15,14,14,14,14,16,11,13,17,12,11,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 106 [15,13,15,14,14,15,12,13,15,15,12,15,15,14,13,14,14,14,13,13,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 130 [17,14,11,13,13,15,16,13,14,11,13,13,12,11,14,13,12,13,13,14,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 154 [16,14,14,12,15,16,15,16,14,13,13,15,15,15,15,11,13,14,16,11,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 178 [13,14,11,13,13,12,11,14,13,12,13,14,15,15,13,13,12,14,17,13,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 202 [14,13,13,13,13,13,15,15,11,16,16,13,11,16,13,13,15,13,15,11,14,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 226 [17,13,12,15,13,13,13,14,16,12,14,14,13,12,16,16,14,15,14,13,14,14,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 62 250 [13,11,13,14,14,11,13,13,15,14,12,16,11,14,14,12,11,15,14,12,16,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 293
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 62 274 [14,12,12,13,14,14,12,14,15,14,12,15,14,14,15,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 63) (u := 129) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 34 [13,13,13,14,14,14,14,15,13,15,16,14,12,13,16,14,13,12,14,14,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 58 [14,11,14,13,12,13,14,15,11,14,13,15,11,13,13,13,15,13,20,15,14,12,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 82 [14,13,14,14,13,15,15,13,15,14,12,14,15,15,11,14,15,12,11,15,15,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 106 [13,11,13,16,15,11,13,15,14,15,13,14,14,15,14,14,16,13,13,14,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 130 [14,17,13,12,14,14,14,11,15,15,13,11,13,14,12,12,13,14,11,13,16,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 154 [15,14,13,16,14,14,13,13,13,19,14,14,13,14,14,15,13,14,15,16,12,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 178 [11,13,14,12,11,14,14,12,13,15,15,11,14,13,13,11,13,17,14,13,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 202 [13,13,15,13,13,15,14,13,14,15,14,16,14,12,15,15,13,11,13,16,16,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 226 [12,12,16,14,11,15,16,14,11,13,16,14,15,15,13,14,13,13,14,13,17,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 63 250 [19,14,16,14,13,14,12,15,14,13,11,15,14,14,11,14,13,12,13,14,13,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 293
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 63 274 [14,11,14,13,15,13,12,13,15,15,13,15,14,14,13,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 64) (u := 130) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 33 [12,11,14,16,14,11,16,15,15,12,12,14,13,12,13,14,16,13,14,16,12,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 57 [12,13,16,14,14,13,14,11,15,14,14,11,15,14,13,13,15,14,11,14,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 81 [18,13,12,13,15,15,12,15,14,16,12,15,13,12,14,13,13,12,14,14,15,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 105 [11,14,17,13,11,14,14,14,15,16,13,11,12,13,14,11,14,16,14,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 129 [13,15,13,14,14,14,12,14,13,12,12,13,15,14,14,14,13,11,13,13,15,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 153 [14,14,13,13,11,14,13,12,11,14,15,14,12,12,13,13,12,13,14,14,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 177 [15,13,14,12,14,14,14,14,15,13,11,12,14,13,11,13,14,13,13,15,14,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 201 [14,11,13,15,14,12,14,14,12,12,14,16,15,14,14,14,12,13,18,14,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 225 [16,13,13,11,13,14,13,11,14,15,12,15,14,15,11,15,15,13,11,14,17,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 64 249 [14,13,12,13,15,14,14,14,16,12,13,14,15,12,14,13,14,14,15,14,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 294
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 64 273 [11,15,13,14,15,14,13,11,13,13,12,11,15,15,15,12,14,15,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 65) (u := 131) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 32 [11,12,14,13,11,12,14,15,13,13,15,11,12,14,12,11,12,18,13,15,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 56 [12,12,13,14,18,14,16,14,14,14,14,14,13,15,14,15,14,11,12,14,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 80 [14,14,15,14,11,12,13,15,11,12,14,16,14,12,13,15,12,13,12,14,14,14,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 104 [14,14,15,13,15,14,13,14,13,14,11,12,14,15,11,12,15,17,14,13,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 128 [15,11,12,13,14,14,12,14,17,14,12,13,13,14,15,15,14,15,14,12,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 152 [16,14,14,11,12,14,15,11,12,14,14,17,14,13,11,12,16,14,11,12,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 176 [13,14,16,12,13,15,14,15,16,13,14,13,12,14,17,13,12,14,13,14,11,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 200 [11,12,14,14,13,17,15,11,12,16,14,11,12,13,13,14,13,13,15,13,16,13,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 224 [14,13,14,14,12,13,12,16,13,12,14,15,14,11,12,15,14,11,12,14,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 272
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 65 248 [11,12,16,14,11,12,14,15,14,15,13,14,14,13,13,14,15,13,17,14,14,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 295
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 65 272 [14,14,13,16,14,17,11,12,12,14,11,12,16,14,13,15,14,11,12,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
