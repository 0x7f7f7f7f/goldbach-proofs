import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS32 : List (Nat × Nat × Nat) := [(7,26880,286),(7,26880,287),(7,26880,288),(7,26880,289),(7,26880,290),(7,26880,291),(7,26880,292),(7,26880,293),(7,26880,294),(7,26880,295),(7,26880,296),(7,26880,297)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS32 : ∀ t ∈ rowsS32, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 286) (u := 108) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 55 [15,12,11,16,15,13,15,14,14,11,13,14,16,11,14,15,13,14,13,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 79 [13,16,12,14,15,13,12,13,14,13,13,14,14,14,13,11,14,14,12,11,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 103 [14,13,11,14,14,13,11,16,14,14,14,12,14,15,13,13,14,14,17,14,15,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 127 [14,14,14,12,14,13,14,13,11,12,14,13,11,13,14,13,14,15,14,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 151 [15,14,15,14,14,14,14,13,13,14,14,16,15,15,14,13,13,14,14,13,13,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 175 [15,11,13,14,13,11,13,15,14,14,13,14,11,13,14,12,11,14,14,13,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 199 [14,12,13,14,15,13,17,14,14,13,14,16,14,12,14,14,14,15,11,14,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 223 [14,15,14,14,14,11,12,14,13,11,14,14,14,14,13,14,14,14,12,14,15,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 286 247 [13,14,13,12,13,14,13,14,14,15,14,11,15,14,14,11,13,13,16,13,15,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 272
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 286 271 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 287) (u := 107) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 56 [13,14,14,12,14,16,11,15,14,14,11,16,15,14,14,14,13,11,13,13,12,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 80 [14,15,14,15,15,12,13,16,14,12,13,15,16,13,16,17,12,12,13,14,12,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 104 [13,13,14,11,15,14,13,15,14,15,11,14,13,14,11,15,15,13,14,13,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 128 [14,12,12,13,15,14,13,14,14,12,12,14,14,12,15,14,11,13,13,15,11,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 152 [14,14,13,11,13,14,12,11,14,14,14,17,13,14,14,12,12,13,14,12,14,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 176 [14,13,12,15,13,13,12,13,15,11,14,13,12,11,13,13,13,14,15,14,11,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 200 [11,15,14,13,14,14,16,15,12,14,14,14,12,15,14,15,14,14,16,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 287 224 [14,16,11,13,14,12,11,17,15,14,15,15,13,11,13,15,14,11,15,15,14,16,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 271
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 287 248 [14,12,12,13,14,12,14,14,14,13,16,15,12,13,13,16,12,15,13,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 288) (u := 106) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 57 [13,12,14,14,15,14,14,14,14,12,13,13,14,15,11,13,14,14,11,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 81 [13,11,13,15,13,11,12,14,16,14,12,15,14,13,16,12,17,15,13,14,13,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 105 [16,13,13,13,14,14,14,11,14,14,14,11,12,17,16,14,12,12,11,13,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 129 [14,13,15,12,14,14,14,13,13,14,15,14,14,13,14,13,13,13,14,15,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 153 [11,15,14,13,11,12,13,15,14,12,14,11,14,15,13,11,12,14,13,16,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 177 [13,15,14,14,13,13,14,14,13,13,15,13,14,14,13,14,14,11,15,14,13,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 201 [13,14,12,12,11,14,15,17,11,12,14,14,14,12,14,14,14,13,14,14,15,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 288 225 [14,13,14,16,17,12,15,14,13,15,11,14,16,13,11,12,14,15,13,12,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 270
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 288 249 [13,11,12,13,14,14,12,15,14,14,13,12,13,13,14,13,15,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 289) (u := 104) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 59 [12,13,14,12,13,16,14,14,12,13,16,14,12,14,15,13,13,15,14,12,13,11,17,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 83 [14,11,15,15,13,15,13,14,11,12,15,14,11,14,14,14,13,13,14,17,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 107 [15,12,15,14,13,12,14,16,15,14,14,13,12,14,11,14,12,13,11,13,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 131 [14,11,12,14,15,11,14,13,14,14,12,14,14,13,13,14,15,17,12,14,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 155 [14,14,13,16,14,12,12,11,15,12,12,11,14,15,14,14,14,13,11,12,13,14,11,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 179 [15,14,14,14,14,14,12,13,13,13,14,12,15,14,12,12,14,14,15,13,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 203 [11,13,12,13,11,14,14,13,15,15,14,11,13,14,15,11,16,14,15,14,13,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 289 227 [13,13,14,13,12,14,15,12,12,13,13,15,13,16,16,12,13,11,17,12,14,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 268
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 289 251 [13,14,16,14,11,14,15,14,11,14,14,15,13,12,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 290) (u := 103) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 60 [13,13,12,11,14,15,16,14,12,12,13,13,14,12,15,15,14,14,15,14,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 84 [14,14,14,17,15,11,15,12,14,11,12,14,15,14,14,12,11,14,13,12,11,16,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 108 [13,14,12,13,13,13,12,13,15,14,14,13,13,13,13,13,14,14,14,15,15,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 132 [14,14,11,12,14,13,15,15,12,11,13,14,12,11,13,14,14,15,13,12,12,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 156 [16,14,15,16,14,13,13,13,14,14,14,15,15,14,15,11,15,13,12,11,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 180 [14,12,11,14,13,12,11,16,15,14,14,12,12,13,13,13,12,14,15,15,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 204 [13,14,13,14,14,14,16,13,11,14,13,13,11,13,14,13,15,15,12,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 290 228 [13,14,16,14,12,12,13,12,16,12,16,17,13,14,13,13,14,14,14,13,15,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 267
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 290 252 [16,11,13,14,13,11,12,14,15,15,14,12,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 291) (u := 102) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 61 [11,14,13,12,14,14,14,11,13,15,14,11,14,15,17,14,13,14,14,13,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 85 [13,14,15,15,14,12,19,13,13,12,15,13,15,11,13,14,12,11,14,14,12,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 109 [11,12,14,15,11,13,13,14,15,15,13,15,14,13,13,14,14,14,13,16,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 133 [13,14,12,13,14,14,11,15,15,12,11,18,14,12,14,15,15,11,14,14,14,11,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 157 [14,15,14,15,14,14,15,14,13,15,13,16,14,14,15,12,14,13,13,12,16,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 181 [13,17,12,11,16,15,12,13,13,14,11,13,13,15,11,14,14,15,14,13,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 205 [14,15,13,16,16,14,14,14,12,15,13,12,12,15,15,13,11,14,14,12,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 291 229 [16,14,15,11,14,14,20,11,13,15,16,14,13,14,14,12,13,13,14,14,13,14,18,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 266
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 291 253 [14,12,14,15,13,12,13,14,14,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 292) (u := 101) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 62 [14,13,14,14,11,14,13,14,11,15,14,13,14,15,14,11,14,15,15,11,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 86 [12,15,14,14,13,13,12,15,16,14,12,17,14,14,15,13,12,15,13,17,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 110 [13,11,13,14,13,14,15,14,11,13,15,13,11,15,13,12,12,13,14,16,14,14,19,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 134 [15,16,15,12,14,14,15,17,13,12,15,14,13,17,11,15,15,17,11,14,13,13,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 158 [12,11,17,14,14,11,14,14,17,12,12,13,17,13,14,13,12,17,15,15,12,18,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 182 [15,12,14,18,15,13,14,11,15,16,15,11,19,14,14,15,14,13,11,12,14,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 206 [15,13,12,14,16,13,14,14,13,12,14,13,14,12,14,17,13,15,12,13,15,13,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 292 230 [11,14,15,15,11,13,14,13,14,15,12,11,13,15,15,11,16,15,13,12,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 265
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 292 254 [14,16,12,14,14,13,12,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 293) (u := 99) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 64 [14,14,12,13,16,13,14,15,12,14,15,11,12,14,12,11,15,15,13,12,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 88 [15,14,11,13,14,13,14,14,13,13,14,14,14,14,16,14,13,13,15,14,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 112 [14,12,12,13,11,12,15,13,11,13,14,15,12,12,14,11,12,16,14,11,15,14,18,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 136 [12,13,14,14,13,13,14,15,13,15,13,15,12,12,14,14,14,13,12,14,16,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 160 [13,11,14,14,13,12,13,14,11,12,15,14,11,13,13,14,14,12,12,15,13,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 184 [14,14,14,14,14,13,12,15,17,14,15,12,14,15,11,12,13,12,11,16,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 208 [15,11,12,14,12,11,14,14,14,14,14,13,15,13,13,13,15,14,14,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 293 232 [14,14,13,14,12,13,16,11,12,13,13,11,14,15,15,12,12,14,11,12,15,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 263
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 293 256 [14,13,15,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 294) (u := 98) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 65 [14,13,12,13,13,13,13,15,13,12,12,13,13,12,15,15,14,14,15,11,15,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 89 [15,14,14,15,14,13,11,13,14,14,11,16,14,14,14,12,16,15,12,12,12,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 113 [14,15,12,13,13,14,12,13,14,13,15,14,11,16,12,13,11,15,15,14,15,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 137 [13,15,14,11,15,14,14,13,12,13,14,12,12,15,16,15,13,14,16,12,12,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 161 [13,15,15,15,13,11,13,15,12,11,16,14,13,15,16,15,11,12,14,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 185 [15,12,14,15,14,12,13,14,15,14,16,15,12,14,12,15,12,14,16,14,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 209 [13,13,11,15,14,15,14,16,12,11,12,15,15,11,14,14,14,15,12,13,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 294 233 [14,15,13,14,15,12,12,13,15,12,15,14,14,15,15,11,14,13,12,11,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 262
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 294 257 [14,13,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 295) (u := 97) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 66 [14,11,15,12,15,14,13,14,13,14,15,15,15,14,14,15,15,14,12,12,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 90 [13,14,14,11,13,12,13,11,14,12,15,13,14,13,11,15,12,12,11,14,12,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 114 [13,13,12,13,13,15,16,16,14,14,16,13,13,14,15,14,13,13,15,15,11,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 138 [11,13,12,15,14,13,14,11,13,12,13,11,14,12,15,14,13,14,13,13,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 162 [15,19,15,14,14,14,14,13,14,14,13,13,16,11,14,12,13,11,13,12,13,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 186 [11,13,12,13,11,13,12,16,16,13,14,13,15,13,14,14,15,14,14,15,15,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 210 [12,13,14,13,16,14,11,14,12,12,11,15,12,13,14,14,15,11,14,12,13,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 295 234 [14,13,13,14,14,13,14,12,12,14,16,15,14,14,15,15,16,13,14,13,13,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 261
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 295 258 [16,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 296) (u := 95) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 296 68 [13,12,14,12,11,12,16,14,11,13,14,13,14,13,14,14,12,13,12,15,15,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 296 92 [16,13,13,14,14,12,13,15,14,12,11,16,16,14,11,14,14,15,15,14,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 296 116 [13,11,13,16,14,13,12,14,14,14,13,12,14,16,14,12,14,14,13,13,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 296 140 [13,13,12,11,14,14,14,11,15,14,13,12,14,14,11,13,14,14,11,15,14,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 296 164 [14,15,13,15,12,13,14,14,12,13,14,12,13,13,16,12,14,13,14,12,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 296 188 [11,14,14,14,13,14,14,11,13,15,14,11,14,13,14,13,12,13,14,15,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 296 212 [14,12,13,14,15,15,14,14,12,13,15,15,12,11,14,15,13,11,14,14,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 259
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 296 236 [11,12,15,15,11,14,12,14,13,13,14,14,13,13,12,13,16,12,12,12,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 297) (u := 94) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h69 : y < 93
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 297 69 [16,11,13,13,13,11,15,15,12,14,14,15,11,12,17,14,11,14,14,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 297 93 [13,15,15,15,13,14,13,13,13,14,13,17,15,13,13,15,17,13,11,14,14,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 297 117 [15,12,14,15,12,11,15,16,13,11,14,15,12,15,13,14,12,14,14,14,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 297 141 [13,15,12,14,13,15,15,14,14,12,13,11,13,13,14,11,13,15,12,13,17,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 297 165 [17,13,11,15,13,12,13,13,13,12,13,12,14,13,16,15,14,14,12,16,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 213
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 297 189 [14,14,13,13,11,14,13,15,11,15,14,12,14,16,15,11,12,16,13,11,15,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h213 : y < 237
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 297 213 [13,13,12,13,17,15,14,13,15,17,14,13,13,13,14,14,14,15,15,15,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h237 : y < 258
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 297 237 [14,11,13,14,12,14,17,12,11,16,13,13,11,15,15,12,14,13,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
