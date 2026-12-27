import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS8 : List (Nat × Nat × Nat) := [(7,26880,92),(7,26880,93),(7,26880,94),(7,26880,95),(7,26880,96),(7,26880,97),(7,26880,98),(7,26880,99)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS8 : ∀ t ∈ rowsS8, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 92) (u := 147) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h16 : y < 40
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 16 [13,15,13,12,12,14,15,13,14,13,13,14,13,11,13,15,14,11,14,15,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 64
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 40 [11,15,16,13,11,17,14,12,13,13,13,12,15,13,14,15,13,13,17,14,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 64 [16,13,15,13,14,15,11,14,14,13,11,16,15,12,13,13,12,11,14,14,13,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 88 [12,15,13,13,12,13,14,14,14,14,13,16,15,13,12,17,14,14,15,16,15,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 112 [13,13,13,11,16,14,12,13,14,13,11,13,14,14,11,15,13,12,15,16,14,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 136 [15,14,14,15,14,13,14,13,14,14,16,14,14,14,12,14,11,14,13,12,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 160 [13,15,13,11,13,15,13,11,14,14,12,12,14,14,12,13,12,14,14,14,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 184 [13,13,14,16,14,14,16,13,15,11,13,15,16,11,14,15,12,14,13,13,11,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 208 [11,13,15,12,13,14,13,12,13,15,15,15,16,14,13,17,12,13,15,15,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 232 [13,14,11,14,13,16,11,15,15,12,14,14,14,11,12,14,13,11,15,15,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 280
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 256 [12,15,14,14,16,13,15,14,15,14,14,14,17,13,14,16,14,14,16,11,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 304
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 92 280 [14,17,12,14,15,15,11,13,14,14,11,15,13,12,14,15,14,12,13,14,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h304 : y < 311
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 92 304 [15,14,12,12,13,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 93) (u := 148) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h15 : y < 39
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 15 [14,14,15,14,13,16,13,12,14,15,14,14,12,14,14,12,12,13,12,17,14,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h39 : y < 63
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 39 [12,13,13,11,17,16,16,13,14,13,11,13,15,12,11,14,14,13,14,13,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h63 : y < 87
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 63 [14,14,15,14,13,12,14,13,13,12,13,13,14,14,14,15,11,13,14,14,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 87 [14,16,14,11,11,13,13,11,13,14,14,14,13,13,13,13,12,12,18,13,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 111 [15,15,12,15,13,14,15,15,14,11,14,15,13,11,14,14,13,15,14,13,11,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 135 [11,18,14,14,16,15,12,13,14,14,13,14,17,14,15,12,13,14,12,12,14,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 159 [14,13,11,13,13,14,11,14,14,15,16,14,13,11,12,14,13,11,16,14,17,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 183 [13,13,12,16,15,14,14,17,12,13,13,12,12,14,14,15,14,13,14,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 207 [13,15,15,13,14,16,11,15,15,13,11,14,15,14,17,12,12,13,14,14,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 255
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 231 [14,12,14,13,12,12,13,15,14,13,16,14,11,13,13,13,11,15,14,14,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h255 : y < 279
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 255 [13,14,14,11,14,14,16,14,13,13,14,14,13,14,14,14,13,14,12,12,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h279 : y < 303
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 93 279 [13,14,15,15,17,11,14,14,12,11,15,14,14,17,12,13,11,12,14,13,11,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h303 : y < 312
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 93 303 [14,12,13,15,14,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 94) (u := 148) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h15 : y < 39
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 15 [15,14,11,12,14,14,11,12,16,14,13,16,14,14,12,12,14,15,12,16,15,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h39 : y < 63
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 39 [13,15,14,13,14,15,15,14,11,14,14,12,11,13,13,14,14,15,14,11,12,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h63 : y < 87
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 63 [12,13,15,14,13,14,13,12,13,16,15,12,15,15,17,13,13,13,15,14,14,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 87 [15,11,13,13,13,11,14,15,13,17,14,14,11,12,13,14,11,12,14,15,14,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 111 [12,12,13,14,12,15,15,14,14,12,13,15,12,13,14,16,14,13,11,14,15,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 135 [14,13,14,16,14,11,12,14,14,11,12,15,13,14,13,13,14,12,12,15,15,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 159 [13,14,14,14,14,13,13,14,14,14,14,11,15,15,12,11,14,13,13,14,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 183 [14,13,11,12,14,15,14,14,14,15,12,12,15,14,12,13,14,15,14,13,12,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 207 [13,14,16,15,11,13,14,12,11,14,14,15,14,15,14,11,12,14,13,11,12,13,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 255
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 231 [14,15,13,12,13,13,13,12,15,15,15,13,13,13,15,14,14,14,17,16,16,11,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h255 : y < 279
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 255 [13,11,14,13,14,13,16,14,11,12,14,13,11,12,14,15,14,13,13,13,12,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h279 : y < 303
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 94 279 [12,13,15,15,14,13,14,16,13,13,16,14,15,15,11,16,14,12,11,13,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h303 : y < 312
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 94 303 [15,11,12,14,13,11,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 95) (u := 149) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h14 : y < 38
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 14 [15,11,16,14,12,11,12,13,15,14,12,13,11,13,14,13,11,16,14,14,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 38 [13,12,14,13,14,13,13,13,13,13,14,14,12,13,15,13,12,14,11,13,14,12,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 62 [13,16,14,12,14,11,14,16,12,11,15,16,16,15,13,14,14,15,16,14,14,15,20,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 86 [14,15,12,13,14,12,15,13,13,12,13,11,14,15,16,11,12,14,15,13,12,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 110 [18,13,11,15,14,13,14,13,13,13,14,14,14,14,13,13,14,14,13,14,13,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 134 [15,15,12,15,11,13,13,14,11,12,13,14,15,12,13,11,14,14,12,11,16,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 158 [14,14,14,14,17,14,17,13,14,14,14,15,14,15,15,12,12,14,14,12,14,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 182 [13,11,12,13,13,14,12,15,11,16,15,13,11,14,14,13,14,13,14,13,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 206 [14,14,14,14,13,13,14,16,12,14,17,13,12,13,11,13,16,13,11,12,15,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 230 [14,11,13,13,15,11,13,14,12,15,13,14,19,15,14,13,15,15,13,14,14,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 254 [15,12,12,15,13,12,13,11,13,15,13,11,12,12,14,14,12,13,11,13,15,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 302
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 95 278 [14,14,14,14,14,13,13,13,13,12,14,13,14,13,14,13,13,15,12,13,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h302 : y < 313
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 95 302 [11,14,16,14,11,12,12,13,16,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 96) (u := 149) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h14 : y < 38
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 14 [14,12,13,15,14,15,13,13,15,14,11,13,14,13,11,16,13,14,14,14,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 38 [16,11,17,12,14,14,13,12,13,13,14,13,14,18,12,15,13,14,12,12,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 62 [14,13,13,11,14,15,14,11,14,15,15,13,12,14,11,14,13,15,11,15,12,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 86 [12,15,13,15,14,15,13,12,16,15,14,12,13,15,14,13,13,16,17,13,11,13,19,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 110 [11,14,14,15,14,14,14,11,12,15,13,11,12,12,15,16,12,12,15,13,15,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 134 [12,15,15,14,12,13,14,15,13,14,14,15,14,11,15,15,14,11,15,14,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 158 [11,13,13,13,11,14,12,13,14,13,12,14,14,13,13,14,15,12,13,15,16,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 182 [13,14,14,16,14,13,11,14,15,15,11,15,16,14,16,14,16,11,12,15,15,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 206 [14,15,12,12,14,14,14,16,14,14,12,14,19,13,12,13,17,15,14,14,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 230 [14,16,15,11,13,15,13,15,14,16,11,12,16,14,11,16,12,15,14,13,12,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 254 [15,16,14,12,14,15,13,12,13,14,14,13,14,14,14,12,11,13,14,16,11,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 302
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 96 278 [13,14,13,11,13,14,14,11,17,12,15,15,13,12,13,13,13,14,14,15,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h302 : y < 313
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 96 302 [12,13,15,14,13,15,14,16,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 97) (u := 150) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h13 : y < 37
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 13 [16,15,12,12,13,14,14,16,15,15,14,12,14,14,12,12,14,17,16,12,11,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 37 [11,14,15,15,14,14,12,11,14,14,12,11,16,14,14,13,13,14,13,12,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 61 [16,14,13,14,14,12,15,14,14,13,15,14,12,11,14,13,12,11,15,13,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 85 [11,13,14,12,11,14,15,14,14,14,13,16,13,13,13,15,14,15,14,14,12,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 109 [12,13,15,14,15,12,11,13,14,12,11,15,14,15,14,13,12,11,13,14,12,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 133 [17,12,17,14,14,14,15,14,15,13,15,14,15,13,12,14,14,14,13,13,15,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 157 [14,14,12,11,13,14,14,14,14,12,11,13,14,12,11,15,15,14,14,13,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 181 [16,14,16,14,15,13,15,13,14,14,17,12,18,14,15,12,11,14,14,12,11,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 205 [14,15,12,11,14,14,12,11,15,14,15,14,12,13,13,13,12,13,13,15,13,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 229 [13,15,14,13,14,13,15,14,12,11,14,13,12,11,14,13,13,14,15,12,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 253 [11,14,15,14,14,13,16,12,13,13,14,14,16,14,15,13,13,12,13,14,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 301
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 97 277 [15,12,11,14,13,12,11,13,14,15,16,13,12,11,14,14,12,11,15,17,13,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h301 : y < 314
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 97 301 [14,12,13,15,15,15,13,14,13,12,12,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 98) (u := 150) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h13 : y < 37
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 13 [15,13,13,11,15,15,15,16,16,15,12,13,13,13,12,14,13,16,14,14,12,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 37 [14,12,13,17,15,11,14,15,15,11,12,14,19,15,15,14,11,13,13,13,11,18,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 61 [13,14,13,12,14,14,13,12,14,13,14,15,15,14,12,13,14,14,12,13,15,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 85 [14,15,11,16,13,14,14,14,13,11,12,12,13,11,14,14,13,15,13,14,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 109 [12,14,14,15,15,14,14,12,14,15,14,12,15,14,14,11,14,14,15,11,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 133 [14,14,11,13,14,12,11,16,14,14,15,14,14,12,13,13,13,12,15,14,13,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 157 [12,13,14,15,12,15,15,15,11,15,14,14,11,15,15,14,14,13,16,11,13,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 181 [14,14,15,13,13,15,12,12,13,13,12,14,14,13,14,13,12,12,16,13,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 205 [15,11,13,15,13,11,14,13,16,16,13,14,11,15,15,13,11,14,14,15,14,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 229 [13,12,12,12,14,13,14,13,13,15,12,15,13,15,12,15,15,14,11,13,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 253 [16,15,13,13,13,11,14,13,13,11,13,14,13,15,14,17,12,13,13,13,12,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 301
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 98 277 [19,14,12,12,15,15,13,12,15,18,13,11,14,13,13,11,12,14,13,15,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h301 : y < 314
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 98 301 [13,13,11,15,15,15,16,16,15,12,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 99) (u := 150) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h13 : y < 37
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 13 [13,11,13,15,13,12,14,13,11,14,14,13,11,13,15,14,12,14,15,13,14,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h37 : y < 61
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 37 [14,13,14,14,15,13,14,14,14,13,13,13,15,13,11,14,14,13,11,13,17,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 61 [13,11,14,14,13,11,16,14,13,12,14,14,15,13,12,14,15,13,13,14,19,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 85 [13,13,13,14,15,17,13,11,13,15,12,11,15,15,13,12,14,15,11,13,13,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 109 [16,13,12,13,15,15,13,13,16,14,16,13,13,14,15,13,13,14,13,12,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 133 [11,14,15,13,11,14,14,13,12,17,13,11,13,14,13,11,14,14,14,12,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 163
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 7 99 157 [13,14,16,13,13,20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 99) (y := 163) (n := 15) gsOK [⟨1351,1351,-64,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 164 [19,13,13,15,14,13,14,14,14,13,11,14,14,13,11,14,14,13,12,14,17,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 188 [14,11,14,15,13,12,14,13,14,12,12,14,14,14,13,16,14,14,13,15,14,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 212 [15,16,13,11,13,15,12,11,14,13,13,12,15,14,11,14,15,16,11,12,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 236 [17,15,14,13,14,13,14,13,16,19,13,14,13,16,13,12,14,15,14,13,11,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 260 [11,13,13,13,12,14,14,11,13,17,14,11,14,13,13,12,14,15,13,13,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 99 284 [13,15,14,14,13,14,15,15,12,14,13,15,13,11,13,15,14,11,14,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 314
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 7 99 308 [11,14,16,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
