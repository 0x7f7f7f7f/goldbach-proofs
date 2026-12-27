import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS26 : List (Nat × Nat × Nat) := [(7,26880,230),(7,26880,231),(7,26880,232),(7,26880,233),(7,26880,234),(7,26880,235),(7,26880,236),(7,26880,237)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS26 : ∀ t ∈ rowsS26, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 230) (u := 149) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h14 : y < 38
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 14 [14,11,13,15,15,13,14,14,16,13,12,14,14,14,12,14,14,13,17,13,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 38 [14,12,14,11,14,14,15,11,16,13,13,14,15,14,11,14,15,15,11,14,13,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 62 [15,14,13,12,14,15,13,12,13,14,14,17,14,16,12,12,16,13,12,15,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 86 [11,14,13,15,15,14,16,11,13,15,14,11,14,15,13,13,13,14,15,16,12,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 110 [12,14,14,13,12,14,13,12,13,14,14,12,16,11,16,14,14,11,13,13,12,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 134 [11,14,17,13,11,14,15,14,14,17,14,16,13,12,13,15,14,12,13,14,13,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 158 [12,13,13,15,12,15,11,15,13,14,11,15,13,13,14,13,14,11,14,16,14,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 182 [13,17,13,13,16,14,12,14,17,14,12,15,15,14,12,13,13,12,13,14,16,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 206 [13,13,13,11,13,14,12,14,14,13,11,13,15,13,11,15,15,13,13,14,14,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 230 [14,15,14,12,15,14,15,15,14,13,12,13,14,14,12,15,11,14,15,12,11,15,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 254 [14,14,13,11,14,16,14,11,13,14,15,15,13,15,13,14,12,15,15,13,12,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 302
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 230 278 [13,13,15,12,15,14,14,12,14,11,14,14,12,11,13,13,17,13,14,14,11,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h302 : y < 313
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 230 302 [11,14,15,14,13,13,15,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 231) (u := 149) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h14 : y < 38
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 14 [13,12,14,14,14,12,11,14,14,15,11,13,12,13,13,15,12,13,13,14,14,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h38 : y < 62
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 38 [15,15,13,13,12,14,16,14,13,13,13,14,11,12,13,14,11,13,12,13,16,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 62 [13,13,14,11,13,12,14,14,13,12,14,13,14,13,14,14,14,13,14,13,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 86 [14,14,14,13,15,11,13,16,14,11,14,12,13,15,13,12,11,13,15,14,11,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 110 [14,13,12,14,13,13,15,13,14,13,14,13,13,13,14,13,13,14,13,12,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 134 [15,15,11,13,12,14,14,12,12,11,14,15,13,11,13,12,12,14,13,12,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 158 [13,14,13,14,14,13,13,13,14,14,13,13,14,13,15,11,14,13,12,11,13,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 182 [13,12,11,12,14,13,11,13,12,15,16,14,12,14,14,12,13,14,13,14,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 206 [13,13,13,14,15,13,14,13,11,14,14,13,11,14,12,14,15,13,12,11,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 230 [13,12,13,15,14,12,15,13,13,14,14,15,13,13,13,14,14,13,13,14,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 278
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 254 [13,11,13,14,14,11,14,12,14,14,13,12,11,13,15,13,11,14,12,13,13,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h278 : y < 302
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 231 278 [14,14,14,14,15,13,12,14,14,15,15,15,16,14,14,13,14,14,11,16,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h302 : y < 313
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 231 302 [12,16,13,13,12,11,13,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 232) (u := 148) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h15 : y < 39
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 15 [13,16,12,11,13,15,12,11,16,15,15,13,13,13,11,12,15,13,11,14,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h39 : y < 63
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 39 [12,13,13,13,15,14,14,13,12,14,13,12,12,14,14,14,14,14,14,12,11,15,17,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h63 : y < 87
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 63 [11,17,15,16,14,13,14,11,12,14,13,11,13,15,14,14,12,12,13,13,15,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 87 [14,12,13,16,12,12,13,13,13,14,14,14,12,11,16,15,12,11,16,14,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 111 [11,12,14,14,11,14,15,14,13,12,14,13,12,14,16,13,14,14,12,14,13,13,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 135 [13,13,14,14,14,12,11,14,13,12,11,16,13,14,13,14,14,11,12,16,15,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 159 [13,14,12,13,15,14,12,14,13,15,14,12,16,15,12,12,14,14,13,13,14,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 183 [14,13,12,11,14,13,14,13,14,15,11,13,13,14,11,14,14,14,15,13,12,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 207 [13,14,15,14,12,14,13,12,12,15,14,13,14,14,15,12,11,16,15,12,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 255
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 231 [14,14,13,11,12,15,14,11,14,16,15,14,15,14,14,12,12,13,14,16,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h255 : y < 279
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 255 [11,12,14,14,13,15,15,18,12,11,17,15,12,11,14,13,14,13,14,13,11,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h279 : y < 303
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 232 279 [11,14,14,13,15,13,14,14,12,12,14,15,16,13,12,14,15,12,12,14,14,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h303 : y < 312
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 232 303 [15,12,11,15,14,12,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 233) (u := 148) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h15 : y < 39
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 15 [14,19,15,12,13,13,12,13,17,16,15,14,11,14,13,14,11,15,17,15,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h39 : y < 63
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 39 [13,13,14,11,13,14,15,13,13,14,12,14,13,13,12,14,14,15,15,12,14,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h63 : y < 87
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 63 [12,16,14,16,15,11,13,14,12,11,15,15,14,14,15,13,11,12,14,13,11,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 87 [14,12,14,12,13,13,14,12,15,14,14,15,16,13,13,14,16,12,13,15,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 111 [13,15,11,14,15,15,14,15,14,11,14,14,13,11,15,14,13,14,13,14,12,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 135 [12,16,14,15,16,14,13,13,14,13,14,16,15,14,14,11,14,14,12,11,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 159 [15,14,11,14,13,13,11,14,16,14,14,14,12,12,12,14,14,12,14,13,15,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 183 [14,13,13,14,15,15,13,16,11,14,12,15,11,13,13,13,14,14,15,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 207 [14,16,14,15,15,14,12,15,13,14,12,15,14,16,13,12,15,13,13,13,15,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 255
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 231 [16,11,14,13,13,11,13,12,14,15,13,13,11,13,14,12,11,13,15,13,14,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h255 : y < 279
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 255 [12,14,14,12,16,16,14,15,12,12,15,13,13,12,15,15,14,14,11,14,13,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h279 : y < 303
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 233 279 [13,14,16,14,14,11,13,14,13,11,14,14,13,16,18,16,12,13,13,13,12,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h303 : y < 312
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 233 303 [18,14,12,13,14,12,15,19,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 234) (u := 147) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h16 : y < 40
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 16 [15,15,14,14,13,15,14,14,14,14,13,14,14,12,15,15,14,12,14,15,11,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 64
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 40 [11,13,14,13,12,15,14,11,13,13,13,11,16,16,15,14,14,14,15,13,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 64 [13,13,14,15,13,13,12,14,13,13,12,14,14,11,13,13,15,11,14,14,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 88 [11,14,13,14,11,15,13,14,14,14,15,17,14,14,14,13,14,13,13,14,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 112 [12,14,14,12,15,14,11,14,14,13,11,13,14,14,12,18,16,11,16,13,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 136 [13,17,14,13,15,14,12,13,13,14,14,15,14,15,13,14,12,13,13,15,12,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 160 [15,16,13,11,14,15,15,12,15,13,11,15,14,14,11,13,13,15,14,15,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 184 [12,13,15,14,13,17,14,13,14,12,12,13,15,12,15,17,11,13,14,13,11,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 208 [12,14,15,11,14,13,12,11,13,14,14,14,14,14,13,14,13,13,14,17,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 232 [14,15,12,14,13,13,12,14,13,11,13,14,14,11,15,14,14,12,13,13,11,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 280
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 256 [11,13,13,15,13,14,13,13,13,14,13,14,16,14,14,13,16,15,15,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 304
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 234 280 [13,15,11,14,13,13,11,13,14,16,12,15,14,11,14,16,15,11,14,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h304 : y < 311
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 234 304 [14,15,13,13,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 235) (u := 147) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h16 : y < 40
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 16 [13,14,14,11,12,15,15,14,12,14,13,13,14,13,14,12,14,15,15,12,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 64
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 40 [13,14,13,15,12,11,16,14,13,11,13,14,12,13,14,14,11,13,14,14,11,12,14,20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 64 [13,12,14,14,13,12,15,16,12,13,15,14,12,14,13,14,16,14,14,14,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 88 [14,15,11,14,13,13,12,13,15,11,15,13,14,11,12,15,14,13,12,16,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 112 [15,12,12,15,13,12,13,14,15,15,12,14,15,15,14,11,13,14,12,11,16,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 136 [14,14,11,14,14,15,11,12,14,15,13,12,14,17,13,13,18,13,12,14,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 160 [13,13,14,14,14,14,13,13,11,14,15,13,11,13,17,13,14,17,13,11,13,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 184 [12,15,14,14,12,13,14,14,13,14,15,12,12,14,14,12,13,15,16,14,12,15,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 208 [13,11,14,16,12,11,15,14,13,14,14,15,11,14,13,15,11,12,13,14,15,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 232 [12,13,13,14,12,16,14,14,12,14,14,14,13,13,15,14,14,14,11,14,16,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 280
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 256 [15,12,14,13,14,11,14,19,14,11,12,14,14,13,12,13,13,13,12,13,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 304
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 235 280 [15,12,12,16,14,14,13,15,14,13,14,11,15,15,14,11,14,13,13,13,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h304 : y < 311
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 235 304 [15,15,11,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 236) (u := 146) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h17 : y < 41
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 17 [11,13,13,14,15,12,13,11,14,12,14,11,14,15,13,14,14,13,13,13,14,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 65
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 41 [15,15,15,14,13,15,13,14,14,14,15,12,13,11,13,12,12,11,14,13,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 65 [11,15,12,13,11,14,15,13,14,17,13,16,14,15,14,14,17,13,15,13,13,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 89 [15,12,14,14,12,14,11,13,12,13,11,13,13,13,14,12,13,11,13,12,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 113 [16,13,15,14,13,12,13,14,13,15,16,17,13,15,14,13,13,14,14,15,15,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 137 [14,12,12,11,14,14,14,14,12,14,11,14,12,13,11,14,15,14,14,14,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 161 [14,16,17,15,13,13,15,13,14,14,13,13,15,14,12,14,11,14,12,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 185 [14,12,12,11,14,12,15,11,15,16,14,14,14,14,13,16,14,17,15,15,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 209 [13,13,15,14,15,14,14,12,13,11,13,12,13,11,14,13,13,13,12,13,11,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 233 [11,14,14,12,15,14,12,14,14,14,15,13,17,14,13,15,13,15,14,18,14,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 281
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 257 [12,13,11,16,12,14,11,13,13,13,14,12,12,11,13,12,14,11,15,14,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 305
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 236 281 [13,14,15,16,15,15,15,13,14,13,14,14,14,14,13,16,14,12,13,11,13,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h305 : y < 310
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 236 305 [15,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 237) (u := 146) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h17 : y < 41
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 17 [12,15,14,14,14,11,14,14,13,11,12,13,14,13,16,15,11,12,13,13,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 65
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 41 [14,13,12,15,13,12,12,14,14,14,15,14,13,12,14,14,14,12,15,15,15,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 65 [15,12,11,12,15,15,13,14,14,11,12,15,14,11,14,15,14,15,13,12,14,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 89 [15,15,13,15,15,16,12,12,14,16,12,15,15,14,14,11,12,15,13,11,15,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 113 [14,15,11,12,12,15,11,14,14,14,15,13,12,14,14,12,12,17,15,13,15,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 137 [13,14,14,12,14,14,13,14,11,13,15,13,11,14,14,13,13,15,14,11,14,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 161 [13,14,14,14,14,12,13,13,13,12,14,15,14,14,14,14,12,13,15,13,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 185 [14,11,14,13,14,11,12,13,15,13,16,17,11,12,13,14,11,13,15,13,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 209 [12,12,12,15,14,14,14,15,15,12,14,16,12,12,14,14,15,15,11,15,13,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 233 [16,16,14,15,15,11,13,14,14,11,13,15,13,15,13,12,13,15,12,12,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 281
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 257 [15,12,12,12,15,13,12,15,15,15,16,11,13,14,13,11,14,14,16,14,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 305
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 237 281 [13,15,11,14,14,13,14,14,12,14,13,12,12,15,15,14,14,14,12,12,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h305 : y < 310
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 237 305 [14,14,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
