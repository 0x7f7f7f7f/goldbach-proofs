import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS28 : List (Nat × Nat × Nat) := [(7,26880,247),(7,26880,248),(7,26880,249),(7,26880,250),(7,26880,251),(7,26880,252),(7,26880,253),(7,26880,254),(7,26880,255)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS28 : ∀ t ∈ rowsS28, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 247) (u := 140) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h23 : y < 47
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 23 [13,14,14,13,13,14,15,11,13,15,14,11,12,15,14,13,12,17,11,13,15,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h47 : y < 71
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 47 [21,14,13,12,15,14,15,12,13,14,15,13,14,14,14,14,13,15,14,14,14,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h71 : y < 95
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 71 [11,14,15,14,11,12,14,13,14,12,14,11,12,14,14,11,12,12,14,15,12,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 95 [13,13,14,18,12,14,14,14,14,12,14,14,12,13,14,14,13,11,14,14,16,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 119 [13,14,12,15,11,15,15,16,11,12,14,14,13,12,15,14,14,13,14,14,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 143 [13,14,15,14,13,13,13,14,14,15,11,15,14,15,11,12,16,14,13,12,17,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 167 [15,11,12,15,14,16,12,16,14,13,13,13,14,14,15,13,14,14,14,14,16,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 191 [13,14,15,11,14,14,14,11,12,15,16,15,12,15,11,13,14,16,11,12,15,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 239
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 215 [14,14,14,13,12,14,14,12,13,14,14,14,12,17,14,14,14,13,16,13,11,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h239 : y < 263
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 239 [11,12,13,14,12,12,13,11,13,14,13,11,12,14,15,13,12,15,15,13,13,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h263 : y < 287
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 247 263 [14,14,13,13,13,13,15,13,13,12,16,14,16,11,13,14,22,11,12,14,16,14,12,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h287 : y < 304
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 247 287 [11,14,14,16,11,12,13,15,14,12,15,14,14,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 248) (u := 140) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h23 : y < 47
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 23 [13,15,15,12,14,13,13,12,13,16,14,14,15,14,12,14,11,14,12,13,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h47 : y < 71
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 47 [15,14,12,11,13,14,15,11,13,15,14,13,12,13,12,13,13,17,14,14,12,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h71 : y < 95
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 71 [12,12,14,13,16,14,13,12,15,11,15,12,13,11,12,13,13,15,14,13,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 95 [11,15,14,14,12,13,14,14,14,14,14,14,13,12,13,14,14,12,14,15,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 119 [12,12,11,13,12,13,11,13,15,14,15,15,15,11,13,16,14,11,15,15,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 143 [13,15,17,15,14,15,12,13,16,12,12,13,15,14,13,19,14,12,15,11,15,12,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 167 [14,20,13,13,15,14,11,12,15,14,11,15,14,15,17,16,14,14,14,13,13,15,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 191 [14,15,13,12,15,15,15,13,15,14,12,14,11,13,12,12,11,14,14,14,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 239
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 215 [13,14,14,11,14,14,13,14,13,14,14,13,12,14,14,15,12,14,14,14,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h239 : y < 263
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 239 [14,13,12,12,14,11,15,12,15,11,14,14,15,14,14,12,11,12,13,15,11,13,14,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h263 : y < 287
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 248 263 [14,14,12,14,12,13,13,16,14,12,15,13,14,12,12,14,15,14,13,13,12,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h287 : y < 304
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 248 287 [12,13,11,13,15,13,13,15,13,11,13,13,14,11,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 249) (u := 139) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 24 [15,14,14,14,12,13,14,14,12,15,16,15,13,13,13,13,12,14,12,13,14,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 48 [11,12,14,12,11,13,15,14,14,15,12,11,13,13,12,11,13,13,13,16,14,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 72 [15,12,14,14,13,16,12,15,14,12,14,13,13,15,15,15,14,11,12,13,12,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 96 [14,15,14,12,11,14,13,12,11,14,14,13,14,12,12,13,13,13,12,14,15,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 120 [16,13,13,13,14,13,14,14,14,14,11,13,13,13,11,13,15,14,15,16,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 144 [12,11,14,15,13,14,13,12,13,15,14,12,14,15,13,14,16,13,14,12,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 168 [14,15,13,11,13,15,14,11,13,13,14,15,14,12,11,13,14,12,11,15,16,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 192 [12,13,14,14,12,14,14,13,14,14,13,13,13,13,15,14,15,13,15,14,11,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 216 [11,12,13,14,14,13,12,11,13,13,12,11,14,15,14,14,15,12,12,14,12,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 240 [15,15,13,13,13,12,14,15,12,15,13,13,14,11,15,14,14,11,13,15,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 249 264 [11,13,13,12,11,15,14,14,16,13,12,12,13,12,12,13,14,17,14,13,12,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 303
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 249 288 [14,13,13,15,15,16,11,13,14,14,11,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 250) (u := 138) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 25 [14,12,11,12,16,14,11,12,14,16,15,13,15,15,13,12,13,14,14,12,15,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 49 [12,14,14,12,12,15,15,14,11,14,15,12,11,14,14,12,15,13,14,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 73 [14,13,14,15,13,13,15,15,12,14,17,14,14,15,14,14,14,12,13,14,12,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 97 [14,11,15,15,12,11,15,14,12,14,18,15,11,13,13,15,11,14,14,14,16,14,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 121 [13,13,15,16,16,14,14,14,19,14,12,13,15,13,12,14,14,14,11,13,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 145 [13,12,14,15,15,11,15,13,13,11,14,14,14,16,14,14,14,16,14,15,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 169 [14,14,13,12,14,14,15,12,15,16,13,11,14,14,12,11,14,13,12,13,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 193 [16,14,11,14,20,14,14,13,15,15,16,13,13,13,17,13,15,13,14,13,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 217 [12,15,17,13,11,14,15,12,11,16,15,12,14,13,14,11,12,13,13,11,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 241 [13,13,18,13,12,15,16,14,13,15,14,14,13,12,13,14,13,12,14,14,15,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 250 265 [12,11,15,13,12,14,15,16,11,12,14,13,11,14,14,15,16,12,14,13,14,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 302
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 250 289 [15,14,15,15,14,12,12,13,15,12,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 251) (u := 138) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 25 [11,13,14,14,11,13,13,13,15,14,13,11,14,15,15,11,13,16,14,12,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 49 [14,14,12,13,15,14,12,14,13,14,14,13,13,13,14,15,14,11,14,14,13,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 73 [13,13,14,14,11,17,18,14,11,14,14,13,12,13,13,17,14,14,13,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 97 [14,14,14,14,13,14,15,13,16,13,11,17,14,14,11,13,13,13,17,16,13,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 121 [14,11,14,15,14,12,14,14,15,14,13,14,12,15,14,14,12,15,13,13,14,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 145 [14,13,14,11,15,14,14,11,14,13,14,13,13,12,11,15,15,13,11,13,16,16,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 169 [13,13,13,14,13,12,13,14,15,12,13,13,14,15,15,14,14,14,13,15,11,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 193 [11,14,13,14,16,13,13,11,14,15,14,11,13,14,13,12,13,15,17,13,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 217 [14,17,12,14,15,13,15,14,13,13,13,13,13,11,13,14,14,11,13,13,14,17,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 241 [11,13,14,14,11,13,17,17,12,14,14,14,13,14,14,12,13,14,14,12,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 251 265 [13,13,14,13,13,13,11,14,15,13,11,13,14,13,15,14,14,11,13,15,13,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 302
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 251 289 [13,12,13,13,15,13,13,13,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 252) (u := 137) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 26 [12,14,14,13,14,12,14,14,11,12,14,13,11,14,16,14,12,13,14,11,12,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 50 [15,14,15,13,13,16,13,13,13,14,15,16,15,13,15,13,12,13,14,14,12,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 74 [14,11,12,14,14,11,15,13,13,12,12,15,11,12,14,16,11,14,13,15,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 98 [14,14,14,14,15,13,14,13,15,13,15,15,13,14,14,12,13,14,11,12,13,12,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 122 [14,13,12,14,14,11,12,15,15,11,15,14,13,14,13,13,13,13,15,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 146 [13,15,13,14,16,14,15,14,12,14,14,11,12,13,13,11,13,17,14,12,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 170 [14,13,11,13,15,13,15,13,13,15,13,14,13,14,14,13,15,13,14,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 194 [15,12,16,15,11,12,13,14,11,13,14,12,12,12,14,11,12,14,14,11,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 218 [16,14,15,13,13,14,16,14,14,14,13,13,12,12,14,15,13,14,12,15,14,11,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 242 [12,11,14,14,16,12,13,14,11,12,14,13,11,14,12,13,14,13,12,14,16,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 252 266 [16,14,13,13,13,15,13,14,15,13,16,12,15,14,11,12,14,14,11,14,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 301
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 252 290 [13,11,12,14,13,11,14,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 253) (u := 137) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 26 [12,13,15,15,14,14,14,12,13,13,14,12,14,15,14,15,14,11,14,14,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 50 [14,14,14,14,11,13,15,13,11,15,14,15,15,12,13,15,12,12,13,14,14,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 74 [12,13,13,14,12,15,16,14,15,14,11,14,14,12,11,14,15,13,16,14,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 98 [14,11,14,14,14,15,12,15,14,12,12,13,13,17,13,19,15,12,16,13,12,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 122 [15,14,13,11,14,15,13,11,13,15,14,13,14,14,11,13,14,13,11,13,15,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 146 [13,15,13,12,14,14,15,15,14,15,12,12,13,15,12,14,15,14,16,13,11,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 170 [11,15,13,15,16,14,13,11,13,16,14,11,15,14,15,14,12,14,13,14,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 194 [14,15,14,12,13,15,14,12,13,14,16,15,14,11,12,14,15,11,15,19,14,18,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 218 [11,12,14,16,11,16,13,14,14,12,13,14,14,12,13,14,15,14,15,14,12,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 242 [12,13,15,13,15,15,11,13,14,13,11,14,15,15,14,13,14,11,12,15,13,11,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 253 266 [14,15,12,14,15,14,12,14,13,13,14,14,14,12,13,14,14,12,13,15,14,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 301
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 253 290 [14,14,13,11,14,14,13,15,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 254) (u := 136) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 27 [13,12,15,15,14,14,14,14,12,14,13,16,13,15,13,14,16,13,14,14,14,15,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 51 [15,11,14,12,12,11,12,12,12,15,14,13,11,12,12,13,11,13,12,14,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 75 [15,15,12,12,13,15,14,13,14,15,14,14,13,14,15,13,14,13,11,14,12,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 99 [12,14,14,14,14,11,14,12,13,11,14,12,16,14,14,15,14,14,13,13,14,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 123 [16,14,13,14,13,16,15,13,15,16,14,11,13,12,14,11,12,12,14,14,13,16,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 147 [12,13,11,15,12,13,14,14,13,13,14,13,14,13,14,14,16,14,14,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 171 [13,14,14,14,11,16,12,14,11,12,12,15,14,14,14,11,12,12,13,11,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 195 [16,13,15,15,13,13,14,13,15,15,14,15,13,13,13,14,13,15,14,14,15,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 219 [14,11,13,12,14,13,14,13,11,13,12,14,11,14,12,14,14,14,15,13,14,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 243 [13,13,14,15,13,12,12,15,15,13,14,13,15,14,11,14,12,13,11,12,12,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 254 267 [12,11,12,12,12,11,14,12,16,14,15,15,13,14,14,13,15,13,13,15,13,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 300
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 254 291 [12,13,13,13,13,15,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 255) (u := 135) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 28 [14,15,14,11,13,15,14,11,14,14,14,13,12,13,14,15,14,12,14,16,13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 52 [13,15,15,13,12,14,14,15,12,11,14,14,14,11,12,13,13,14,14,13,11,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 76 [11,13,13,16,15,13,14,16,14,15,12,16,13,13,12,14,14,12,13,15,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 100 [15,12,11,14,14,12,11,14,15,14,13,15,14,11,12,15,14,11,13,14,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 124 [14,13,13,12,14,13,13,12,14,16,13,13,14,16,12,12,13,14,12,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 148 [14,14,13,13,17,14,11,14,13,14,11,14,14,15,15,13,15,16,14,13,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 172 [12,13,17,13,14,13,13,12,14,14,14,12,11,14,14,12,11,15,14,13,14,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 196 [14,14,14,11,14,13,13,13,12,13,14,13,14,12,14,16,12,12,14,15,13,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 220 [12,12,14,13,12,11,16,15,14,11,13,15,13,12,13,13,11,13,14,15,11,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 244 [13,13,15,15,13,14,12,16,15,12,12,13,14,14,13,13,12,12,13,14,13,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 255 268 [14,13,11,14,15,15,13,14,15,11,13,15,14,11,13,15,14,13,12,14,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 299
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 255 292 [13,15,13,12,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
