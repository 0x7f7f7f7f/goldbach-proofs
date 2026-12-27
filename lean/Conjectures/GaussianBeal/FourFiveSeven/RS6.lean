import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS6 : List (Nat × Nat × Nat) := [(7,26880,75),(7,26880,76),(7,26880,77),(7,26880,78),(7,26880,79),(7,26880,80),(7,26880,81),(7,26880,82),(7,26880,83)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS6 : ∀ t ∈ rowsS6, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 75) (u := 138) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 25 [12,14,14,13,12,14,13,13,14,15,14,12,14,16,15,11,13,17,13,11,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 49 [13,13,11,14,15,14,11,15,15,13,13,15,13,13,14,15,14,12,15,14,15,12,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 73 [13,15,14,13,12,14,14,14,11,16,14,14,11,13,13,14,13,14,16,11,13,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 97 [15,14,12,13,14,13,15,14,14,15,12,13,15,13,12,15,14,14,13,13,12,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 121 [14,11,14,14,14,11,14,14,15,13,14,13,11,13,14,15,11,14,14,15,15,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 145 [13,13,15,12,15,14,13,12,14,15,14,15,15,13,12,14,14,14,11,13,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 169 [15,15,14,15,13,11,14,14,15,11,15,13,13,14,15,13,15,15,13,13,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 193 [12,13,13,13,16,14,14,12,13,14,14,11,14,15,14,11,12,14,14,14,13,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 217 [15,14,11,15,14,13,15,13,13,14,12,13,15,12,14,15,13,12,15,13,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 241 [12,13,14,15,11,13,14,13,11,13,14,16,13,12,13,11,15,14,15,11,14,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 75 265 [13,15,14,13,15,15,12,14,15,13,12,14,14,13,14,14,13,12,13,17,13,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 302
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 75 289 [13,11,13,16,13,13,13,13,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 76) (u := 138) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 25 [15,14,12,14,15,16,12,13,15,14,15,16,16,15,14,12,14,14,13,15,14,13,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 49 [11,14,15,12,11,15,14,13,12,13,13,11,12,16,14,11,15,16,14,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 73 [12,15,15,13,14,15,14,12,13,12,15,14,14,15,14,15,14,11,13,13,13,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 97 [15,12,16,13,11,12,14,14,11,14,14,15,12,15,14,14,12,14,14,14,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 121 [16,12,16,15,16,13,14,14,14,13,11,14,13,13,11,14,14,14,12,13,15,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 145 [13,11,14,14,14,12,15,14,14,12,13,15,13,13,14,18,15,13,12,14,15,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 169 [14,15,14,11,13,14,16,11,13,14,14,12,14,16,11,12,15,14,11,14,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 193 [14,13,12,13,13,14,14,14,15,15,15,12,15,14,16,14,13,14,14,14,11,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 217 [11,15,14,14,12,14,14,11,12,13,15,11,15,14,14,12,14,13,13,12,14,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 241 [13,13,15,12,14,12,14,15,14,14,15,15,12,11,13,14,13,11,13,15,15,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 76 265 [11,12,14,13,11,14,14,15,12,12,16,14,12,14,17,14,14,15,14,14,13,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 302
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 76 289 [15,15,15,14,15,13,11,15,15,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 77) (u := 139) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 24 [14,14,14,14,11,13,13,13,11,13,15,14,13,15,14,14,15,13,16,13,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 48 [12,13,14,12,12,13,14,14,15,14,11,12,13,15,11,12,14,14,17,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 72 [13,11,15,15,13,15,14,14,14,12,13,14,15,16,15,15,15,12,13,16,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 96 [13,18,14,11,12,13,13,11,12,14,15,14,14,13,11,13,14,14,11,15,14,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 120 [15,13,12,14,13,15,15,14,16,14,12,12,13,13,12,15,15,16,14,14,11,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 144 [11,12,14,14,13,14,14,11,12,14,14,11,17,15,14,16,13,13,14,13,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 168 [13,15,17,12,13,13,12,12,13,14,14,13,14,11,12,12,13,11,12,14,14,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 192 [11,14,14,12,11,14,15,14,15,15,13,14,12,14,15,14,16,14,14,15,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 216 [12,13,13,14,15,14,11,12,13,13,11,12,14,17,14,14,13,11,13,15,13,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 240 [15,15,16,13,14,12,14,14,14,16,14,15,16,12,13,14,14,12,14,14,17,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 77 264 [12,15,13,11,12,14,15,14,14,14,11,12,13,13,11,14,15,14,14,13,15,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 303
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 77 288 [13,15,14,14,15,14,12,14,14,13,12,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 78) (u := 140) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h23 : y < 47
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 23 [14,14,16,11,14,14,13,11,12,13,13,15,17,14,11,13,12,13,11,18,12,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h47 : y < 71
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 47 [14,13,12,12,12,15,13,12,15,14,14,14,12,15,14,13,12,14,15,16,11,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h71 : y < 95
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 71 [11,14,15,14,14,15,14,11,12,12,13,11,13,12,14,14,13,15,16,13,12,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 95 [12,17,14,15,14,13,15,14,14,13,13,15,15,11,13,15,13,11,14,15,14,13,14,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 119 [11,14,12,13,11,15,12,14,15,13,13,15,13,12,12,14,14,12,15,16,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 143 [14,12,14,15,13,15,11,14,14,13,11,13,14,13,14,14,14,11,15,12,14,11,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 167 [14,14,13,14,14,14,12,13,14,14,12,15,14,15,13,12,13,14,12,14,14,15,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 191 [14,13,12,11,13,15,13,13,15,13,11,15,12,13,11,13,12,17,13,14,14,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 239
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 215 [13,16,13,12,15,15,14,14,13,14,16,13,13,15,14,17,11,14,15,13,11,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h239 : y < 263
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 239 [13,13,14,11,14,12,13,11,12,12,13,15,13,14,15,13,12,15,13,15,12,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h263 : y < 287
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 78 263 [12,14,13,16,12,13,14,14,15,11,14,16,12,11,12,14,13,13,16,13,11,17,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h287 : y < 304
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 78 287 [11,14,12,13,17,15,13,14,12,12,13,13,14,12,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 79) (u := 140) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h23 : y < 47
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 23 [13,15,12,15,14,14,14,12,14,14,15,12,11,14,15,13,11,13,12,14,14,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h47 : y < 71
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 47 [14,14,14,11,14,14,13,12,13,13,14,13,13,15,14,14,13,14,14,14,13,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h71 : y < 95
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 71 [12,14,15,13,12,11,13,15,12,11,14,12,14,14,14,12,11,15,15,13,11,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 95 [13,13,14,14,15,14,13,13,16,12,17,14,14,13,14,14,13,12,14,13,13,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 119 [15,14,11,15,12,13,16,14,12,11,13,14,14,11,15,17,13,15,13,14,15,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 143 [13,15,15,15,14,15,15,14,16,13,12,13,14,13,12,11,13,15,12,11,15,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 167 [14,12,11,14,14,13,11,13,15,13,15,15,13,15,15,16,13,14,15,15,15,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 191 [13,17,15,12,13,14,14,12,11,14,15,14,11,15,12,13,15,15,12,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 239
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 215 [14,14,13,14,13,14,18,12,15,14,14,14,16,13,13,13,14,16,16,14,12,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h239 : y < 263
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 239 [12,11,13,14,13,11,14,12,12,15,14,12,11,13,16,14,11,16,15,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h263 : y < 287
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 79 263 [13,13,14,16,13,14,14,13,14,12,14,14,13,12,14,14,13,12,11,14,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h287 : y < 304
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 79 287 [12,13,16,13,12,11,15,14,14,11,13,14,14,15,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 80) (u := 141) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h22 : y < 46
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 22 [13,13,14,12,14,13,14,13,13,14,12,15,14,16,12,13,14,15,14,13,13,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h46 : y < 70
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 46 [15,14,11,14,15,13,13,12,12,11,13,14,13,11,13,15,12,15,13,15,12,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 70 [15,15,13,12,13,13,13,12,14,14,13,14,14,17,16,11,13,15,12,11,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 94 [14,13,11,15,13,13,11,14,14,12,15,14,13,12,14,14,16,14,15,14,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 118 [12,13,13,13,14,14,17,15,11,12,14,14,11,14,14,16,13,13,13,11,13,16,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 142 [14,14,12,13,16,13,12,13,15,13,14,14,14,12,15,14,13,12,15,15,13,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 166 [15,11,14,13,15,11,14,14,14,14,15,13,11,13,15,13,11,14,14,12,15,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 190 [13,13,13,15,14,14,12,14,14,12,12,15,17,14,14,13,14,14,11,15,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 214 [15,14,15,13,14,11,13,13,15,11,14,14,12,14,14,15,12,14,13,12,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 262
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 238 [12,15,14,12,15,17,14,13,13,14,13,11,14,13,14,11,14,16,16,14,14,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h262 : y < 286
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 80 262 [13,15,11,16,14,12,13,14,13,12,12,12,13,13,15,13,12,13,16,12,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h286 : y < 305
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 80 286 [14,15,14,14,11,15,14,16,11,13,13,14,14,14,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 81) (u := 141) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h22 : y < 46
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 22 [13,11,13,14,15,11,13,14,14,14,13,14,14,13,12,14,14,15,15,14,18,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h46 : y < 70
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 46 [15,13,13,15,14,14,13,11,12,12,12,11,14,13,15,14,15,13,11,13,15,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 70 [14,14,15,14,15,14,12,12,13,15,14,14,15,14,13,12,12,13,13,13,17,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 94 [11,13,13,12,11,14,14,13,14,16,13,11,13,13,14,11,15,15,14,14,13,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 118 [12,13,14,15,14,14,15,15,12,13,14,13,13,14,15,14,15,11,13,15,13,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 142 [14,13,18,14,11,13,15,15,11,14,15,14,15,13,14,13,13,12,13,14,15,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 166 [13,12,14,13,14,14,15,14,16,13,11,15,15,14,11,13,17,13,13,14,13,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 190 [14,11,15,13,15,14,13,13,14,13,12,15,16,14,13,15,14,13,12,12,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 214 [14,15,16,11,14,14,13,11,13,15,14,13,13,14,11,12,14,13,11,13,14,14,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 262
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 238 [13,14,12,12,13,13,15,14,14,15,13,12,12,14,15,13,16,13,14,15,11,13,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h262 : y < 286
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 81 262 [11,14,16,14,15,14,14,11,12,12,12,11,14,14,13,15,13,13,15,12,14,14,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h286 : y < 305
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 81 286 [16,16,14,14,12,13,13,13,14,13,13,14,14,11,15,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 82) (u := 142) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h21 : y < 45
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 21 [11,14,14,14,11,12,13,14,13,15,13,11,14,13,16,11,14,15,14,17,13,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h45 : y < 69
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 45 [13,14,15,12,15,14,14,13,14,16,12,14,13,16,12,15,14,11,14,13,13,11,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h69 : y < 93
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 69 [14,14,14,12,11,13,15,12,11,14,16,13,15,13,14,14,12,13,14,13,12,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 93 [14,12,13,12,14,14,14,12,14,14,11,14,13,13,11,14,15,13,14,15,16,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 117 [12,11,16,15,14,15,16,15,14,12,14,15,12,12,13,14,15,15,13,13,12,16,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 141 [12,15,15,11,13,13,13,11,13,14,14,15,16,15,11,14,14,13,11,13,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 165 [13,14,12,13,14,14,12,16,15,16,14,14,13,12,13,14,14,12,15,15,11,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 213
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 189 [11,13,14,16,16,14,14,11,12,15,14,11,13,15,15,15,14,15,15,12,12,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h213 : y < 237
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 213 [15,16,13,14,16,14,12,14,14,13,12,14,14,11,13,14,13,11,13,12,14,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h237 : y < 261
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 237 [11,14,14,13,11,14,14,14,15,14,15,13,12,12,15,13,12,12,14,13,14,14,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h261 : y < 285
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 82 261 [13,14,14,12,14,15,11,15,14,13,11,15,13,14,14,14,16,11,15,14,13,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h285 : y < 306
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 82 285 [14,17,14,15,13,12,15,14,13,12,14,15,13,14,13,12,12,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 83) (u := 143) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h20 : y < 44
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 20 [15,13,15,14,15,13,13,13,15,15,11,14,14,14,11,12,15,14,13,12,15,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h44 : y < 68
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 44 [16,11,12,14,15,14,12,14,14,14,13,13,15,15,12,14,15,13,13,13,15,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 68 [12,14,13,11,14,14,14,11,12,15,14,14,12,12,11,13,14,13,11,12,13,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 92 [14,14,13,14,14,14,15,13,14,14,15,14,14,14,15,14,16,14,17,14,11,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 116 [11,12,15,15,12,12,14,11,13,15,14,11,12,14,14,14,12,15,14,15,14,13,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 140 [14,12,14,14,13,13,15,14,13,13,13,15,13,11,16,14,15,11,12,14,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 164 [11,15,13,14,11,12,16,14,15,12,14,15,14,14,13,14,15,14,14,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 188 [17,14,13,15,14,15,11,14,14,13,11,12,14,15,13,12,14,11,12,15,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 212 [15,14,12,14,18,13,15,14,16,14,13,14,16,13,14,13,16,13,13,13,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 236 [14,16,14,11,12,13,14,14,12,12,11,13,13,15,11,12,13,13,14,12,13,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 83 260 [14,13,15,14,14,14,15,13,12,15,15,13,13,14,14,14,11,14,15,13,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 307
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 83 284 [14,12,16,11,13,14,15,11,12,13,14,14,12,15,15,13,13,14,15,14,16,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
