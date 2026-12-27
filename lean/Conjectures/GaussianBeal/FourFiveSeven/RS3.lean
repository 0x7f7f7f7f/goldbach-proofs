import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS3 : List (Nat × Nat × Nat) := [(7,26880,46),(7,26880,47),(7,26880,48),(7,26880,49),(7,26880,50),(7,26880,51),(7,26880,52),(7,26880,53),(7,26880,54),(7,26880,55)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS3 : ∀ t ∈ rowsS3, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 46) (u := 114) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 49 [14,13,12,14,16,15,12,14,13,13,15,13,13,15,13,13,13,11,14,16,14,11,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 73 [13,13,16,13,11,14,15,15,11,14,14,13,12,13,13,15,13,14,15,12,13,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 97 [13,15,13,15,13,13,13,13,12,13,11,14,15,14,11,13,16,14,14,15,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 121 [13,11,14,15,17,12,14,12,14,13,13,13,12,15,14,13,12,15,14,14,16,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 145 [13,13,13,11,15,16,15,11,14,13,12,14,15,13,11,14,14,15,11,15,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 169 [16,13,12,13,13,12,16,15,15,12,14,13,13,15,13,14,15,13,14,16,11,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 193 [11,14,13,14,13,12,13,11,17,15,14,11,13,14,13,12,14,15,14,14,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 217 [16,14,12,14,12,13,14,13,13,15,14,15,13,11,15,16,14,11,15,13,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 46 241 [11,13,14,13,11,15,16,13,12,14,15,14,14,14,15,12,14,15,14,12,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 278
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 46 265 [13,13,15,14,14,13,11,16,15,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 47) (u := 115) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 48 [13,11,15,14,14,16,13,14,13,13,13,14,14,16,13,13,12,17,14,14,14,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 72 [12,14,15,11,12,15,14,11,14,15,13,12,16,15,11,12,13,14,11,15,13,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 96 [13,14,14,14,14,15,15,13,13,15,14,12,13,16,15,14,15,12,14,15,11,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 120 [11,14,13,14,12,14,13,11,12,14,15,11,15,13,13,15,14,13,15,16,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 144 [13,15,13,16,13,14,13,13,14,16,12,14,16,11,12,14,13,11,14,14,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 168 [11,12,15,14,11,16,13,13,14,13,13,15,13,15,13,13,16,13,14,15,15,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 192 [14,13,15,12,15,14,11,12,14,13,11,14,14,13,12,14,13,11,12,16,14,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 216 [15,15,14,12,13,15,13,13,16,16,14,13,14,14,13,13,15,15,14,15,12,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 47 240 [12,16,15,11,14,16,13,12,13,15,11,12,15,14,11,16,15,14,13,14,13,17,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 279
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 47 264 [14,15,13,14,13,14,14,14,14,15,13,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 48) (u := 116) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h47 : y < 71
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 47 [11,14,14,13,14,14,13,11,13,14,13,11,15,14,14,13,12,13,13,12,12,14,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h71 : y < 95
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 71 [14,14,15,12,13,13,16,12,13,15,15,14,13,11,13,15,12,11,14,14,12,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 95 [11,12,14,13,11,15,14,15,14,12,13,14,14,12,14,15,14,14,15,12,12,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 119 [12,13,14,14,15,12,11,14,13,13,11,12,14,13,14,15,14,11,13,15,16,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 143 [15,14,12,12,16,12,12,13,14,14,14,15,15,12,12,14,14,12,12,15,19,16,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 167 [14,14,12,11,15,16,14,13,14,14,11,12,15,12,11,14,15,13,14,12,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 191 [13,15,14,14,13,12,12,13,14,13,12,12,16,13,14,14,11,13,13,12,11,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 239
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 215 [14,15,14,11,14,14,13,11,14,15,14,15,12,14,14,12,12,13,14,14,12,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h239 : y < 263
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 48 239 [12,16,14,12,13,14,15,15,13,11,15,14,13,11,16,14,13,18,13,13,11,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h263 : y < 280
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 48 263 [11,14,14,14,15,12,14,14,13,12,13,14,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 49) (u := 117) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h46 : y < 70
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 46 [12,14,13,15,14,15,11,17,12,14,11,12,12,14,13,14,14,11,13,12,13,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 70 [15,16,13,13,15,13,13,13,13,15,16,15,16,14,12,14,14,12,14,15,15,15,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 94 [13,12,12,11,13,12,13,15,14,13,11,13,12,15,11,13,12,14,16,13,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 118 [13,14,14,14,16,14,14,13,13,13,13,13,15,13,15,16,11,13,12,13,11,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 142 [14,13,14,11,13,12,14,11,14,12,14,14,14,17,13,17,14,15,13,14,12,16,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 166 [13,16,14,18,14,18,14,14,14,11,14,12,13,11,13,12,14,14,13,15,11,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 190 [11,14,12,15,15,14,15,13,14,13,13,13,14,13,15,13,13,13,13,14,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 214 [15,14,11,14,12,16,11,13,12,14,14,15,14,11,13,12,12,11,13,12,15,16,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 262
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 49 238 [13,12,13,14,12,13,15,15,15,15,13,13,13,13,15,14,13,15,15,11,14,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h262 : y < 281
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 49 262 [13,12,13,14,13,14,11,12,12,13,11,17,12,16,14,15,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 50) (u := 118) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h45 : y < 69
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 45 [12,13,15,14,12,16,15,14,12,15,13,12,14,16,14,12,11,15,14,14,11,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h69 : y < 93
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 69 [13,15,13,11,15,14,15,11,14,13,16,14,13,14,14,15,13,12,14,14,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 93 [13,14,14,14,12,13,14,14,12,11,14,14,14,11,14,14,13,13,14,13,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 117 [11,13,13,15,14,12,13,13,13,13,12,14,16,13,12,15,15,12,13,14,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 141 [14,12,11,14,17,15,11,14,15,12,14,13,14,11,13,14,14,11,14,13,14,13,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 165 [14,14,13,12,14,14,14,12,13,13,13,12,15,14,12,15,17,13,12,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 213
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 189 [13,14,13,12,16,16,11,14,15,14,11,14,14,14,14,12,13,15,14,13,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h213 : y < 237
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 213 [12,13,13,13,13,14,13,12,13,13,14,12,11,14,14,13,11,13,14,14,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h237 : y < 261
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 50 237 [13,14,14,11,13,15,14,14,14,13,15,14,13,12,15,14,15,12,14,15,13,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h261 : y < 282
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 50 261 [12,14,14,16,12,11,14,15,13,11,13,15,12,13,15,15,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 51) (u := 119) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h44 : y < 68
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 44 [11,16,13,12,13,13,13,12,13,14,14,14,15,13,14,14,14,12,15,14,16,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 68 [14,14,11,13,13,13,11,15,14,12,14,14,12,11,12,15,13,11,14,15,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 92 [12,17,15,14,16,14,13,15,13,13,16,13,16,16,14,14,14,13,14,11,12,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 116 [16,16,12,13,14,13,11,12,15,14,11,15,14,12,14,15,14,12,13,17,16,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 140 [14,14,14,12,14,16,15,14,14,13,13,14,11,13,18,14,11,15,17,12,13,15,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 164 [15,15,14,11,17,15,12,14,17,13,12,14,13,13,13,13,15,15,13,12,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 188 [13,14,15,17,13,11,13,15,14,11,13,16,12,14,15,12,11,13,13,13,11,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 212 [16,14,12,12,13,14,13,14,14,15,15,14,15,13,13,15,14,14,15,14,15,18,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 51 236 [13,13,11,16,13,12,13,16,12,11,12,13,14,11,13,16,12,13,14,13,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 283
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 51 260 [15,14,15,14,15,12,13,14,14,14,15,14,13,14,13,11,14,13,13,11,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 52) (u := 120) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h43 : y < 67
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 43 [14,15,14,14,13,14,11,13,14,13,11,13,14,15,17,13,13,12,13,13,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h67 : y < 91
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 67 [15,12,14,14,13,12,14,12,13,14,14,13,11,13,14,14,11,15,14,14,15,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 91 [12,12,13,11,15,14,13,16,14,15,13,16,14,13,15,14,15,13,12,14,13,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 115 [14,14,14,13,15,11,15,13,13,11,13,14,14,14,13,13,11,13,14,14,11,14,16,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 139 [16,13,13,13,12,15,12,15,14,15,14,12,13,14,14,12,13,15,15,14,15,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 163 [15,12,11,14,16,14,15,15,13,11,13,14,14,11,14,15,14,16,12,15,12,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 187 [15,15,15,13,12,13,13,14,12,14,13,13,13,14,14,11,13,14,15,11,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 211 [14,15,11,15,14,13,11,14,15,14,15,14,13,15,14,15,14,15,14,14,15,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 259
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 235 [12,12,14,13,16,14,13,16,11,13,14,13,11,14,14,14,13,12,14,11,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 283
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 52 259 [16,14,16,13,13,13,13,12,14,14,17,16,14,13,12,13,14,13,12,13,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h283 : y < 284
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 52 283 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 53) (u := 121) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h42 : y < 66
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 42 [13,14,14,14,14,11,13,15,13,11,14,14,13,13,14,15,11,12,15,14,11,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 66 [14,13,13,15,12,14,14,14,12,15,15,17,16,12,14,15,13,12,13,16,15,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 90 [15,13,11,14,14,14,15,14,14,11,12,13,13,11,12,14,14,14,13,14,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 114 [14,12,13,14,15,13,13,13,15,13,14,15,15,16,15,11,13,13,14,11,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 138 [14,13,11,12,13,13,11,12,16,13,15,15,14,14,12,12,15,14,12,15,15,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 162 [14,14,13,15,15,14,15,15,11,14,15,12,11,13,14,15,15,14,16,11,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 186 [12,14,14,13,12,14,15,12,13,13,14,12,15,15,15,15,13,14,15,13,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 210 [13,11,13,14,13,11,14,13,14,14,14,14,11,12,13,13,11,12,14,13,15,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 234 [12,14,16,14,12,14,16,15,13,12,13,15,13,12,15,17,15,15,11,14,13,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 282
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 53 258 [13,13,14,15,14,11,12,14,15,11,12,15,14,13,13,14,13,12,14,15,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h282 : y < 285
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 53 282 [14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 54) (u := 122) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h41 : y < 65
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 41 [14,13,14,14,14,14,15,13,15,12,13,16,13,12,13,11,14,15,13,11,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 65 [12,14,11,13,14,15,11,16,12,15,13,14,14,14,14,13,13,14,13,14,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 89 [13,14,12,15,15,14,12,13,11,14,14,14,11,12,13,14,13,12,14,11,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 113 [15,14,13,15,14,16,14,14,15,13,14,14,14,14,13,13,15,12,14,12,14,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 137 [14,11,14,14,14,11,12,13,14,13,12,15,11,14,17,13,11,16,17,13,13,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 161 [13,13,16,14,14,14,15,13,13,13,17,16,12,14,17,14,12,15,11,13,13,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 185 [13,14,13,12,14,11,12,14,13,11,14,12,15,14,14,14,14,14,14,13,16,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 209 [13,15,14,14,15,12,13,15,13,12,14,11,14,14,13,11,12,13,13,14,12,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 233 [15,16,11,13,14,14,13,13,15,14,14,14,13,14,14,14,13,14,14,15,12,15,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 281
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 54 257 [13,13,12,14,11,14,14,15,11,12,13,15,14,12,14,11,14,15,13,11,16,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 286
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 54 281 [13,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 55) (u := 123) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h40 : y < 64
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 40 [14,12,13,14,13,12,16,12,12,12,14,14,12,13,14,13,12,13,14,14,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 64 [14,11,13,16,13,11,17,14,13,13,12,14,11,16,15,15,11,14,12,15,16,12,12,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 88 [13,13,13,14,14,12,14,15,14,12,13,14,15,13,14,15,14,13,11,14,13,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 112 [15,13,13,14,16,11,13,16,14,11,14,12,15,15,12,12,14,12,14,13,16,16,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 136 [14,14,12,13,16,14,15,14,14,16,14,11,13,16,13,11,13,15,14,14,13,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 55 160 [15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 55) (y := 163) (n := 16) gsOK [⟨703,1351,-108,0,6,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 164 [12,14,15,12,12,15,14,14,13,15,14,12,14,15,13,12,14,15,13,13,16,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 188 [11,13,14,14,11,15,16,14,13,12,14,11,12,15,16,11,14,12,13,15,13,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 212 [14,13,15,13,12,15,14,13,12,14,14,15,14,14,15,14,13,11,13,16,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 236 [14,13,14,18,11,12,15,15,11,14,12,15,16,15,12,14,12,14,14,13,17,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 55 260 [14,12,14,14,12,14,13,14,13,13,11,14,14,14,11,14,13,12,12,12,16,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 287
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 55 284 [13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
