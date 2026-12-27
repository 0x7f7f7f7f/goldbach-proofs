import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS1 : List (Nat × Nat × Nat) := [(7,26880,22),(7,26880,23),(7,26880,24),(7,26880,25),(7,26880,26),(7,26880,27),(7,26880,28),(7,26880,29),(7,26880,30),(7,26880,31),(7,26880,32),(7,26880,33),(7,26880,34)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS1 : ∀ t ∈ rowsS1, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 22) (u := 83) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 22 80 [15,14,13,14,14,14,14,13,13,13,13,14,12,14,15,13,11,13,14,13,11,15,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 22 104 [15,16,14,11,16,14,12,11,14,14,13,13,12,13,14,15,13,13,14,13,12,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 22 128 [12,13,14,15,16,12,14,15,15,11,15,15,13,11,14,13,12,14,15,13,11,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 22 152 [11,13,15,13,13,12,14,15,14,12,15,14,15,12,13,15,14,12,13,14,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 22 176 [14,14,11,13,15,14,11,13,13,12,14,15,15,11,15,16,13,11,15,16,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 22 200 [15,13,11,13,14,14,14,15,14,14,12,14,13,14,14,12,12,13,15,11,14,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 247
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 22 224 [15,16,12,14,13,14,11,14,16,14,11,13,13,14,14,13,13,14,14,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 23) (u := 85) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 23 78 [14,11,13,15,13,12,13,13,16,12,13,13,13,15,14,15,12,13,13,13,12,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 23 102 [14,13,14,11,12,13,14,11,14,15,15,13,13,13,11,13,13,13,11,13,16,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 23 126 [15,13,12,15,14,14,14,14,14,12,12,14,13,12,15,14,15,14,13,16,11,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 23 150 [11,14,14,15,14,14,13,11,13,15,13,11,14,17,14,12,13,16,14,12,13,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 23 174 [13,14,12,13,13,14,12,15,14,14,15,13,15,11,13,13,12,11,14,14,14,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 23 198 [11,14,15,13,11,13,15,14,12,13,13,13,12,14,14,14,16,16,14,12,13,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 23 222 [13,13,14,15,14,15,11,13,13,13,11,15,14,15,13,14,13,11,15,13,13,11,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 249
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 23 246 [14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 24) (u := 86) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 24 77 [11,12,13,16,14,14,14,11,12,15,16,11,12,15,15,14,12,13,17,16,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 24 101 [13,14,14,14,13,14,13,15,13,14,13,14,16,11,12,15,14,11,12,14,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 24 125 [11,12,14,13,11,12,14,16,15,16,14,14,13,12,13,14,15,15,14,16,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 24 149 [13,12,13,14,13,16,11,12,15,13,11,12,13,14,13,14,13,11,12,13,15,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 24 173 [13,14,13,12,14,14,13,16,14,16,14,15,15,14,13,12,14,14,13,15,15,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 24 197 [12,14,14,11,12,15,14,14,13,13,11,12,14,15,11,12,15,14,14,13,14,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 24 221 [14,14,14,13,14,16,15,13,12,15,17,13,12,14,15,15,11,12,15,15,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 250
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 24 245 [13,15,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 25) (u := 88) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 25 75 [14,12,14,13,13,12,15,11,13,15,14,11,14,14,14,14,14,14,11,13,14,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 25 99 [17,15,12,16,14,14,13,12,14,17,14,12,14,14,12,13,14,15,12,12,13,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 25 123 [11,15,14,13,11,15,13,12,13,15,14,11,13,13,13,11,13,14,14,14,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 25 147 [12,14,14,14,12,15,15,15,12,15,14,12,13,15,14,12,14,11,14,16,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 25 171 [12,16,15,16,11,13,13,13,11,12,14,16,14,14,13,13,13,12,14,14,13,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 25 195 [13,12,13,15,12,13,14,15,12,14,11,13,14,12,11,15,14,13,12,14,13,11,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 25 219 [13,11,14,14,13,15,12,16,17,15,12,15,13,13,12,14,14,13,14,13,14,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 252
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 25 243 [14,12,15,11,14,13,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 26) (u := 90) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 26 73 [13,13,15,15,13,14,14,12,15,13,13,15,18,15,14,13,14,14,11,14,15,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 26 97 [12,13,14,16,12,11,14,18,13,11,14,12,13,14,14,12,14,13,14,17,16,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 26 121 [15,14,13,14,13,15,13,14,14,15,15,11,12,14,13,11,14,12,13,13,13,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 26 145 [15,13,11,15,12,13,16,13,12,15,13,13,13,15,15,16,14,14,13,14,14,16,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 26 169 [14,13,14,15,11,14,16,14,11,16,12,13,15,13,12,11,13,13,14,11,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 26 193 [12,12,15,15,13,13,14,15,14,14,13,14,16,15,14,15,15,17,13,13,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 26 217 [14,11,14,12,13,17,14,12,11,15,13,14,11,15,12,14,15,14,12,14,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 254
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 26 241 [17,15,13,14,15,12,14,14,13,15,16,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 27) (u := 91) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 27 72 [13,15,11,15,14,14,15,13,15,16,13,12,13,13,17,15,12,13,13,14,12,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 27 96 [14,14,13,12,11,13,13,12,11,15,15,15,15,12,13,11,13,13,14,11,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 27 120 [14,13,15,15,14,13,14,15,15,12,14,13,13,12,14,15,13,16,15,14,12,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 27 144 [12,11,13,13,15,13,14,13,11,12,15,15,11,13,14,15,15,14,13,19,13,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 27 168 [14,14,12,15,16,12,12,14,13,14,16,13,14,12,11,14,14,12,11,14,15,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 27 192 [14,11,13,14,13,11,15,15,13,14,13,16,16,13,13,14,14,14,14,12,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 27 216 [13,12,15,15,16,16,12,11,14,14,12,11,14,14,14,12,14,16,11,13,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 255
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 27 240 [18,14,14,12,14,15,16,14,15,13,14,15,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 28) (u := 93) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 28 70 [15,12,11,13,13,14,15,16,13,11,12,14,14,11,13,14,13,13,14,16,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 28 94 [12,13,16,15,16,12,15,15,16,13,15,14,15,14,14,11,14,13,13,11,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 28 118 [15,17,11,13,15,13,11,15,13,15,15,14,15,12,12,14,14,12,13,14,14,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 28 142 [13,13,14,15,14,14,15,14,11,14,14,12,11,15,13,15,14,13,14,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 28 166 [14,14,14,15,13,16,12,12,13,13,12,14,16,14,14,15,13,14,14,15,14,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 28 190 [14,11,14,13,12,11,15,14,15,15,14,15,11,13,15,14,11,17,15,13,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 28 214 [13,14,14,12,13,14,15,14,15,13,15,15,15,12,15,16,15,14,11,14,14,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 257
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 28 238 [13,14,13,14,14,11,13,13,12,11,14,15,15,14,13,14,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 29) (u := 94) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h69 : y < 93
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 29 69 [15,12,13,14,12,12,15,16,11,14,15,13,11,14,14,13,12,14,14,11,16,16,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 29 93 [13,14,14,14,14,13,14,14,13,13,13,14,13,15,13,15,16,13,12,14,13,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 29 117 [15,11,13,14,13,11,13,15,14,12,15,14,11,14,14,14,11,13,14,13,16,14,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 29 141 [14,14,13,14,15,14,13,17,13,12,13,12,14,14,12,12,17,15,11,14,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 29 165 [14,13,12,16,18,11,12,13,14,11,13,12,13,18,13,13,15,13,14,13,13,13,18,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 213
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 29 189 [16,13,13,13,12,13,13,13,12,14,16,11,13,16,13,11,13,13,14,12,15,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h213 : y < 237
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 29 213 [14,13,11,14,15,15,14,16,14,14,14,14,13,14,13,13,13,14,14,14,13,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h237 : y < 258
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 29 237 [15,12,14,14,11,14,14,13,11,14,15,14,12,15,15,11,12,13,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 30) (u := 95) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 30 68 [12,13,13,14,12,13,13,14,12,14,13,15,17,12,14,14,15,15,11,13,15,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 30 92 [14,15,12,15,13,11,15,15,13,11,12,13,15,14,12,17,15,15,14,14,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 30 116 [17,12,12,14,14,15,12,14,16,15,14,11,15,15,12,11,13,14,13,14,13,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 30 140 [14,15,11,12,15,16,14,12,15,13,13,13,16,18,12,14,15,14,12,12,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 30 164 [15,13,13,12,11,14,16,13,11,17,15,13,13,14,15,11,13,15,15,11,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 30 188 [12,13,14,14,13,13,14,12,12,15,16,12,13,15,15,14,12,15,14,14,12,11,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 30 212 [13,11,13,13,13,16,16,17,11,13,16,14,11,12,13,16,15,12,14,15,12,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 259
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 30 236 [12,13,16,14,12,15,16,14,14,12,17,15,13,14,11,13,14,13,11,14,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 31) (u := 97) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h66 : y < 90
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 66 [12,12,16,11,16,15,14,15,14,14,13,13,12,14,14,17,13,16,14,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h90 : y < 114
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 90 [13,14,14,12,16,11,13,12,13,11,13,17,13,14,12,12,11,14,12,14,11,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h114 : y < 138
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 114 [14,13,14,15,13,12,15,13,13,13,15,13,13,13,14,14,14,14,14,14,12,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 138 [12,15,11,14,13,14,14,12,14,11,12,12,14,11,17,15,14,14,13,13,14,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 162 [14,14,13,16,14,15,13,13,14,13,13,15,18,12,14,11,12,12,13,11,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 210
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 186 [12,15,11,13,12,14,11,13,13,13,14,13,13,13,13,13,15,14,14,14,15,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 234
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 210 [14,13,14,14,15,14,12,13,11,13,12,12,11,13,14,17,13,12,13,11,13,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 258
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 31 234 [14,14,14,13,13,14,13,13,13,15,14,18,13,14,12,13,14,13,14,16,13,16,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h258 : y < 261
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 31 258 [15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 32) (u := 98) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h65 : y < 89
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 65 [15,13,11,14,14,14,16,16,14,11,14,13,14,11,13,15,14,17,15,12,15,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 89 [14,14,15,13,14,15,12,12,15,13,12,13,15,14,15,11,16,14,12,11,13,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 113 [14,14,11,12,13,14,11,13,15,14,14,15,12,14,13,13,12,14,13,12,13,17,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 137 [13,15,13,12,15,14,15,14,11,15,14,13,11,14,14,14,14,15,13,11,12,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 161 [14,14,15,14,14,12,13,14,12,12,14,15,13,14,13,13,12,13,14,15,12,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 185 [15,11,13,16,13,11,14,18,14,12,14,14,11,13,14,13,11,15,14,14,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 209 [13,12,12,14,14,13,14,15,13,12,12,14,15,12,15,14,15,14,11,14,15,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 257
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 32 233 [14,14,16,13,13,11,13,15,15,11,15,17,14,15,14,12,13,14,13,12,13,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h257 : y < 262
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 32 257 [13,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 33) (u := 99) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h64 : y < 88
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 64 [14,14,12,12,13,17,12,15,11,13,14,12,11,13,14,12,14,13,14,11,14,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 112
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 88 [14,14,12,13,13,13,15,17,13,14,16,12,15,14,14,13,14,13,14,12,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 112 [14,11,14,15,12,11,14,14,12,15,13,14,11,13,14,12,11,15,14,12,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 136 [15,13,15,14,14,13,14,15,14,13,14,14,14,13,15,14,13,15,11,14,15,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 160 [12,12,13,14,13,11,12,14,12,11,16,14,12,15,14,13,15,13,13,14,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 184 [14,13,13,14,15,14,16,14,14,13,14,11,13,16,12,11,14,13,12,13,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 208 [13,12,11,16,14,12,14,14,14,13,13,12,13,14,14,13,14,14,15,12,16,13,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 33 232 [15,13,13,14,11,14,14,12,11,15,13,12,13,14,14,11,14,13,12,11,13,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 263
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 33 256 [12,17,14,12,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 34) (u := 101) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h62 : y < 86
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 62 [15,13,15,15,12,13,15,14,12,13,13,13,14,14,12,12,13,15,15,11,14,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h86 : y < 110
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 86 [13,14,14,14,15,13,11,14,14,20,11,14,14,12,14,13,13,16,14,13,17,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 110 [16,12,16,15,14,14,15,14,12,13,14,15,11,15,14,13,11,12,13,15,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 134 [16,12,16,11,13,14,15,15,14,13,13,14,15,14,12,19,14,13,12,14,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 158 [12,12,13,14,16,11,15,14,14,11,12,14,13,15,13,14,11,13,14,19,11,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 182 [14,13,13,16,15,13,14,12,15,12,15,12,13,13,13,16,14,12,12,14,14,15,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 230
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 206 [14,13,11,13,16,14,13,15,15,11,15,14,14,11,17,13,14,16,14,14,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h230 : y < 254
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 34 230 [12,19,13,13,12,13,16,14,14,14,13,12,16,13,14,11,15,15,14,11,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h254 : y < 265
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 34 254 [13,14,11,14,15,14,11,15,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
