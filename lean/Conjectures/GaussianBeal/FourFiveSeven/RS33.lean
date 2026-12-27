import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS33 : List (Nat × Nat × Nat) := [(7,26880,298),(7,26880,299),(7,26880,300),(7,26880,301),(7,26880,302),(7,26880,303),(7,26880,304),(7,26880,305),(7,26880,306),(7,26880,307),(7,26880,308),(7,26880,309),(7,26880,310),(7,26880,311),(7,26880,312),(7,26880,313)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS33 : ∀ t ∈ rowsS33, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 298) (u := 93) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 298 70 [12,12,12,13,13,15,14,16,14,11,14,13,12,11,14,15,14,14,13,14,11,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 298 94 [11,14,14,15,15,13,12,13,13,12,13,14,14,13,14,12,13,13,12,12,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 298 118 [14,15,11,13,14,13,11,15,14,13,14,14,14,11,15,13,13,11,14,14,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 298 142 [14,13,14,13,15,14,15,14,12,13,12,13,12,13,13,14,16,14,14,11,12,18,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 298 166 [14,14,15,14,14,13,11,13,12,14,11,13,16,14,15,13,13,13,14,13,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 298 190 [14,12,13,14,15,12,14,13,13,14,14,15,11,13,14,13,11,15,14,14,14,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 298 214 [12,14,14,11,14,14,14,14,13,12,14,14,12,13,15,16,14,14,12,13,14,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 257
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 298 238 [14,14,14,15,13,11,12,14,13,11,14,15,14,15,13,13,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 299) (u := 91) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 299 72 [15,14,12,13,14,14,13,12,13,13,15,12,13,15,14,14,11,16,15,13,11,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 299 96 [14,16,13,11,12,17,14,11,12,17,15,14,14,15,14,12,12,14,13,12,15,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 299 120 [13,13,15,14,13,14,14,16,14,11,14,17,12,11,13,13,15,15,15,15,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 299 144 [11,12,14,13,14,14,15,13,12,14,14,13,12,14,14,14,13,13,14,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 299 168 [14,13,11,13,14,13,11,13,15,14,14,13,14,11,12,13,15,11,12,15,16,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 299 192 [14,12,12,18,13,12,13,15,14,14,13,14,16,13,14,14,14,16,15,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 299 216 [14,15,14,14,15,17,11,12,14,17,11,12,14,15,13,13,15,14,12,13,15,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 255
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 299 240 [14,15,14,12,15,14,13,12,14,14,14,13,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 300) (u := 90) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 300 73 [15,14,14,14,13,15,14,13,14,14,15,13,15,15,15,14,13,17,12,13,14,15,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 300 97 [11,14,13,14,11,12,13,14,14,12,14,11,14,14,13,11,15,13,13,15,14,15,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 300 121 [14,14,13,13,14,15,13,14,14,13,14,12,13,15,13,12,15,11,12,14,13,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 300 145 [15,17,12,14,11,13,14,13,11,13,13,14,16,13,13,15,13,13,15,14,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 300 169 [15,13,13,14,12,13,14,13,12,14,11,17,16,13,11,12,13,14,12,12,15,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 300 193 [13,11,14,13,14,13,13,15,13,13,14,13,13,14,15,15,14,15,14,13,15,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 300 217 [13,12,14,11,13,13,14,11,12,14,14,13,12,15,11,15,14,13,11,17,13,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 254
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 300 241 [15,14,16,13,13,14,13,16,14,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 301) (u := 88) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 301 75 [13,11,12,14,15,11,14,12,14,14,12,12,13,14,12,13,15,15,12,14,14,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 301 99 [14,14,15,14,14,16,13,11,13,14,14,11,14,15,13,15,13,16,11,12,14,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 301 123 [12,15,14,12,12,14,14,13,14,15,15,12,13,14,13,12,14,15,14,14,14,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 301 147 [11,13,14,15,11,14,13,13,13,13,13,11,12,13,15,11,15,12,16,14,12,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 301 171 [14,13,13,14,12,15,13,13,12,15,13,14,13,14,14,15,13,11,14,13,14,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 301 195 [13,13,14,14,11,12,14,15,11,15,12,12,14,12,12,15,14,15,14,15,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 301 219 [14,12,13,16,13,13,15,13,14,14,11,12,14,13,11,16,15,14,12,13,13,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 252
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 301 243 [14,11,14,12,16,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 302) (u := 86) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 302 77 [12,11,16,13,15,16,13,12,11,13,13,12,11,15,15,14,12,13,14,13,12,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 302 101 [14,15,15,15,13,14,15,14,14,14,14,14,15,12,11,13,13,12,11,13,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 302 125 [12,11,13,16,12,11,14,16,15,12,13,16,15,13,15,16,15,15,13,15,15,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 302 149 [13,16,14,13,17,13,12,11,17,14,12,11,13,13,19,14,14,12,11,14,17,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 302 173 [17,14,13,15,13,13,13,12,15,16,14,16,16,15,15,13,16,15,14,12,16,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 302 197 [11,15,14,12,11,13,14,13,14,13,12,11,13,14,12,11,15,14,14,14,13,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 302 221 [14,15,15,15,14,16,13,12,12,13,14,13,12,14,15,15,12,11,14,13,12,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 250
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 302 245 [16,13,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 303) (u := 85) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 303 78 [13,12,13,15,15,11,14,16,13,11,13,14,15,14,15,13,11,13,12,13,11,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 303 102 [13,13,14,12,15,13,13,12,13,14,14,15,13,13,12,16,13,12,12,14,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 303 126 [15,13,11,14,14,14,13,14,15,11,13,15,15,11,13,13,14,15,15,14,12,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 303 150 [12,14,13,14,15,14,14,12,15,13,13,12,14,16,14,11,14,13,15,11,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 303 174 [14,14,11,12,14,14,11,14,15,15,14,14,14,12,15,16,13,12,16,13,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 303 198 [12,13,16,14,12,13,14,14,11,12,14,15,11,14,14,15,14,14,13,11,13,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 303 222 [14,13,14,14,14,13,12,14,12,13,12,14,15,14,16,13,13,12,14,15,14,12,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 249
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 303 246 [14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 304) (u := 83) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 304 80 [14,14,14,14,13,14,13,13,14,15,14,14,11,13,16,15,11,13,13,13,12,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 304 104 [15,13,14,11,12,16,15,12,16,13,15,14,13,14,14,13,15,13,14,14,13,13,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 304 128 [12,14,15,13,13,11,14,15,15,11,13,15,13,12,13,16,11,13,14,13,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 304 152 [12,14,14,15,14,13,15,13,13,13,16,17,16,14,14,14,16,13,14,15,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 304 176 [14,13,11,13,14,13,12,15,14,11,13,15,13,11,15,15,14,12,13,13,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 304 200 [15,14,14,14,14,14,15,13,14,13,13,13,16,14,15,11,16,15,12,11,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 247
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 304 224 [16,14,11,13,13,13,11,15,15,13,12,13,14,15,13,13,13,14,13,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 305) (u := 81) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 305 82 [14,14,13,14,14,12,13,14,16,12,12,13,13,14,13,14,12,13,14,11,12,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 305 106 [15,16,14,14,14,15,11,14,15,13,11,16,14,13,14,15,14,13,14,12,16,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 305 130 [15,12,12,13,14,14,14,14,14,12,13,14,11,12,14,15,11,14,15,13,19,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 305 154 [13,14,14,11,14,14,13,15,13,17,13,15,14,14,14,12,13,13,13,12,12,14,20,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 305 178 [15,13,12,16,14,11,12,13,13,11,13,13,13,14,13,13,11,12,16,14,11,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 305 202 [14,14,13,15,14,13,13,15,12,13,16,14,12,15,13,14,13,15,15,12,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 245
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 305 226 [14,13,11,14,14,13,14,14,12,11,15,14,13,11,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 306) (u := 80) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 306 83 [15,11,14,14,13,15,12,13,17,14,12,14,15,14,15,12,14,14,12,13,15,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 306 107 [15,15,14,11,12,14,14,11,13,13,15,13,12,14,11,12,12,15,11,13,17,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 306 131 [13,13,12,12,15,15,16,14,13,13,14,13,12,15,14,15,14,16,14,15,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 306 155 [11,16,14,14,14,12,14,11,13,12,14,11,13,14,14,15,12,13,14,12,12,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 306 179 [14,15,14,16,12,13,13,13,14,13,15,16,16,11,12,14,13,11,13,16,18,14,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 306 203 [11,12,12,13,11,13,15,14,13,12,13,14,12,12,14,15,15,15,13,13,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 244
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 306 227 [13,11,15,14,15,13,11,14,17,14,11,15,14,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 307) (u := 78) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 307 85 [13,14,13,13,11,14,13,13,11,14,16,15,14,14,15,13,12,12,14,14,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 307 109 [14,12,14,15,13,12,14,14,17,14,11,12,12,13,11,15,12,14,14,15,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 307 133 [15,11,15,15,15,14,14,13,14,15,15,15,14,14,15,14,14,15,12,14,15,12,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 307 157 [14,15,14,11,15,12,13,11,15,12,13,16,14,15,11,12,15,14,11,15,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 307 181 [14,15,15,15,14,14,14,13,15,15,16,12,16,13,13,12,14,15,14,13,11,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 307 205 [11,12,12,14,17,14,14,11,13,15,13,11,13,14,14,14,14,14,14,12,12,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 242
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 307 229 [14,15,15,14,12,14,14,13,12,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 308) (u := 76) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 308 87 [11,13,14,14,11,15,14,13,13,12,14,11,17,13,12,11,14,12,12,15,13,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 308 111 [14,12,14,15,14,12,14,14,13,15,13,13,14,12,16,14,14,11,13,15,15,11,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 308 135 [15,12,13,13,11,13,14,12,11,14,13,12,14,14,14,15,13,17,12,13,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 308 159 [14,13,13,13,15,13,13,13,14,13,11,13,15,14,11,18,13,15,14,14,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 308 183 [12,11,14,13,12,14,14,12,15,14,16,12,16,15,13,12,14,14,15,12,13,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 308 207 [13,14,14,11,14,15,14,11,13,13,15,14,14,16,11,12,14,12,11,14,17,12,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 240
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 308 231 [13,13,14,15,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 309) (u := 74) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 309 89 [15,14,16,12,13,13,12,11,14,14,12,11,14,14,12,14,14,13,11,13,15,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 309 113 [14,14,14,13,13,15,13,14,14,14,15,14,14,15,14,13,14,15,15,12,12,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 309 137 [11,15,14,13,11,14,13,12,12,14,13,11,13,15,13,11,14,16,14,14,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 309 161 [12,13,15,14,12,14,15,14,14,14,14,15,13,12,14,16,14,11,14,14,12,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 309 185 [12,13,14,15,11,13,14,12,11,12,15,15,14,13,13,16,13,13,15,14,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 309 209 [13,13,13,14,14,13,12,14,15,13,11,14,14,13,11,13,14,12,12,14,13,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 238
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 309 233 [13,11,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 310) (u := 72) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 310 91 [13,14,15,12,13,16,16,12,15,13,13,15,14,14,11,13,13,13,11,14,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 310 115 [13,11,14,14,14,11,14,16,15,12,12,15,13,12,13,15,14,15,13,14,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 310 139 [12,14,14,13,13,14,17,11,14,15,15,11,14,14,14,17,14,12,11,13,15,15,11,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 310 163 [15,17,12,16,15,13,12,12,13,18,14,14,14,12,16,15,14,12,17,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 310 187 [11,14,13,14,11,14,14,15,14,16,13,11,14,16,12,11,15,15,14,12,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 310 211 [14,13,14,14,13,13,12,14,14,13,12,14,14,15,13,14,16,11,15,15,13,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 236
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 310 235 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 311) (u := 70) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 311 93 [13,14,12,13,14,12,14,17,17,15,15,14,14,13,12,14,13,13,15,14,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 311 117 [13,11,12,14,14,14,14,15,11,12,15,14,11,12,14,15,14,14,14,13,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 311 141 [14,15,14,14,14,14,13,14,15,13,14,15,14,15,11,12,13,14,11,12,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 311 165 [14,11,12,14,14,11,12,15,14,15,14,14,16,13,14,13,14,14,13,16,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 213
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 311 189 [14,13,14,14,14,15,14,11,12,14,15,11,12,16,13,13,14,14,11,12,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h213 : y < 234
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 311 213 [13,13,15,13,14,13,12,13,14,13,15,16,17,17,14,12,14,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 312) (u := 68) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 312 95 [15,14,11,13,14,14,12,16,14,14,14,12,14,14,13,12,19,14,15,14,12,16,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 312 119 [15,13,12,14,11,15,14,15,11,14,14,13,14,13,14,11,14,15,13,11,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 312 143 [12,14,15,13,12,14,15,14,12,13,13,14,14,13,13,12,13,14,14,12,15,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 312 167 [14,11,14,13,13,13,14,14,11,14,15,13,11,13,16,13,12,13,13,14,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 312 191 [13,12,14,14,13,14,14,14,12,16,14,15,12,14,11,14,15,12,11,15,12,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 232
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 312 215 [19,11,14,14,14,11,14,14,14,15,12,14,14,14,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 313) (u := 66) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 313 97 [12,13,15,13,12,11,14,14,13,11,14,12,13,15,14,12,15,15,15,14,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 313 121 [13,13,13,14,14,13,13,13,14,14,17,11,14,15,12,11,15,12,13,14,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 313 145 [14,13,11,15,12,13,14,14,12,16,13,13,13,14,13,13,14,14,13,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 313 169 [14,14,13,15,11,13,14,13,11,15,12,13,13,14,12,11,14,13,14,11,15,12,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 313 193 [14,12,17,13,13,14,14,14,14,13,14,13,14,13,13,15,14,14,15,15,15,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 230
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 313 217 [14,11,13,12,14,13,13,12,11,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
