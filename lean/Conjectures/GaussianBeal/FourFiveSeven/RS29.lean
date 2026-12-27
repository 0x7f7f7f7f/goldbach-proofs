import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS29 : List (Nat × Nat × Nat) := [(7,26880,256),(7,26880,257),(7,26880,258),(7,26880,259),(7,26880,260),(7,26880,261),(7,26880,262),(7,26880,263),(7,26880,264)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS29 : ∀ t ∈ rowsS29, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 256) (u := 135) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 28 [14,11,13,14,13,11,17,14,12,14,14,14,11,16,14,14,11,14,14,12,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 52 [13,14,13,15,14,15,15,14,13,13,13,14,13,14,14,14,13,13,11,14,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 76 [13,12,14,14,14,11,12,15,14,11,13,14,12,12,14,14,12,13,14,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 100 [13,15,13,15,14,13,14,13,14,16,14,11,15,13,17,11,14,15,12,15,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 124 [14,15,11,13,15,12,14,15,13,12,13,15,12,14,13,13,14,14,12,14,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 148 [16,14,13,13,11,14,14,13,11,14,14,12,13,14,14,11,13,13,14,11,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 172 [14,13,12,14,14,13,15,14,14,14,14,13,12,14,13,13,14,13,12,15,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 196 [14,11,15,14,12,16,14,13,11,13,14,15,11,15,14,12,17,13,15,12,14,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 220 [13,14,14,16,14,16,13,14,14,14,14,14,14,14,11,13,14,12,11,13,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 244 [12,11,14,14,14,11,14,14,12,14,14,13,12,14,13,14,13,14,14,13,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 256 268 [15,15,13,16,14,14,14,11,13,13,13,11,14,14,12,14,14,15,11,14,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 299
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 256 292 [17,12,14,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 257) (u := 134) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 29 [13,12,12,12,14,14,14,15,15,11,14,15,13,11,13,15,15,13,13,15,11,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 53 [11,15,13,15,15,13,13,13,13,13,14,14,16,14,15,12,15,13,13,12,14,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 77 [13,13,11,13,14,12,11,14,13,14,13,13,13,11,12,13,17,11,15,14,15,16,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 101 [13,14,13,14,14,14,13,14,12,14,16,13,12,13,12,17,13,13,14,11,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 125 [16,15,13,13,14,16,11,13,13,16,11,14,13,14,13,12,13,13,12,13,13,13,17,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 149 [17,12,13,14,14,12,15,12,13,15,14,14,11,15,15,15,11,13,14,15,14,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 173 [14,14,13,11,17,15,17,14,13,13,12,13,14,12,14,14,13,14,12,15,14,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 197 [14,14,14,16,15,11,14,15,14,11,14,14,14,18,12,13,11,14,15,13,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 221 [14,14,13,14,14,13,13,15,15,14,15,12,17,13,12,12,14,13,14,14,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 245 [14,13,11,13,14,16,15,15,13,11,14,13,16,11,16,14,15,13,13,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 257 269 [15,15,14,15,12,13,12,13,12,16,14,14,15,16,13,11,14,16,13,11,15,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 298
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 257 293 [13,12,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 258) (u := 133) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 30 [13,15,14,12,14,15,14,13,13,13,14,13,13,14,15,15,13,11,13,14,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 54 [14,14,16,15,11,12,15,14,11,12,14,14,16,12,14,14,12,12,12,14,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 78 [13,15,14,14,17,12,14,14,15,15,11,20,15,12,11,14,14,15,13,14,15,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 102 [14,11,12,14,15,16,13,13,13,12,13,15,13,12,13,14,14,13,13,13,15,13,12,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 126 [14,15,14,11,15,13,12,11,13,14,13,13,14,14,11,12,14,14,11,12,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 150 [14,14,12,13,15,14,12,15,16,15,14,13,13,15,13,13,14,15,15,15,11,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 174 [11,14,14,13,14,13,14,11,12,14,14,11,12,13,14,14,14,14,14,12,12,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 198 [14,15,14,18,12,13,16,14,13,14,14,14,14,11,14,16,14,11,13,14,13,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 222 [11,12,13,14,11,12,15,13,13,15,13,14,12,12,15,19,12,15,15,14,13,12,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 246 [13,15,14,16,15,14,11,14,12,12,11,13,14,12,16,14,14,11,12,14,16,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 258 270 [16,13,13,13,13,12,13,14,14,12,14,15,16,13,14,13,14,13,13,14,13,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 297
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 258 294 [13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 259) (u := 132) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 31 [15,13,12,13,16,14,14,15,14,15,13,15,13,15,13,15,14,15,15,12,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 55 [13,11,14,15,15,11,12,14,13,14,12,14,11,13,15,14,11,14,13,14,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 79 [14,13,13,13,14,14,15,14,14,13,14,14,12,13,15,14,12,14,11,13,13,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 103 [13,13,16,12,13,11,14,15,14,11,15,14,14,14,14,14,14,14,14,14,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 127 [15,15,13,15,15,12,17,14,14,12,14,11,14,13,13,11,12,16,15,14,12,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 151 [18,13,11,13,15,15,15,13,13,15,13,13,15,13,14,15,14,14,16,15,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 175 [17,12,12,13,11,14,15,15,11,12,14,14,13,12,14,11,13,14,17,11,15,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 199 [15,14,15,14,14,13,13,14,14,14,13,14,14,13,16,12,13,16,13,12,13,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 223 [14,11,12,13,14,14,12,14,11,13,15,14,11,14,14,14,14,13,15,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 247 [13,14,13,13,13,13,14,13,12,14,15,13,12,13,11,14,14,13,11,12,16,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 259 271 [14,11,15,14,13,11,16,15,13,15,14,15,14,15,14,15,14,15,14,14,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 296
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 259 295 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 260) (u := 132) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 31 [15,13,14,14,11,13,14,14,11,17,12,13,14,12,12,13,14,12,14,13,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 55 [13,12,13,15,14,14,15,13,13,13,11,13,15,15,11,13,14,15,13,13,16,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 79 [14,11,15,12,14,14,13,12,14,13,14,14,14,15,12,13,14,16,12,14,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 103 [14,15,13,11,13,14,14,11,16,14,14,14,13,13,11,13,15,15,11,14,12,16,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 127 [12,13,13,13,13,14,16,12,14,15,13,12,13,15,14,13,15,14,15,13,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 151 [11,14,14,13,13,16,14,11,13,14,15,11,15,12,15,14,13,12,14,15,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 175 [12,14,13,14,12,14,15,14,15,14,13,15,13,11,14,15,13,11,16,14,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 199 [11,13,15,15,11,13,12,16,15,13,12,13,14,14,14,13,15,12,14,14,14,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 223 [13,14,13,13,16,13,11,15,14,14,11,15,14,14,13,13,13,11,13,13,14,11,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 247 [13,14,12,12,15,13,14,16,13,14,12,15,15,14,12,14,14,13,15,13,14,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 260 271 [13,14,13,11,14,14,13,12,13,14,11,12,14,13,11,17,12,13,14,13,12,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 296
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 260 295 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 261) (u := 131) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 32 [12,11,15,13,12,11,13,14,15,14,14,12,11,13,14,12,11,16,13,14,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 56 [12,16,13,15,15,13,13,13,14,13,13,15,12,14,13,14,13,12,11,15,13,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 80 [15,14,14,14,12,11,14,13,12,11,14,15,14,13,16,13,14,14,13,13,18,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 104 [14,13,12,14,14,13,13,15,15,16,12,11,13,13,12,11,14,14,14,15,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 128 [13,12,11,15,15,14,13,14,14,13,13,14,13,14,15,14,16,16,13,14,15,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 152 [14,15,14,12,11,16,13,12,11,13,15,15,16,14,12,11,13,15,12,11,14,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 176 [13,14,15,13,13,15,15,14,16,14,14,13,13,14,14,13,14,14,15,16,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 200 [12,11,14,15,14,13,14,12,11,13,14,12,11,15,15,15,13,13,13,13,12,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 224 [13,14,17,13,14,13,13,13,15,14,14,15,14,12,11,13,13,12,11,13,14,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 272
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 261 248 [12,11,13,16,12,11,14,14,14,13,12,15,13,14,13,14,14,14,15,15,13,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 295
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 261 272 [13,13,13,14,14,15,12,11,14,14,12,11,14,13,15,14,13,12,11,13,16,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 262) (u := 130) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 33 [13,12,13,14,13,12,13,15,13,11,15,15,15,11,16,13,14,14,14,14,11,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 57 [11,14,15,16,15,13,16,12,14,14,13,12,15,15,15,14,15,13,12,13,15,16,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 81 [16,14,11,15,14,14,11,14,13,14,14,13,14,11,14,14,12,11,14,13,15,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 105 [12,13,13,14,12,13,15,14,13,13,14,12,13,13,15,12,15,14,14,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 129 [12,13,14,14,15,13,11,14,13,13,11,13,14,15,15,14,14,12,12,15,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 153 [16,14,15,13,12,14,13,14,12,14,15,13,11,13,14,14,11,13,15,14,15,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 177 [14,16,12,11,14,13,16,15,13,13,12,14,13,13,12,14,15,14,14,14,12,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 201 [14,12,14,14,16,11,15,13,13,11,13,14,14,14,15,13,11,13,13,14,11,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 225 [16,13,14,12,12,14,13,12,13,14,13,14,14,13,12,13,14,15,12,14,16,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 262 249 [16,14,11,13,15,13,16,16,15,11,14,13,14,11,15,13,16,15,16,13,12,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 294
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 262 273 [12,14,14,14,13,13,15,12,16,15,16,12,14,16,14,11,14,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 263) (u := 129) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 34 [12,14,13,14,13,15,14,14,13,19,14,14,14,14,14,14,14,11,12,15,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 58 [14,12,14,15,11,14,13,14,11,14,15,16,12,13,15,15,14,13,13,14,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 82 [14,13,14,13,14,13,14,14,15,13,11,13,15,14,11,15,13,12,12,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 106 [14,11,13,13,14,12,12,14,13,13,13,13,15,13,15,14,14,13,13,14,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 130 [15,14,13,11,14,15,13,11,14,13,13,12,13,14,11,12,17,13,11,14,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 154 [15,13,14,12,15,14,13,12,16,16,15,12,14,14,15,12,14,14,16,13,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 178 [11,13,17,12,12,14,14,11,14,14,13,11,14,16,14,12,13,14,15,14,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 202 [13,14,14,13,15,14,15,13,14,14,14,14,12,11,14,14,14,11,14,13,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 226 [11,12,14,15,11,13,16,13,12,14,15,14,13,13,13,14,13,14,14,15,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 263 250 [14,13,13,15,15,13,11,15,15,13,11,13,14,13,12,15,14,11,13,15,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 293
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 263 274 [12,12,14,14,14,14,13,13,14,19,13,14,14,15,14,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 264) (u := 129) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 34 [11,14,14,13,13,13,14,14,13,14,15,16,12,14,15,13,12,13,14,14,14,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 58 [14,13,11,12,15,14,11,15,16,13,14,14,14,11,13,15,15,11,14,14,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 82 [14,14,13,14,14,12,14,14,13,12,14,13,14,13,14,14,12,15,15,11,12,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 106 [13,14,13,16,14,16,11,14,15,13,11,15,15,13,15,13,14,14,15,14,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 130 [14,13,12,13,15,13,14,12,17,12,13,14,11,12,14,13,11,13,13,14,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 154 [13,15,15,11,15,16,13,13,13,13,14,14,13,15,15,12,15,15,13,12,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 178 [13,14,12,14,14,11,12,14,14,11,18,12,14,14,15,13,11,14,14,14,11,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 202 [15,14,13,13,15,14,16,15,12,14,15,14,12,15,13,15,13,14,14,12,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 226 [15,15,11,14,13,13,13,13,13,11,13,14,14,11,14,14,14,13,14,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 264 250 [14,12,15,15,13,12,14,14,14,13,15,16,12,13,15,11,12,14,13,11,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 293
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 264 274 [13,14,11,13,16,13,11,15,15,13,14,13,14,13,14,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
