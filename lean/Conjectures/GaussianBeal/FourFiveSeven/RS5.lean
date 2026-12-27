import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS5 : List (Nat × Nat × Nat) := [(7,26880,66),(7,26880,67),(7,26880,68),(7,26880,69),(7,26880,70),(7,26880,71),(7,26880,72),(7,26880,73),(7,26880,74)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS5 : ∀ t ∈ rowsS5, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 66) (u := 132) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 31 [14,14,13,13,12,13,14,15,12,14,11,15,14,13,11,14,13,13,13,14,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 55 [13,11,14,15,14,13,14,13,13,14,12,15,16,14,12,15,15,14,14,13,16,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 79 [14,12,13,11,14,14,13,11,18,15,13,14,14,15,11,14,14,15,11,15,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 103 [17,16,14,12,14,16,15,12,15,14,13,16,15,14,12,13,15,14,12,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 127 [11,14,13,14,14,14,15,11,13,15,13,11,14,14,14,15,13,14,17,13,12,16,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 151 [12,15,13,14,17,14,14,12,14,14,13,12,19,11,14,14,13,11,13,13,17,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 175 [11,15,15,15,11,13,18,14,14,15,14,13,14,12,13,16,13,12,15,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 199 [12,13,14,14,12,14,11,13,15,13,11,14,15,15,13,14,15,11,15,15,13,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 223 [17,13,14,13,14,15,12,16,14,14,12,15,14,13,13,15,17,12,13,13,14,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 247 [13,14,15,11,15,13,13,14,15,15,11,14,15,15,11,14,14,14,13,14,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 66 271 [13,15,14,12,14,13,14,13,14,14,12,13,14,15,12,14,11,15,14,13,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 296
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 66 295 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 67) (u := 132) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 31 [14,13,13,17,13,13,13,15,15,14,15,14,13,14,13,13,14,13,15,11,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 55 [13,12,14,13,14,12,11,13,14,14,11,14,12,16,14,14,12,13,13,13,13,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 79 [14,15,12,13,15,15,14,14,16,14,13,14,11,15,14,13,11,14,12,14,15,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 103 [14,14,14,11,13,12,13,15,13,12,16,14,14,13,13,13,13,16,13,15,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 127 [17,15,14,14,13,11,13,15,15,11,14,12,13,16,12,12,11,13,13,13,11,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 151 [14,13,12,15,13,17,13,13,14,15,14,14,13,14,13,16,14,13,13,17,13,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 175 [13,15,11,15,12,13,14,14,12,11,12,15,14,11,14,12,15,15,13,12,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 199 [17,16,14,13,14,15,13,15,13,13,13,14,13,14,15,11,14,15,14,11,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 223 [14,12,11,13,15,14,11,14,12,14,13,15,12,14,13,13,15,14,13,16,16,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 247 [13,15,14,14,14,13,14,13,11,13,14,16,11,13,12,14,14,14,12,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 67 271 [13,12,13,15,14,12,16,14,13,14,13,13,14,13,15,13,15,16,13,13,13,18,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 296
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 67 295 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 68) (u := 133) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 30 [13,15,15,11,15,17,15,13,12,14,17,13,15,14,16,14,15,12,14,13,12,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 54 [13,15,14,14,12,11,15,15,12,11,13,15,14,14,17,13,11,14,15,14,11,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 78 [16,12,12,14,13,13,14,14,15,14,12,13,14,12,12,13,15,12,14,14,14,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 102 [13,12,11,16,13,15,15,13,14,11,13,14,14,11,14,15,14,14,13,13,15,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 126 [13,15,16,12,14,14,12,12,13,13,15,14,15,13,12,11,14,13,12,11,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 150 [14,15,11,13,14,15,11,14,14,14,14,12,13,17,13,12,13,13,14,14,12,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 174 [12,15,14,13,13,13,15,12,11,14,14,12,11,14,16,14,15,14,14,11,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 198 [15,16,14,14,13,12,15,13,13,13,14,15,13,12,13,14,13,12,14,13,15,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 222 [12,11,14,15,12,11,14,14,14,12,16,13,11,12,14,14,11,14,16,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 246 [12,12,15,15,16,13,12,14,15,13,12,13,17,13,14,15,14,12,11,15,15,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 68 270 [13,15,14,13,16,11,12,14,13,11,15,14,15,14,16,13,17,13,12,14,15,18,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 297
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 68 294 [15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 69) (u := 134) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 29 [15,12,11,13,13,14,14,13,13,11,13,15,13,11,13,14,14,13,14,16,12,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 53 [12,14,16,14,14,17,13,13,13,13,13,14,14,16,16,11,13,14,13,11,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 77 [15,13,11,13,15,15,11,14,16,13,14,14,15,12,13,14,15,12,13,15,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 101 [12,13,15,13,15,14,14,15,11,15,14,13,11,14,15,14,13,14,14,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 125 [13,14,13,14,13,13,12,14,12,13,12,15,13,14,16,14,14,14,12,13,14,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 149 [13,11,13,15,12,11,15,14,14,14,16,15,11,12,15,12,11,15,15,13,14,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 173 [12,15,13,12,13,16,15,16,13,13,12,14,13,13,15,14,13,15,11,14,12,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 197 [14,14,14,13,13,11,13,13,13,11,13,14,13,14,15,13,12,13,13,15,12,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 221 [15,13,15,14,12,13,12,13,14,15,13,11,15,14,14,11,15,13,14,13,15,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 245 [15,13,11,14,15,13,14,13,15,12,14,14,14,12,15,15,14,13,13,13,14,13,13,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 69 269 [13,14,16,13,11,14,12,12,11,15,13,14,13,14,14,11,13,15,14,11,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 298
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 69 293 [13,13,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 70) (u := 135) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 28 [14,12,13,13,15,12,14,15,11,14,13,14,11,13,15,13,12,13,15,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 52 [13,13,14,14,14,13,15,15,13,13,14,14,14,14,14,18,14,14,12,13,13,13,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 76 [15,11,13,16,14,11,13,15,14,12,16,14,11,13,14,13,11,16,13,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 100 [14,13,14,13,14,13,14,14,14,13,13,12,14,13,15,12,17,14,11,15,13,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 124 [14,13,12,14,14,11,13,13,14,11,14,14,13,13,14,14,14,14,13,13,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 148 [14,13,14,13,12,15,14,13,12,13,14,11,14,13,16,11,15,14,14,12,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 172 [13,15,11,14,13,14,14,14,14,14,13,14,13,13,14,13,13,14,13,13,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 196 [13,12,14,14,11,13,14,12,11,13,14,16,12,14,18,11,15,13,14,11,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 220 [14,13,14,14,13,13,13,14,14,14,13,13,14,15,12,14,13,13,12,14,15,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 244 [14,11,13,15,14,12,15,15,11,13,14,13,11,14,13,17,14,14,13,14,13,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 70 268 [16,14,13,14,14,14,13,12,14,15,14,12,15,13,11,13,15,13,11,13,13,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 299
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 70 292 [14,11,15,13,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 71) (u := 135) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 28 [13,13,14,12,14,14,13,12,13,13,13,14,12,14,17,14,17,11,14,14,14,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 52 [12,15,14,14,11,13,14,15,11,12,15,15,13,12,13,13,13,12,15,13,12,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 76 [12,14,15,14,13,13,14,14,13,13,11,14,14,15,11,14,14,13,13,15,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 100 [15,11,12,15,14,13,12,13,14,13,15,13,16,12,12,15,13,12,13,14,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 124 [13,13,13,11,14,14,13,11,14,14,13,13,14,13,11,14,14,14,11,12,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 148 [14,13,14,13,13,14,12,12,14,14,12,14,19,13,14,13,14,14,19,13,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 172 [11,14,14,13,13,14,14,11,15,14,14,11,12,13,13,14,12,14,14,13,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 196 [13,14,13,12,13,13,13,14,12,14,14,14,13,11,13,15,12,11,15,14,15,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 220 [11,13,14,15,11,12,15,16,14,12,14,16,13,14,14,13,12,16,14,14,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 244 [13,13,14,14,15,13,11,14,14,12,11,13,16,12,14,14,14,11,14,16,16,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 71 268 [13,13,12,14,14,15,12,16,13,12,13,14,14,12,17,13,18,14,12,14,13,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 299
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 71 292 [14,14,14,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 72) (u := 136) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 27 [15,11,14,16,14,14,12,13,12,14,13,14,14,14,14,14,14,13,13,12,14,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 51 [13,12,13,11,14,12,13,11,14,15,13,13,12,12,11,13,12,15,11,13,14,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 75 [12,15,12,14,14,13,15,13,14,14,13,15,13,14,17,13,14,14,12,14,11,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 99 [11,15,15,14,14,12,13,11,13,12,14,11,14,14,15,14,18,13,15,13,13,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 123 [15,13,12,14,14,14,13,15,15,14,19,12,14,11,13,12,13,11,14,14,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 147 [11,12,12,14,11,15,15,13,14,15,13,15,15,12,15,13,14,13,15,12,15,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 171 [14,13,15,15,12,14,11,12,12,14,11,13,15,14,13,12,14,11,13,12,14,11,20,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 195 [16,15,14,13,13,13,12,14,15,15,13,15,13,13,16,13,17,13,15,14,14,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 219 [14,12,13,11,14,13,16,15,12,13,11,14,12,14,11,13,14,14,17,13,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 243 [14,13,15,14,14,13,12,15,12,13,14,15,14,14,12,15,11,13,12,12,11,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 72 267 [13,12,13,11,13,12,13,11,14,15,13,15,13,12,13,13,13,14,14,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 300
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 72 291 [12,13,12,14,13,16,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 73) (u := 137) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 26 [11,14,14,14,12,15,15,11,12,13,15,11,14,13,15,14,14,12,14,14,12,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 50 [13,14,15,13,12,12,15,12,12,15,16,15,15,11,15,15,16,11,15,14,15,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 74 [11,12,13,14,11,13,17,13,14,13,12,15,14,14,12,14,15,13,14,15,15,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 98 [13,12,16,14,15,14,11,14,13,13,11,13,13,13,16,15,13,11,13,13,16,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 122 [13,15,15,12,13,13,12,12,14,15,14,14,14,13,12,13,14,16,12,17,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 146 [14,14,12,11,14,15,15,14,14,14,11,12,13,15,11,14,17,13,17,13,12,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 170 [12,14,13,14,15,16,13,12,12,14,14,12,14,15,13,17,11,15,14,13,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 194 [14,16,14,11,12,13,13,11,15,15,14,15,13,12,15,14,13,12,14,15,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 218 [12,13,14,14,12,14,15,14,15,11,13,13,13,11,15,15,14,14,16,14,11,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 242 [11,14,14,14,17,14,12,14,13,12,12,15,14,14,15,13,15,12,15,15,15,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 73 266 [15,16,11,12,15,12,11,14,15,14,14,14,14,11,12,14,14,11,13,14,16,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 301
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 73 290 [15,14,12,12,15,16,12,14,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 74) (u := 137) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 26 [14,18,15,15,15,11,15,15,12,11,14,12,12,14,15,12,11,13,13,12,11,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 50 [14,14,15,15,12,14,13,14,13,15,17,14,14,15,14,14,15,12,14,12,13,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 74 [14,12,11,16,14,12,13,14,16,11,14,15,12,11,14,13,12,13,14,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 98 [13,14,13,14,14,14,14,12,14,14,14,15,13,15,15,11,13,14,12,11,14,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 122 [14,14,11,13,15,12,11,15,14,12,13,14,17,14,17,13,13,16,13,15,14,16,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 146 [14,15,13,12,14,14,12,16,11,13,14,12,11,14,14,12,13,15,13,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 170 [14,14,12,16,12,14,14,12,13,15,14,13,15,15,14,16,13,15,13,13,17,14,18,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 194 [14,11,14,15,12,11,15,13,12,13,14,12,11,14,14,12,11,14,13,12,15,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 218 [13,14,13,12,13,13,14,14,13,14,13,14,14,14,13,13,14,14,11,14,14,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 242 [14,12,15,14,13,11,14,15,12,11,14,13,12,15,14,12,14,12,15,14,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 74 266 [17,16,14,14,14,13,12,16,15,14,14,11,13,14,12,11,14,14,12,12,15,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 301
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 74 290 [14,12,11,15,15,12,15,15,16,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
