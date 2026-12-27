import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS22 : List (Nat × Nat × Nat) := [(7,26880,198),(7,26880,199),(7,26880,200),(7,26880,201),(7,26880,202),(7,26880,203),(7,26880,204),(7,26880,205)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS22 : ∀ t ∈ rowsS22, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 198) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 3 [11,14,14,14,13,16,14,11,14,13,17,11,13,13,13,15,14,14,14,13,15,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 27 [14,14,12,13,13,13,14,16,16,12,13,15,13,11,14,15,12,11,16,15,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 51 [11,14,16,14,11,14,13,14,13,14,13,13,14,13,14,12,14,13,13,12,15,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 75 [16,15,12,14,15,14,11,14,14,13,11,13,14,14,13,13,14,11,13,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 99 [13,14,13,14,15,16,12,13,12,14,15,14,12,14,14,13,14,14,15,12,14,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 123 [14,15,14,11,17,14,14,13,12,13,11,14,14,13,11,14,13,14,16,16,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 147 [15,12,14,15,15,12,14,14,13,14,17,13,12,13,15,13,11,14,15,13,11,13,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 171 [14,14,14,11,15,15,14,11,16,14,14,13,14,15,16,14,13,14,12,14,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 195 [12,13,13,13,18,12,13,15,13,11,15,14,14,11,15,14,14,13,13,14,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 219 [11,14,12,15,15,14,13,14,14,14,14,12,14,13,14,12,14,13,14,13,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 243 [14,14,11,13,15,14,11,15,15,13,13,13,15,11,13,14,13,11,14,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 267 [13,14,14,13,12,13,15,13,12,13,12,13,15,15,15,12,12,15,14,11,14,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 198 291 [15,15,14,13,14,13,11,13,14,15,11,15,15,14,14,13,13,15,14,14,14,12,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 198 315 [13,12,13,15,14,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 199) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 4 [14,14,15,14,11,14,15,12,11,14,13,13,12,15,15,11,12,14,13,11,15,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 28 [13,14,15,12,14,15,14,16,13,14,15,14,12,14,13,15,12,15,14,14,15,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 52 [13,11,15,17,14,12,14,14,11,12,14,15,11,15,16,16,12,13,14,14,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 76 [15,16,14,14,15,13,12,17,14,13,14,14,18,12,11,13,13,15,11,17,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 111
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 199 100 [15,11,12,14,15,11,13,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 112
    · obtain rfl : y = 111 := by omega
      exact good_of_flags (r := 7) (x := 199) (y := 111) (n := 14) gsOK [⟨1487,1599,36,-52,-2,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h112 : y < 136
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 112 [13,12,13,13,13,15,15,14,15,19,12,14,14,14,13,15,15,15,12,11,16,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h136 : y < 160
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 136 [15,14,14,12,14,14,11,12,13,15,11,13,14,13,12,15,14,13,12,13,14,17,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 184
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 160 [15,14,13,15,14,14,16,15,14,18,13,13,11,14,14,15,11,14,14,14,12,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h184 : y < 208
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 184 [12,14,14,11,14,14,16,12,13,15,15,12,12,15,15,16,14,13,13,14,12,19,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 215
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 199 208 [16,15,14,13,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 216
    · obtain rfl : y = 215 := by omega
      exact good_of_flags (r := 7) (x := 199) (y := 215) (n := 13) gsOK [⟨1487,1103,36,52,-2,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 216 [13,11,13,13,14,12,15,14,11,12,15,13,11,15,14,17,12,15,13,13,12,12,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 240 [14,14,13,17,12,13,15,14,13,15,15,14,14,13,11,13,14,13,11,15,15,15,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 264 [13,11,12,14,14,11,14,18,15,12,13,14,13,12,15,13,14,16,12,16,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 199 288 [15,13,13,15,14,15,14,11,15,13,13,11,15,14,15,12,14,13,11,12,16,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 323
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 199 312 [14,14,12,12,15,13,12,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 200) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 4 [15,15,15,12,15,13,13,12,13,16,13,15,15,11,12,13,15,11,12,14,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 28 [11,13,13,12,11,14,15,15,16,14,15,13,14,14,13,15,15,14,14,13,12,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 52 [12,13,14,14,12,14,11,12,14,15,11,12,14,15,14,14,12,11,13,15,14,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 76 [15,13,13,13,15,12,13,13,14,14,13,14,14,12,14,13,14,12,12,14,13,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 100 [12,14,13,11,12,14,15,14,14,14,11,13,14,15,11,14,17,17,15,13,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 124 [15,15,15,13,16,16,12,13,13,14,12,15,15,14,15,13,11,12,14,12,11,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 148 [13,13,13,11,13,15,17,11,14,16,13,14,14,13,14,13,14,13,13,14,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 172 [18,16,13,12,13,13,13,15,14,11,12,12,13,11,12,13,15,13,15,16,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 196 [11,16,15,13,16,16,15,13,13,13,13,14,15,17,17,13,12,16,14,13,12,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 220 [15,13,11,12,14,14,11,12,13,16,13,14,12,11,13,13,13,11,14,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 244 [14,12,16,13,13,14,15,15,15,12,13,16,13,12,12,14,14,16,13,11,12,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 268 [12,14,12,13,14,13,11,13,13,14,11,14,14,14,15,15,13,14,13,13,15,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 316
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 200 292 [15,13,12,12,13,14,12,13,13,14,16,14,11,12,15,14,11,12,16,15,14,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h316 : y < 323
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 200 316 [14,14,15,11,16,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 201) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 4 [15,13,14,14,13,12,15,13,14,12,13,13,17,14,13,14,14,14,15,14,14,16,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 28 [15,13,11,12,14,14,13,14,14,11,13,12,14,11,13,12,13,15,13,14,13,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 52 [16,16,12,15,14,14,14,13,13,13,13,16,14,14,14,11,17,18,12,11,16,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 76 [16,14,11,15,12,13,11,13,12,13,15,14,13,15,13,12,14,15,15,12,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 122
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 201 100 [12,13,13,13,16,14,15,13,11,14,13,14,11,14,18,14,17,15,15,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 123
    · obtain rfl : y = 122 := by omega
      exact good_of_flags (r := 7) (x := 201) (y := 122) (n := 14) gsOK [⟨1629,1380,38,-41,3,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 123 [11,14,12,14,14,13,16,15,15,12,12,15,15,12,14,15,14,12,13,13,17,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 147 [15,14,11,13,14,13,11,12,14,15,14,15,13,11,17,12,13,11,17,12,13,16,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 171 [14,12,12,14,14,14,12,14,16,16,15,12,17,14,14,12,13,16,14,11,15,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 204
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 201 195 [16,16,15,14,14,13,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 205
    · obtain rfl : y = 204 := by omega
      exact good_of_flags (r := 7) (x := 201) (y := 204) (n := 14) gsOK [⟨1629,1322,38,41,3,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 205 [11,13,12,15,15,17,14,17,13,12,13,14,14,12,13,16,13,15,13,13,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 229 [14,14,11,16,15,13,11,13,15,13,14,15,14,11,13,12,13,11,16,12,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 253 [16,15,12,12,17,17,12,14,14,14,15,14,13,14,13,14,14,13,16,11,15,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 301
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 201 277 [12,14,14,13,15,13,11,13,12,14,11,14,12,14,14,13,13,14,12,12,13,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h301 : y < 323
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 201 301 [15,14,14,15,13,13,14,13,13,18,14,14,11,14,14,15,11,13,14,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 202) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 4 [12,11,14,15,15,11,13,14,13,14,12,14,16,15,14,14,13,14,14,14,15,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 28 [14,14,12,14,14,16,12,11,14,13,13,11,16,12,14,13,14,12,11,13,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 52 [15,15,14,13,17,14,13,14,15,16,15,12,15,15,17,13,16,13,15,12,14,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 76 [11,14,14,18,11,14,12,13,13,14,12,11,13,17,14,11,13,14,14,14,13,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 100 [15,14,13,14,15,15,16,14,14,13,13,13,12,13,14,13,12,11,14,14,13,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 124 [17,14,18,12,11,12,16,14,11,14,16,14,12,14,17,15,15,15,15,15,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 148 [14,13,13,15,14,12,13,15,13,12,11,15,13,13,11,15,12,13,14,16,12,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 172 [14,11,14,15,13,13,13,14,15,14,13,15,15,15,15,15,17,14,12,14,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 196 [15,12,12,11,17,14,18,11,13,12,13,13,14,12,11,14,14,14,11,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 220 [15,16,15,13,14,14,15,13,14,16,14,13,13,14,13,12,13,18,14,12,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 244 [11,14,12,17,13,14,12,11,14,15,14,11,15,14,15,14,17,15,16,12,15,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 268 [14,13,17,13,13,15,15,13,12,13,14,14,12,11,13,13,13,11,15,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 316
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 202 292 [11,15,14,14,11,14,13,16,15,14,16,14,13,14,13,14,13,15,15,14,12,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h316 : y < 323
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 202 316 [14,12,16,16,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 203) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 5 [15,13,11,14,16,14,13,13,13,11,13,13,14,11,16,16,12,17,16,13,12,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 29 [13,15,13,12,13,14,13,12,14,14,15,14,15,13,14,11,14,14,14,11,12,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 53 [13,14,11,12,14,14,11,14,15,12,14,13,12,12,14,14,13,15,14,12,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 77 [12,13,14,13,14,13,13,18,11,13,14,14,11,13,15,13,15,13,13,11,14,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 101 [14,14,12,14,12,14,12,14,13,13,14,14,13,12,13,14,14,12,13,16,17,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 125 [15,11,14,15,13,11,14,14,16,13,13,12,11,12,13,14,11,16,14,12,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 149 [13,15,16,14,18,15,12,15,16,12,12,14,14,14,14,13,14,14,11,12,16,15,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 173 [17,13,15,15,13,11,14,14,14,11,13,15,12,14,14,12,12,12,14,13,16,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 197 [14,16,13,12,16,13,14,15,18,15,14,11,13,14,14,11,14,14,14,13,13,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 221 [12,14,11,14,14,12,16,13,13,12,13,13,16,14,15,13,12,13,13,13,12,17,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 245 [14,14,14,14,11,13,14,14,11,12,14,15,13,13,13,11,12,13,13,11,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 269 [13,12,12,14,14,15,14,14,12,12,13,13,13,12,14,14,15,14,15,14,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 317
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 203 293 [13,11,13,16,14,15,12,13,11,13,15,17,11,15,15,12,13,14,14,12,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h317 : y < 322
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 203 317 [15,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 204) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 5 [14,14,14,15,14,15,14,11,13,15,17,11,14,13,13,14,13,14,11,12,15,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 29 [14,16,16,13,14,13,14,14,13,14,15,12,14,15,13,14,12,13,13,13,14,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 53 [11,13,14,12,11,13,14,13,13,14,14,11,13,15,14,11,14,16,14,15,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 77 [13,12,14,16,12,15,14,14,14,13,15,13,13,15,14,15,14,11,15,14,14,11,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 101 [14,15,14,14,11,14,16,13,11,13,15,15,16,12,14,16,13,13,14,14,15,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 126
    · obtain rfl : y = 125 := by omega
      exact good_of_flags (r := 7) (x := 204) (y := 125) (n := 13) gsOK [⟨1380,1629,41,-38,-3,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 126 [12,12,16,13,14,14,14,14,14,11,14,15,13,11,14,14,14,14,14,15,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 150 [11,13,15,16,13,12,14,16,13,13,16,14,17,15,17,14,15,14,13,15,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 174 [15,13,11,13,14,12,11,16,14,13,14,13,13,11,14,15,14,11,14,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 201
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 204 198 [15,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 202
    · obtain rfl : y = 201 := by omega
      exact good_of_flags (r := 7) (x := 204) (y := 201) (n := 14) gsOK [⟨1380,1073,41,38,-3,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 202 [15,15,14,15,14,13,13,13,15,14,12,16,15,16,14,11,13,15,13,11,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 226 [14,15,11,13,13,15,11,14,15,14,15,13,14,15,14,14,13,14,15,12,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 250 [14,16,13,13,15,14,15,14,11,13,15,13,11,13,14,13,14,14,13,11,12,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 298
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 274 [15,14,15,14,13,13,13,12,13,14,16,14,12,15,13,14,13,13,14,14,13,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h298 : y < 322
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 204 298 [15,11,14,15,12,11,13,14,13,13,13,13,11,17,15,14,11,14,15,13,16,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 205) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 5 [14,13,12,13,15,14,14,14,14,12,13,14,14,12,15,15,11,14,13,13,11,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 29 [15,16,13,11,13,15,14,11,15,15,13,14,13,16,16,12,14,14,14,12,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 53 [13,15,12,14,14,16,12,14,14,11,14,13,13,11,12,12,14,14,15,14,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 77 [11,14,13,15,15,13,14,14,12,13,15,14,12,15,16,14,15,14,13,12,12,13,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 101 [15,16,11,16,14,12,11,13,15,14,13,17,14,11,13,14,13,11,14,15,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 125 [13,12,14,13,14,12,14,13,15,15,14,14,12,15,14,15,12,14,14,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 149 [14,15,14,13,14,13,11,13,14,13,11,14,16,13,15,14,15,13,12,14,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 173 [14,14,13,16,13,12,13,14,14,12,14,14,11,16,13,16,11,13,14,15,16,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 197 [13,13,13,11,13,15,13,14,14,15,14,12,13,13,13,12,13,17,14,14,16,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 221 [13,15,12,15,15,11,15,13,12,11,13,13,16,14,15,15,11,13,15,13,11,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 245 [15,16,14,14,12,13,13,13,12,14,15,14,14,12,12,12,13,14,13,12,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 269 [14,13,11,15,13,14,15,14,14,11,13,14,13,11,15,15,13,14,14,16,15,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 317
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 205 293 [14,12,14,15,16,14,13,14,12,13,13,14,12,15,16,11,14,13,13,11,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h317 : y < 322
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 205 317 [16,13,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
