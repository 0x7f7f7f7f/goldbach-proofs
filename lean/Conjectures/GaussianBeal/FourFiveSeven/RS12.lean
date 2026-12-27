import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS12 : List (Nat × Nat × Nat) := [(7,26880,124),(7,26880,125),(7,26880,126),(7,26880,127),(7,26880,128),(7,26880,129),(7,26880,130),(7,26880,131)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS12 : ∀ t ∈ rowsS12, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 124) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 4 [11,12,14,14,16,12,14,15,13,15,13,14,16,15,15,15,14,15,13,14,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 28 [15,13,11,14,16,14,11,12,13,14,14,12,13,11,13,13,14,11,12,15,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 52 [14,14,13,13,14,15,15,15,14,13,14,15,15,14,14,13,13,15,13,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 76 [12,14,13,13,12,13,11,14,14,13,11,12,13,14,14,12,14,14,13,14,13,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 100 [14,13,14,15,13,14,13,13,14,13,14,15,11,15,14,14,11,12,14,16,14,12,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 124 [13,14,13,11,12,14,15,15,12,13,17,13,13,13,13,15,13,13,13,15,15,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 148 [13,13,15,14,14,11,17,16,15,11,12,13,13,13,12,13,11,14,14,13,11,12,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 172 [18,12,14,14,16,13,13,15,14,12,16,16,13,14,13,16,13,14,13,13,17,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 196 [15,14,11,12,14,14,13,12,12,11,13,15,13,11,12,14,14,15,12,16,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 220 [13,13,14,16,13,13,13,13,14,15,14,14,14,14,13,11,14,14,14,11,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 244 [12,13,11,14,14,14,11,12,13,14,13,12,14,15,14,14,13,14,15,15,14,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 268 [15,15,14,13,14,14,13,14,11,13,14,15,11,12,13,13,13,12,13,11,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 316
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 124 292 [12,14,16,14,12,14,16,14,12,14,14,14,13,15,14,15,15,15,15,13,13,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h316 : y < 323
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 124 316 [14,11,15,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 125) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 4 [14,13,13,15,13,11,14,14,14,11,15,14,13,14,12,14,17,13,12,14,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 28 [14,13,12,13,16,14,13,14,13,12,13,11,13,12,12,11,15,13,15,12,14,12,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 52 [16,15,11,13,16,14,13,13,13,14,12,13,14,14,14,12,13,13,13,12,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 76 [14,14,12,13,11,17,12,14,11,14,15,14,14,13,13,11,14,13,15,11,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 122
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 125 100 [12,14,15,13,13,14,14,17,12,14,15,12,12,16,13,13,14,14,14,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 123
    · obtain rfl : y = 122 := by omega
      exact good_of_flags (r := 7) (x := 125) (y := 122) (n := 15) gsOK [⟨1073,1380,-38,-41,3,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 123 [12,15,11,14,14,13,13,14,13,11,13,15,15,11,13,15,13,14,14,17,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 147 [14,13,12,14,15,12,12,12,15,13,13,15,16,12,13,11,15,12,13,11,15,16,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 171 [16,12,11,12,15,14,11,14,14,14,13,13,13,17,13,13,13,15,14,12,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 204
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 125 195 [13,14,14,14,14,14,12,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 205
    · obtain rfl : y = 204 := by omega
      exact good_of_flags (r := 7) (x := 125) (y := 204) (n := 15) gsOK [⟨1073,1322,-38,41,3,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 205 [12,13,11,13,14,14,14,14,15,11,12,15,14,11,17,14,14,14,13,15,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 229 [14,14,12,15,13,13,12,14,14,13,13,15,14,12,14,11,17,12,14,11,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 277
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 253 [14,13,11,13,13,14,11,14,14,14,13,12,13,14,13,14,13,15,14,12,15,15,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h277 : y < 301
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 125 277 [12,14,12,15,14,15,12,12,11,13,12,14,11,14,14,14,13,15,13,11,13,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h301 : y < 323
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 125 301 [15,14,13,12,14,17,14,12,13,14,14,16,12,14,14,14,12,14,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 126) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 4 [14,14,14,11,12,13,13,11,14,15,14,14,14,12,11,14,14,12,11,13,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 28 [12,13,13,13,12,14,16,15,18,14,14,13,13,15,16,12,14,15,14,14,11,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 52 [11,13,14,14,15,13,12,11,14,13,12,11,14,13,13,15,14,12,14,13,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 76 [13,14,13,15,14,13,15,14,13,14,14,15,14,11,14,14,15,11,13,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 100 [11,13,13,12,11,13,14,13,14,13,12,14,13,13,12,14,15,15,13,14,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 124 [13,13,14,14,14,16,11,13,14,13,11,15,17,15,13,13,12,11,14,14,12,11,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 148 [14,13,12,12,13,14,12,12,14,15,14,15,14,14,13,21,13,13,13,15,13,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 172 [12,14,13,11,12,14,13,15,14,12,11,13,13,12,11,14,14,16,17,15,12,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 196 [12,15,14,14,13,14,14,13,12,13,13,13,14,16,15,13,11,14,14,13,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 220 [14,14,12,11,14,13,12,11,14,14,14,13,13,12,16,13,13,12,14,16,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 244 [16,13,13,15,13,14,13,15,13,11,13,13,14,11,14,15,13,14,13,12,11,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 268 [11,14,15,14,14,14,12,14,14,13,12,13,14,15,14,12,15,16,13,14,13,14,17,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 316
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 126 292 [16,14,11,14,13,14,11,13,14,14,13,14,12,11,13,14,12,11,14,14,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h316 : y < 323
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 126 316 [14,14,12,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 127) (u := 159) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h4 : y < 28
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 4 [16,14,14,13,12,13,15,13,12,16,13,14,11,13,14,12,11,13,15,12,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h28 : y < 52
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 28 [12,14,16,11,13,14,15,15,12,15,13,13,16,13,15,16,13,15,14,17,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 52 [13,12,14,15,13,11,14,13,12,11,16,14,12,13,14,14,11,12,14,14,11,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 76 [15,13,14,14,14,12,13,14,14,12,15,14,15,14,12,15,14,15,12,15,14,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 100 [14,12,11,14,14,12,14,15,13,11,13,15,13,11,13,13,14,15,12,13,13,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 124 [15,14,13,14,15,14,13,12,14,13,13,12,14,16,14,11,13,13,12,11,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 148 [14,13,11,13,14,14,11,13,14,17,13,14,15,14,14,15,13,14,16,13,13,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 172 [12,14,14,14,12,13,14,14,11,13,13,12,11,14,13,12,14,15,14,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 196 [13,14,16,14,13,14,15,13,12,14,14,13,12,16,14,13,13,12,14,16,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 220 [14,11,13,14,12,11,14,14,12,16,14,15,11,15,13,15,11,14,15,13,15,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 244 [14,12,13,13,13,14,15,14,15,13,12,13,14,12,12,13,14,14,11,13,15,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 268 [13,12,14,15,14,11,13,15,14,11,13,17,14,16,13,15,16,13,15,14,13,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 316
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 127 292 [15,13,13,12,15,14,12,12,13,16,13,11,15,14,12,11,14,14,12,14,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h316 : y < 323
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 127 316 [15,14,11,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 128) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 3 [12,13,15,14,13,14,16,12,14,15,15,12,15,13,13,14,16,13,14,14,15,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 27 [14,14,11,13,14,14,14,16,13,11,16,13,14,11,14,13,13,12,13,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 51 [12,13,15,14,12,13,13,13,16,14,13,14,15,14,15,11,14,13,14,11,15,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 75 [13,12,11,13,14,14,11,16,14,13,12,13,15,14,13,13,14,12,13,14,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 99 [12,15,12,15,16,17,14,14,11,14,13,13,11,13,13,14,14,14,13,11,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 123 [15,15,13,12,13,14,13,13,13,16,12,15,15,14,12,13,14,14,13,13,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 147 [15,11,13,14,14,11,13,14,13,13,13,15,11,13,13,16,11,15,14,14,12,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 171 [13,14,13,12,13,13,14,12,15,13,13,16,13,14,14,13,13,13,11,13,15,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 195 [13,13,14,14,13,11,14,16,16,11,14,13,14,12,13,14,14,13,13,14,12,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 219 [12,14,14,17,16,15,12,15,12,13,14,11,14,14,14,11,13,14,13,14,16,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 243 [14,15,11,14,14,14,12,12,14,14,13,15,16,12,13,13,14,12,15,13,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 267 [15,13,14,14,11,14,15,13,11,14,13,13,14,14,13,11,13,14,14,11,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 128 291 [14,15,14,13,14,13,12,13,14,14,12,14,15,13,14,13,15,14,14,13,15,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 128 315 [13,11,15,14,14,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 129) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 3 [13,11,12,14,15,11,13,14,14,13,14,12,14,14,14,14,15,15,14,14,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 27 [15,15,14,14,12,13,15,11,12,13,12,11,13,15,13,12,14,14,11,12,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 51 [14,15,13,12,14,15,14,14,13,14,14,14,13,15,15,12,12,14,14,13,17,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 75 [11,12,15,14,11,13,14,14,12,12,13,11,12,13,15,11,13,14,17,16,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 99 [15,14,14,15,13,14,13,16,15,16,14,14,14,15,12,15,17,11,12,14,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 123 [14,12,14,16,11,12,13,17,11,14,13,14,16,13,14,13,13,14,13,14,15,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 147 [14,14,13,14,14,16,15,12,14,15,11,12,15,14,11,12,13,12,12,13,15,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 171 [14,11,15,15,13,13,13,14,14,13,14,15,15,14,14,13,14,14,13,14,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 195 [12,18,14,11,12,15,14,11,14,14,14,12,13,14,11,12,18,15,11,15,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 219 [16,15,14,13,14,15,14,14,15,16,14,14,14,15,17,13,14,12,15,14,11,12,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 243 [11,13,13,13,12,13,15,11,12,14,14,11,17,14,13,13,12,12,15,15,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 267 [13,14,13,15,13,12,13,15,13,14,12,14,14,11,12,13,13,11,14,15,13,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 129 291 [11,12,15,14,11,14,13,16,15,12,13,13,13,13,13,16,15,13,14,14,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 129 315 [13,14,14,12,15,14,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 130) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 3 [15,14,12,11,13,14,14,14,14,15,11,12,14,14,11,15,15,14,13,12,15,17,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 27 [16,14,16,14,13,13,12,13,13,13,12,14,18,14,16,14,11,13,13,12,11,14,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 51 [13,15,14,11,14,14,13,11,16,15,16,15,12,14,15,13,12,13,13,17,14,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 75 [13,14,13,12,13,15,15,15,13,11,16,13,12,11,14,14,14,14,15,14,11,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 99 [11,13,15,14,13,12,13,15,13,12,13,14,13,14,15,13,12,12,14,15,12,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 123 [14,14,11,14,16,18,11,13,14,14,16,13,13,11,14,13,13,11,13,15,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 147 [14,15,12,15,14,14,14,15,17,12,12,14,15,12,13,16,19,15,13,11,15,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 171 [17,16,13,14,13,15,11,16,14,13,11,16,13,15,14,12,14,14,13,12,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 195 [14,14,12,17,15,14,12,14,13,14,14,14,11,16,14,12,11,13,15,14,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 219 [13,15,13,11,14,14,15,14,12,15,13,12,12,14,15,14,14,14,14,12,12,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 243 [13,15,15,15,13,11,14,14,14,11,16,14,13,17,13,14,11,13,15,14,11,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 267 [15,12,14,13,13,12,13,15,14,15,15,14,12,12,13,14,12,14,15,13,17,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 130 291 [14,13,11,13,14,14,15,14,15,11,13,18,16,11,13,14,15,15,12,13,14,12,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 130 315 [13,14,13,14,14,12,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 131) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 3 [13,13,14,14,14,12,14,15,11,14,12,15,11,13,12,14,15,13,13,11,13,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 27 [14,12,15,16,17,15,15,14,14,15,14,14,14,15,14,15,13,14,14,15,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 51 [14,11,14,12,13,11,13,12,13,13,13,13,11,13,12,14,11,12,12,14,13,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 75 [14,14,13,15,15,14,14,13,14,14,13,14,14,13,15,14,14,14,11,14,12,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 99 [12,13,14,13,13,11,14,12,14,11,14,12,14,17,13,13,12,12,15,13,14,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 123 [15,15,13,14,13,13,14,15,14,14,14,11,15,12,13,11,14,12,13,13,16,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 163
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 7 131 147 [12,12,11,14,12,14,15,13,13,14,13,13,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 131) (y := 163) (n := 15) gsOK [⟨1223,1351,-32,0,4,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 164 [15,13,14,13,13,13,13,13,14,16,14,11,13,12,12,11,13,12,15,16,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 188 [12,14,11,15,12,13,14,14,15,14,13,14,13,14,16,15,15,14,14,13,13,16,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 212 [14,14,17,13,11,14,12,13,11,13,12,13,14,14,14,11,13,12,13,11,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 236 [13,15,13,14,14,13,13,13,13,14,14,15,15,13,14,13,13,15,15,14,14,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 260 [13,11,14,12,14,13,13,13,11,13,12,14,11,14,12,14,16,13,13,14,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 131 284 [15,13,15,14,13,13,15,13,13,15,15,17,15,15,11,14,12,13,11,13,12,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 324
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 7 131 308 [13,11,13,12,15,11,14,12,15,14,12,14,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
