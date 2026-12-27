import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS23 : List (Nat × Nat × Nat) := [(7,26880,206),(7,26880,207),(7,26880,208),(7,26880,209),(7,26880,210),(7,26880,211),(7,26880,212),(7,26880,213)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS23 : ∀ t ∈ rowsS23, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 206) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 5 [12,14,15,13,12,14,16,13,13,13,14,14,14,13,14,14,13,14,16,13,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 29 [15,11,14,14,14,11,12,15,17,14,12,16,11,13,14,14,11,12,14,13,13,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 53 [15,14,14,13,16,15,14,15,14,14,14,14,15,13,14,14,15,14,11,13,13,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 77 [14,15,13,12,13,11,13,14,15,11,12,14,15,14,12,15,13,13,13,14,13,17,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 101 [14,14,13,12,14,14,15,13,16,14,13,11,16,16,14,11,12,14,13,13,12,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 125 [13,13,11,12,14,13,13,12,15,14,13,15,12,13,14,13,15,14,14,14,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 149 [15,14,14,14,11,15,14,14,11,12,13,14,14,12,13,11,13,13,13,11,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 173 [12,14,14,13,15,14,13,15,14,13,13,14,15,13,14,14,12,16,13,14,16,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 197 [14,11,12,13,13,14,12,14,11,14,13,13,11,12,13,15,15,12,14,14,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 221 [14,12,14,14,14,16,14,18,14,13,13,14,14,16,11,14,15,13,11,12,15,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 245 [14,11,13,15,14,11,12,13,14,13,12,14,16,13,13,14,15,14,13,13,14,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 269 [16,14,13,13,15,15,13,11,14,14,13,11,12,14,13,13,12,15,11,14,18,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 317
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 206 293 [14,14,14,12,16,16,13,14,12,14,15,13,14,13,14,14,13,14,13,14,14,13,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h317 : y < 322
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 206 317 [11,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 207) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 6 [14,14,12,11,12,15,14,11,14,16,14,12,12,15,13,13,13,14,17,14,12,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 30 [12,13,14,13,14,14,15,12,13,11,13,12,13,11,14,15,13,14,16,13,11,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 54 [11,15,14,13,13,12,15,14,13,13,14,16,14,12,17,14,14,12,14,14,15,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 78 [12,13,11,13,12,13,11,14,16,16,14,14,14,11,14,16,13,11,16,16,14,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 102 [14,13,14,14,14,15,12,18,15,14,12,13,14,13,13,14,14,12,14,11,13,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 126 [14,14,12,13,14,13,11,13,14,14,11,14,15,13,13,14,15,15,14,14,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 155
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 207 150 [14,15,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 156
    · obtain rfl : y = 155 := by omega
      exact good_of_flags (r := 7) (x := 207) (y := 155) (n := 14) gsOK [⟨1159,1295,44,-8,-4,-2,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h156 : y < 171
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 207 156 [14,13,14,16,12,14,11,14,12,13,11,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 172
    · obtain rfl : y = 171 := by omega
      exact good_of_flags (r := 7) (x := 207) (y := 171) (n := 14) gsOK [⟨1159,1407,44,8,-4,2,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 172 [12,11,13,15,14,11,14,14,13,13,13,15,15,13,13,14,15,13,12,14,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 196 [14,13,12,14,14,12,14,11,14,12,13,11,14,14,13,14,14,14,11,13,15,17,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 220 [14,13,13,14,14,15,12,14,14,15,15,12,14,15,13,12,13,14,14,15,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 244 [11,14,12,13,11,14,16,15,16,14,14,11,13,13,17,11,14,15,14,13,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 292
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 268 [13,14,14,15,12,15,15,13,12,13,15,13,13,15,14,12,13,11,13,12,13,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h292 : y < 316
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 207 292 [13,14,14,13,11,13,15,14,11,14,18,14,14,14,14,15,12,12,13,15,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h316 : y < 321
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 207 316 [12,12,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 208) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 6 [15,11,14,14,13,11,14,15,14,13,14,12,11,14,13,12,11,15,14,14,14,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 30 [14,13,12,14,15,17,16,14,13,13,13,14,14,16,13,14,14,14,11,13,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 54 [17,14,14,14,12,11,14,13,12,11,14,14,14,15,13,12,14,15,13,12,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 78 [14,14,12,13,14,14,13,14,13,15,14,11,13,14,14,11,13,15,15,15,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 102 [13,12,11,14,15,14,14,14,12,13,15,13,12,14,15,15,14,13,13,13,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 126 [14,13,15,15,11,13,14,14,11,14,13,15,15,15,12,11,14,13,12,11,16,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 150 [13,12,13,14,14,12,15,14,14,14,16,15,17,13,18,16,15,14,14,14,15,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 174 [13,11,13,13,15,16,15,12,11,13,13,12,11,16,15,15,14,13,12,13,13,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 198 [15,14,14,13,14,15,14,13,14,13,14,16,16,14,11,13,15,14,11,13,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 222 [12,11,14,13,12,11,14,16,16,15,13,12,13,14,13,12,13,16,14,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 246 [12,14,14,14,14,14,14,11,13,15,14,11,13,15,14,14,14,12,11,14,13,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 270 [13,13,17,13,12,13,14,13,12,13,14,14,14,15,13,13,13,14,13,14,15,18,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 208 294 [11,14,14,16,11,12,14,14,14,15,12,11,13,13,12,11,14,13,14,15,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 208 318 [14,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 209) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 6 [14,14,12,14,14,13,12,16,14,14,11,14,14,12,11,14,14,12,14,15,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 30 [14,11,13,14,13,13,12,14,15,13,14,13,15,14,13,14,19,15,13,12,14,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 54 [15,15,14,11,15,16,12,11,14,13,12,15,15,14,11,15,14,17,11,13,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 78 [15,13,13,12,12,16,13,14,14,15,14,12,12,14,13,13,12,13,14,15,11,15,17,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 102 [11,13,14,12,13,13,14,11,14,13,13,11,13,13,14,15,12,14,13,12,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 126 [12,16,15,13,14,12,14,15,12,12,14,15,14,11,14,14,12,11,13,14,12,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 150 [11,14,14,14,11,16,14,14,16,12,14,15,14,12,14,16,13,12,16,14,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 174 [13,13,12,13,15,14,11,14,14,12,11,14,14,12,14,15,13,11,12,16,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 198 [15,15,12,15,14,13,12,12,13,13,12,15,14,14,13,12,14,14,13,12,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 222 [14,14,12,11,18,16,12,16,14,13,11,14,13,14,11,12,14,16,13,13,14,15,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 246 [14,14,15,13,13,15,14,13,12,17,13,16,12,13,15,15,11,13,14,12,11,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 270 [14,15,15,11,12,13,13,11,14,15,19,13,14,14,16,14,13,14,15,14,12,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 209 294 [13,12,13,13,12,12,14,15,14,11,14,13,12,11,13,13,12,13,14,15,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 209 318 [11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 210) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 6 [15,13,14,15,12,14,18,14,12,14,14,13,16,13,13,14,14,14,14,11,15,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 30 [13,13,13,13,14,13,11,13,14,13,11,14,14,13,12,12,14,15,14,13,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 54 [13,12,13,19,14,16,13,13,14,14,13,13,11,14,15,15,11,15,13,15,14,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 78 [16,13,13,11,13,14,14,12,14,14,14,15,14,13,12,14,15,14,12,14,13,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 102 [12,14,15,13,13,11,13,15,14,11,13,14,15,14,14,13,11,13,15,14,11,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 126 [12,12,14,15,13,14,13,12,13,15,16,12,14,12,13,15,14,13,15,13,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 150 [14,13,11,14,12,14,13,16,13,11,14,17,14,11,14,17,13,12,13,15,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 174 [12,14,13,13,12,13,14,13,15,13,13,16,13,12,13,11,15,15,14,11,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 198 [13,12,11,13,15,15,11,14,15,13,12,13,14,14,15,14,14,12,13,15,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 222 [15,14,12,12,16,14,13,13,11,14,15,14,11,14,13,15,13,13,13,11,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 246 [14,14,16,12,13,13,14,15,13,16,12,15,15,14,12,14,14,13,13,13,13,15,13,19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 270 [13,11,14,14,13,11,14,13,13,15,14,12,11,13,14,14,11,14,14,13,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 210 294 [14,13,13,12,14,13,15,12,14,14,13,14,14,14,15,13,13,13,11,14,17,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 210 318 [14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 211) (u := 156) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h7 : y < 31
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 7 [14,11,15,13,14,14,13,13,14,14,13,13,14,17,14,13,13,14,13,12,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 31 [12,15,14,11,12,14,16,11,13,14,14,12,14,13,11,12,14,14,11,16,13,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 55 [14,13,14,13,13,15,15,15,15,15,13,15,13,13,15,16,15,12,14,14,11,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 79 [11,14,14,14,12,13,14,11,12,14,14,11,14,14,14,15,12,13,13,14,14,14,15,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 103 [12,13,13,14,12,13,15,14,14,14,12,14,16,11,12,13,16,11,13,15,14,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 127 [11,12,14,15,11,15,12,15,14,14,13,14,13,13,14,13,15,12,14,13,17,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 151 [13,14,13,12,15,13,11,12,13,14,11,13,17,14,12,13,14,11,12,14,15,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 175 [14,16,14,12,18,13,13,12,15,14,13,13,13,13,14,13,13,16,12,15,12,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 199 [12,14,13,11,13,15,14,12,15,14,11,12,15,14,11,14,14,14,15,14,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 223 [12,17,15,13,13,14,14,13,12,15,14,14,13,12,14,14,11,12,14,13,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 247 [12,13,14,11,12,14,14,11,16,15,15,14,14,15,13,15,16,15,15,15,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 271 [13,13,14,15,14,15,12,13,13,11,12,13,13,11,14,13,13,12,15,13,11,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 319
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 211 295 [11,14,13,14,15,12,13,14,13,14,14,17,14,13,13,13,14,14,14,14,14,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h319 : y < 320
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 211 319 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 212) (u := 156) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h7 : y < 31
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 7 [16,14,17,15,15,13,11,13,14,13,11,14,14,14,15,12,14,15,12,12,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 31 [15,16,12,13,14,15,12,13,15,15,14,15,11,14,15,13,11,14,18,14,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 55 [13,15,15,11,14,14,14,14,12,13,14,12,12,15,14,15,15,14,14,12,14,13,17,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 79 [13,14,15,14,13,11,14,13,12,11,13,15,14,14,15,13,11,12,13,14,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 103 [16,12,13,14,14,12,14,16,15,14,13,14,12,12,13,14,12,13,14,14,16,16,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 127 [13,14,11,14,14,15,15,15,12,11,14,14,14,11,14,13,14,14,12,13,13,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 151 [15,15,13,13,14,12,13,12,14,12,14,14,15,14,14,11,13,12,13,11,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 175 [15,15,11,12,14,13,11,14,14,14,14,12,14,14,14,12,12,15,16,15,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 199 [13,13,12,15,16,14,14,13,11,14,14,12,11,14,14,14,15,16,14,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 223 [15,14,13,13,12,13,13,12,12,13,15,14,14,15,14,12,12,14,13,12,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 247 [13,11,17,14,13,11,14,14,16,15,14,15,11,12,14,14,11,14,14,13,14,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 271 [14,12,14,15,14,14,17,13,12,13,16,13,12,15,14,15,15,14,11,15,13,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 319
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 212 295 [15,14,14,13,13,11,12,16,14,11,15,14,14,14,12,14,14,13,12,13,16,16,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h319 : y < 320
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 212 319 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 213) (u := 156) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h7 : y < 31
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 7 [16,15,16,13,11,14,12,14,11,13,12,13,15,13,13,11,16,12,12,11,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 31 [17,15,14,13,14,13,12,14,14,15,13,13,15,14,13,13,13,15,13,15,15,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 55 [12,11,13,12,14,15,14,14,11,14,12,13,11,14,12,14,16,14,14,14,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 79 [14,14,15,13,14,14,14,12,17,13,15,15,14,16,11,14,12,13,11,16,12,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 103 [13,11,12,12,15,11,16,12,15,15,13,16,14,15,13,15,13,14,14,14,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 127 [15,13,14,15,14,14,14,11,14,12,13,11,14,12,13,19,14,14,11,12,12,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 151 [12,14,14,14,14,15,13,15,14,13,15,14,14,14,15,13,13,15,14,16,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 175 [11,14,12,13,11,12,12,13,13,19,14,11,13,12,14,11,14,12,14,13,13,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 199 [15,14,13,14,15,14,13,14,13,15,14,15,14,15,14,15,15,11,15,12,15,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 223 [14,15,14,15,11,15,12,14,11,13,12,16,14,16,15,13,17,12,13,13,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 247 [14,13,13,15,13,14,13,14,15,13,11,14,12,13,11,13,12,14,14,15,13,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 271 [12,11,13,12,15,16,13,15,13,13,14,13,16,14,14,16,14,14,12,14,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 319
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 213 295 [18,15,14,11,13,12,12,11,15,12,14,14,15,14,11,14,12,13,11,14,12,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h319 : y < 320
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 213 319 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
