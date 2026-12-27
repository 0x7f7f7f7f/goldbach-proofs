import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS11 : List (Nat × Nat × Nat) := [(7,26880,116),(7,26880,117),(7,26880,118),(7,26880,119),(7,26880,120),(7,26880,121),(7,26880,122),(7,26880,123)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS11 : ∀ t ∈ rowsS11, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 116) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 6 [14,13,15,14,11,15,14,14,11,14,15,14,15,14,14,14,14,15,14,12,15,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 30 [14,14,12,13,18,14,12,13,15,14,11,14,14,13,11,14,13,13,15,14,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 54 [14,11,14,13,13,13,13,13,14,13,14,13,12,14,15,13,12,15,13,14,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 78 [12,16,16,11,15,14,13,11,13,14,14,13,14,14,11,14,14,14,11,13,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 102 [13,14,14,14,13,12,14,16,14,12,13,15,13,14,15,13,12,14,14,17,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 126 [11,12,13,14,13,16,17,11,15,13,14,11,15,13,15,15,14,14,14,12,15,14,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 150 [14,15,12,13,13,14,14,13,14,12,12,14,13,11,14,14,12,11,13,14,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 174 [11,16,14,15,11,13,15,12,14,13,13,15,15,13,15,12,13,14,16,12,17,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 198 [13,12,12,14,14,14,11,17,14,14,11,14,15,13,13,15,14,11,14,15,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 222 [13,14,14,14,14,13,13,13,12,13,13,13,12,13,14,14,13,14,14,12,13,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 246 [15,15,12,11,13,13,14,13,13,15,11,13,15,14,11,14,13,14,14,13,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 270 [13,12,13,15,14,12,13,13,15,13,14,13,12,14,14,14,11,14,15,14,11,13,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 116 294 [12,13,14,11,13,15,15,11,13,15,14,14,14,13,15,14,15,13,12,14,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 116 318 [15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 117) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 6 [14,15,11,15,13,16,11,17,14,15,12,13,15,11,12,14,14,11,13,15,14,12,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 30 [14,12,12,15,16,14,13,15,13,12,13,12,14,15,13,14,14,13,13,11,15,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 54 [14,14,14,12,14,14,11,12,15,15,11,15,14,13,12,14,13,14,12,13,14,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 78 [15,14,13,13,13,15,14,13,15,14,15,14,11,14,14,12,11,15,14,13,12,13,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 102 [12,14,14,11,14,14,14,12,12,13,14,12,16,15,13,14,13,14,15,14,12,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 126 [12,15,13,15,13,11,14,18,13,11,13,15,13,12,14,14,11,12,15,13,11,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 150 [12,14,14,13,12,13,14,18,15,14,13,15,13,15,13,15,14,14,16,17,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 174 [13,13,11,14,15,16,12,14,15,11,12,13,14,11,14,15,13,12,13,17,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 198 [14,15,12,14,15,12,12,13,15,13,14,14,14,16,15,11,14,14,12,11,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 222 [14,14,11,12,15,13,11,14,14,15,12,12,13,14,12,13,16,14,16,13,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 246 [14,14,15,13,14,16,14,14,11,14,14,13,11,14,14,16,12,15,15,11,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 270 [14,14,13,12,12,14,16,12,14,14,13,14,14,15,14,12,13,12,14,15,13,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 117 294 [12,11,13,15,12,11,13,16,14,12,13,13,11,12,15,14,11,15,14,17,12,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 117 318 [12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 118) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 6 [14,12,13,15,13,12,13,16,13,16,16,11,12,14,14,11,12,16,15,14,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 30 [14,13,11,16,14,15,14,15,13,15,13,14,15,14,15,14,15,13,12,13,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 54 [15,14,13,14,11,12,13,14,11,12,16,15,15,16,14,11,14,14,14,11,16,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 78 [13,14,13,15,13,15,14,15,13,14,15,12,13,15,13,12,13,15,13,15,14,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 102 [15,11,12,14,16,12,14,13,11,14,14,14,11,14,14,14,15,15,14,16,14,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 126 [16,16,15,14,12,13,14,13,12,14,14,14,15,13,11,12,14,14,11,12,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 150 [13,11,15,16,14,11,15,16,13,15,13,13,12,13,12,14,14,15,14,15,16,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 174 [15,12,13,14,13,14,13,11,12,13,14,11,12,13,15,14,14,14,11,13,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 198 [16,15,15,13,13,15,13,15,14,16,15,13,14,14,12,14,13,14,12,13,14,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 222 [11,12,15,13,11,12,14,15,13,15,14,11,13,15,13,11,15,14,14,15,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 246 [14,14,14,14,16,14,15,12,13,13,14,12,13,15,15,15,15,11,12,13,13,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 270 [14,14,15,13,11,13,14,14,11,14,16,14,15,14,16,14,14,15,13,16,14,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 118 294 [12,13,13,14,12,12,13,14,15,15,11,12,14,13,11,12,15,15,14,15,14,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 118 318 [14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 119) (u := 157) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 6 [14,14,13,12,14,18,13,12,15,15,13,13,12,14,14,13,13,13,16,14,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 30 [11,12,16,13,13,14,14,11,14,12,15,11,16,12,15,15,12,13,14,13,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 54 [12,13,17,14,14,12,13,14,12,14,14,14,14,11,14,13,14,11,13,13,14,13,18,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 78 [11,14,12,13,11,14,12,15,15,14,15,13,15,12,15,15,15,12,15,15,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 102 [13,14,14,13,14,15,11,15,14,13,11,14,14,14,15,13,16,11,13,12,13,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 126 [14,14,14,14,16,13,12,12,15,14,12,15,14,15,13,12,16,15,15,14,14,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 150 [14,15,14,11,12,14,15,13,14,15,11,15,12,15,11,16,12,15,14,13,15,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 174 [14,15,13,12,16,13,14,13,15,15,15,12,14,16,14,15,11,13,15,12,11,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 198 [13,14,13,11,13,12,14,11,14,12,15,14,15,13,13,14,12,13,14,16,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 222 [13,13,14,14,15,13,14,15,15,11,15,15,16,11,15,14,15,13,16,15,11,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 246 [11,13,12,15,17,13,14,14,14,12,14,14,14,12,14,14,14,14,12,13,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 270 [17,13,11,14,14,14,11,13,13,14,12,15,16,11,15,12,16,11,14,12,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 119 294 [15,12,12,12,14,14,12,14,15,14,14,14,14,13,12,13,14,15,15,11,14,17,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 119 318 [13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 120) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 5 [11,13,14,14,11,13,15,13,14,14,14,15,12,14,15,13,14,14,16,13,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 29 [14,12,15,15,13,12,11,14,13,14,11,13,12,13,14,14,12,11,13,14,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 53 [14,13,14,15,15,15,13,15,14,14,12,14,12,14,13,16,15,13,12,14,17,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 77 [15,16,13,11,13,12,17,15,13,12,11,14,13,14,11,16,15,13,13,13,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 101 [14,13,14,13,15,14,15,12,13,14,14,12,16,14,14,12,11,15,14,12,11,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 125 [14,16,12,11,13,14,14,11,13,14,13,14,13,14,14,12,14,16,15,13,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 149 [14,14,16,14,12,14,16,15,12,11,13,15,13,11,15,12,13,15,14,12,11,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 173 [11,14,15,14,14,13,13,14,14,13,15,16,14,12,14,13,14,13,13,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 197 [13,12,11,15,14,14,11,14,12,12,14,16,12,11,14,14,15,11,14,14,13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 221 [15,13,14,13,14,13,12,14,15,14,13,13,16,15,12,14,14,13,12,11,13,16,17,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 245 [14,12,13,15,15,12,11,15,17,14,11,14,16,15,14,13,12,14,12,14,14,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 269 [15,16,13,14,13,15,13,12,14,13,14,12,11,14,14,14,11,13,12,13,14,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 317
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 120 293 [13,16,15,11,13,14,14,13,14,14,16,13,13,14,15,14,12,15,14,13,13,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h317 : y < 322
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 120 317 [12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 121) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 5 [12,13,11,12,14,14,14,15,15,11,13,14,13,11,14,14,12,13,14,13,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 29 [16,13,14,12,13,15,13,12,15,14,14,14,12,13,14,11,12,13,13,11,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 53 [14,12,11,13,13,15,11,14,14,12,16,13,12,12,14,15,14,13,14,15,12,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 77 [12,15,13,13,16,16,15,14,11,12,14,15,11,15,13,13,14,13,12,11,13,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 101 [16,15,12,13,13,15,12,14,14,14,14,14,13,12,14,15,12,12,14,14,15,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 125 [13,11,13,14,13,11,14,13,14,13,16,15,11,14,15,16,11,14,15,12,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 149 [13,14,14,15,14,15,12,14,15,13,12,15,13,14,19,13,13,15,11,14,16,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 173 [14,15,13,13,14,11,15,13,14,11,15,14,12,15,15,13,12,15,15,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 197 [13,13,14,12,14,15,13,16,15,13,13,11,12,16,13,11,14,14,13,14,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 221 [14,14,11,15,15,12,14,15,13,12,12,13,14,13,14,15,12,16,14,12,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 245 [15,13,14,15,11,14,15,14,11,16,14,14,13,15,13,11,12,13,15,11,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 269 [13,13,12,12,13,13,14,14,12,12,14,14,12,12,14,14,12,13,13,13,15,11,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 317
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 121 293 [13,11,13,14,15,16,13,13,11,13,13,14,11,14,14,12,14,14,13,12,16,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h317 : y < 322
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 121 317 [14,12,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 122) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 5 [15,14,15,13,15,14,15,11,14,13,14,11,13,16,14,15,14,16,11,14,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 29 [15,15,17,15,14,14,12,12,15,14,15,13,14,13,14,12,13,15,13,13,14,14,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 53 [11,13,16,12,11,14,14,14,13,13,13,11,12,14,13,11,14,14,14,14,12,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 77 [13,14,14,15,13,15,14,13,12,13,14,15,13,14,14,18,13,11,14,14,13,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 101 [14,14,15,14,11,13,13,13,11,13,14,14,15,15,13,14,12,12,14,13,14,16,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 126
    · obtain rfl : y = 125 := by omega
      exact good_of_flags (r := 7) (x := 122) (y := 125) (n := 14) gsOK [⟨1322,1629,-41,-38,-3,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 126 [12,14,14,14,13,13,14,15,14,11,13,14,13,11,14,14,14,13,14,14,11,12,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 150 [11,14,15,14,16,12,14,14,13,12,16,15,15,15,16,15,15,12,13,13,14,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 174 [15,14,11,12,15,12,11,13,14,14,14,14,13,11,13,14,14,11,13,15,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 201
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 122 198 [14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 202
    · obtain rfl : y = 201 := by omega
      exact good_of_flags (r := 7) (x := 122) (y := 201) (n := 14) gsOK [⟨1322,1073,-41,38,-3,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 202 [16,15,15,14,14,13,12,12,13,14,15,15,14,14,13,11,14,14,13,11,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 226 [13,14,11,13,14,14,11,14,18,14,14,14,16,14,13,12,14,14,15,13,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 250 [12,13,15,12,14,14,14,13,11,13,14,12,11,14,14,14,14,14,14,11,12,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 298
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 274 [15,15,13,14,13,14,15,13,12,14,14,14,14,15,14,15,12,12,14,14,15,18,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h298 : y < 322
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 122 298 [16,11,13,14,13,11,15,14,16,13,15,13,11,13,14,14,11,16,14,15,13,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 123) (u := 158) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h5 : y < 29
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 5 [14,14,12,13,16,14,14,14,12,12,13,15,17,12,14,16,11,13,14,13,11,15,16,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h29 : y < 53
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 29 [13,15,13,11,14,14,15,11,14,15,13,17,14,17,13,12,13,13,17,12,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 53 [13,14,12,14,16,14,12,14,14,11,16,15,13,11,13,13,13,16,15,13,11,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 77 [11,15,16,13,14,13,14,14,12,12,14,12,12,14,15,14,14,13,14,12,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 101 [17,15,11,14,14,14,11,14,12,14,13,13,14,11,14,14,15,11,14,14,13,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 125 [16,12,12,14,14,12,14,14,14,13,16,13,12,14,16,14,12,17,15,11,15,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 149 [13,12,14,13,14,14,11,13,15,12,11,14,14,13,15,14,14,14,12,12,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 173 [13,13,13,12,13,12,14,12,15,12,15,17,11,14,15,13,11,13,15,14,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 197 [13,14,12,11,15,13,15,14,14,13,13,12,15,14,13,12,14,14,14,13,12,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 221 [13,14,12,15,17,11,14,14,14,11,13,13,14,14,15,14,11,12,13,12,11,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 245 [14,13,15,15,12,14,13,14,12,13,15,15,14,14,13,12,14,15,15,12,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 269 [15,13,11,14,13,14,14,15,13,11,18,13,13,11,13,17,13,17,14,15,13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 317
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 123 293 [14,12,13,16,14,15,15,15,12,13,13,13,12,15,13,11,18,16,13,11,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h317 : y < 322
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 123 317 [15,14,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
