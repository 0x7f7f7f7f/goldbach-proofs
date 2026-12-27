import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS16 : List (Nat × Nat × Nat) := [(7,26880,154),(7,26880,155),(7,26880,156),(7,26880,157),(7,26880,158),(7,26880,159),(7,26880,160)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS16 : ∀ t ∈ rowsS16, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 154) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 0 [14,17,14,13,13,14,13,14,14,17,14,12,13,11,14,12,16,11,13,14,13,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 24 [11,13,12,13,11,14,15,15,14,12,14,15,12,13,13,13,14,14,14,14,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 48 [15,14,14,16,12,14,11,13,12,15,11,13,14,14,13,12,13,11,13,12,14,11,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 72 [14,14,13,14,13,14,13,14,14,14,14,15,13,16,13,14,13,15,14,15,14,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 96 [14,12,13,11,13,15,13,14,12,14,11,13,12,14,11,15,14,14,14,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 120 [13,15,15,15,15,13,14,15,13,12,14,12,15,13,12,13,11,14,12,13,11,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 144 [15,12,14,11,13,12,14,11,13,14,13,14,14,14,14,17,13,14,15,16,16,13,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 168 [14,14,14,13,14,14,14,12,14,11,14,12,13,11,15,14,14,15,12,13,11,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 192 [11,14,15,12,14,12,13,15,13,13,15,16,15,15,14,13,13,13,13,13,13,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 216 [12,14,11,14,12,13,11,13,14,15,13,12,14,11,13,12,13,11,14,15,14,16,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 240 [13,15,13,16,14,14,13,14,13,14,14,13,14,13,13,15,16,12,13,11,13,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 264 [14,14,14,13,12,15,11,14,12,14,11,15,14,14,15,16,13,14,14,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 154 288 [14,14,12,15,13,12,13,15,15,14,12,13,11,14,12,13,11,16,14,14,14,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 154 312 [14,12,14,11,14,18,14,14,13,13,14,13,13,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 155) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 0 [14,14,12,14,15,12,12,14,14,14,15,15,13,12,13,13,12,12,14,14,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 24 [15,12,11,15,13,16,13,17,13,11,12,13,15,11,14,13,14,14,13,12,12,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 48 [14,13,14,14,16,13,12,13,15,14,12,15,15,14,16,11,14,14,13,11,14,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 72 [14,15,11,12,14,13,11,14,14,15,16,13,12,15,14,12,12,16,14,14,15,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 96 [14,16,14,12,14,13,14,16,11,14,15,13,11,14,15,13,14,15,14,11,12,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 120 [13,14,13,15,13,12,14,13,12,12,13,14,14,14,15,16,12,13,14,14,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 144 [14,11,13,14,13,11,13,16,15,15,15,16,11,12,13,14,11,12,14,19,13,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 168 [14,12,12,15,15,16,15,15,13,12,13,13,14,12,14,13,14,14,11,13,13,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 192 [15,14,13,14,14,11,12,13,14,11,13,15,14,14,13,12,13,14,12,12,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 216 [15,13,12,13,15,14,12,15,14,14,13,11,14,15,13,11,14,15,15,14,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 240 [14,15,11,13,15,15,14,13,12,13,13,12,12,15,14,16,15,14,13,12,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 264 [15,14,15,16,11,13,16,14,11,14,15,14,14,14,13,11,12,13,12,11,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 155 288 [14,12,16,13,12,12,13,17,13,15,14,15,12,12,16,13,11,14,14,13,13,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 155 312 [13,11,14,15,15,13,14,14,11,12,16,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 156) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 0 [15,11,13,13,12,11,15,15,12,15,16,14,16,12,14,13,14,13,14,15,14,13,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 24 [14,14,13,15,14,13,15,11,15,15,12,11,13,14,12,14,16,13,11,13,13,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 48 [14,12,14,16,14,14,13,13,13,14,14,13,14,16,15,14,16,15,14,13,14,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 72 [11,14,14,12,11,14,13,12,13,16,13,11,13,13,12,11,14,14,12,13,13,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 96 [15,14,15,14,14,15,14,16,13,12,14,12,12,15,14,16,14,11,15,14,12,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 139
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 156 120 [12,13,13,14,11,14,15,12,11,13,14,12,14,15,14,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 140
    · obtain rfl : y = 139 := by omega
      exact good_of_flags (r := 7) (x := 156) (y := 139) (n := 12) gsOK [⟨1351,1351,-7,-24,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 140 [13,14,14,14,15,14,13,17,14,12,13,14,14,14,11,14,14,12,11,13,12,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 187
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 156 164 [13,11,12,14,12,11,14,14,12,14,14,14,14,12,13,18,13,13,15,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · obtain rfl : y = 187 := by omega
      exact good_of_flags (r := 7) (x := 156) (y := 187) (n := 12) gsOK [⟨1351,1351,-7,24,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 188 [14,14,12,14,13,15,14,11,14,14,12,11,15,14,12,13,14,14,11,13,15,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 212 [15,12,14,15,13,16,12,12,14,12,14,15,13,16,14,14,15,14,15,13,15,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 236 [11,14,14,12,11,14,13,12,13,15,13,11,14,13,12,11,14,14,12,13,13,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 260 [13,15,15,13,15,15,14,13,14,14,14,13,14,13,13,15,14,11,14,14,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 156 284 [12,14,15,13,11,13,13,12,11,15,16,12,15,13,14,15,13,13,13,17,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 327
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 156 308 [13,13,13,13,13,12,15,14,15,15,11,16,15,12,11,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 157) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 5
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 157 0 [15,16,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h5 : y < 6
    · obtain rfl : y = 5 := by omega
      exact good_of_flags (r := 7) (x := 157) (y := 5) (n := 15) gsOK [⟨239,1235,-6,-158,1,-7,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h6 : y < 30
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 6 [14,13,13,14,11,14,13,14,11,14,13,14,14,13,13,14,13,13,13,12,14,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h30 : y < 54
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 30 [15,13,15,16,13,13,12,14,15,14,11,16,14,13,11,12,16,13,13,14,16,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 54 [15,11,13,14,14,15,14,12,14,13,15,16,12,14,14,14,12,15,15,13,15,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 78 [13,15,14,11,15,14,16,11,15,14,14,16,13,14,11,14,14,14,11,13,15,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 102 [13,14,13,13,15,12,14,14,13,12,14,13,15,14,15,14,12,14,14,15,11,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 126 [11,13,14,15,13,15,14,11,14,13,15,11,14,13,14,15,13,14,14,13,14,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 150 [14,13,12,14,14,13,15,14,13,12,12,15,16,11,15,15,12,11,13,14,15,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 174 [11,13,14,15,11,13,14,14,14,14,13,15,13,13,14,12,16,14,13,12,13,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 198 [14,13,12,14,15,14,11,15,14,13,11,13,15,14,15,14,14,11,13,14,13,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 222 [13,14,14,12,16,14,15,14,12,13,13,14,12,13,14,15,14,14,15,12,15,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 246 [14,15,14,11,13,14,15,13,15,16,11,13,14,13,11,15,15,14,14,12,14,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 294
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 270 [14,12,15,13,14,12,15,14,14,14,15,12,12,13,14,15,11,14,15,14,11,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h294 : y < 318
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 157 294 [15,13,15,11,13,15,14,11,14,14,14,14,13,13,13,13,14,13,12,14,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h318 : y < 321
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 157 318 [13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h321 : y < 322
    · obtain rfl : y = 321 := by omega
      exact good_of_flags (r := 7) (x := 157) (y := 321) (n := 15) gsOK [⟨239,1467,-6,158,1,7,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h322 : y < 327
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 157 322 [13,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 158) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 0 [13,18,15,14,14,14,14,14,11,14,14,14,11,14,15,13,12,15,17,11,12,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 24 [13,14,14,12,12,14,15,12,14,13,15,16,14,14,15,13,13,14,15,14,15,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 48 [14,11,15,14,13,11,14,14,14,12,14,14,11,12,14,14,11,15,14,14,12,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 72 [12,13,13,16,14,14,14,14,13,14,12,15,16,13,16,13,16,13,11,15,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 96 [14,14,12,14,15,11,12,13,15,11,14,15,13,12,13,13,14,12,16,15,14,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 120 [14,12,14,14,15,14,13,15,15,14,16,11,14,15,12,11,13,14,14,12,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 144 [15,13,11,15,14,13,12,12,14,14,12,14,13,15,14,13,14,15,13,13,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 168 [14,15,14,13,11,13,14,12,11,14,14,15,12,14,15,11,12,15,13,11,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 192 [12,15,14,12,15,14,15,15,14,14,15,13,13,12,13,15,13,14,13,16,15,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 216 [13,11,14,16,13,12,15,13,11,12,15,14,11,14,14,13,12,12,14,15,12,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 240 [15,14,15,16,12,13,14,14,14,13,14,15,14,14,11,15,13,12,11,13,13,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 264 [14,11,12,13,14,11,14,14,14,12,13,14,15,12,14,15,14,14,15,13,16,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 158 288 [15,14,13,15,16,14,13,11,16,14,12,11,14,14,14,12,14,14,11,12,17,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 158 312 [15,14,12,13,14,13,12,14,14,14,13,13,16,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 159) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 0 [15,14,14,15,14,14,15,12,12,17,14,12,15,15,13,15,13,11,12,14,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 24 [16,14,14,13,11,13,13,14,11,14,16,14,14,14,14,14,13,15,14,14,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 48 [12,12,14,15,12,14,14,14,17,15,11,12,13,13,11,12,13,13,14,15,13,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 72 [13,11,14,17,17,15,15,14,14,13,14,16,15,14,15,14,13,12,12,14,15,12,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 96 [14,14,15,11,12,13,13,11,12,17,14,15,16,15,11,16,14,13,11,14,14,15,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 120 [15,13,13,13,13,14,14,15,15,14,12,14,14,16,12,12,14,14,14,15,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 159
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 159 144 [11,12,15,14,15,14,13,11,13,13,14,11,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 7) (x := 159) (y := 159) (n := 14) gsOK [⟨1343,1343,-4,-4,2,0,1,0⟩,⟨1359,1343,-4,-4,0,2,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 159 160 [16,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 159) (y := 163) (n := 12) gsOK [⟨1351,1351,-4,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 159 164 [15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 7) (x := 159) (y := 167) (n := 14) gsOK [⟨1343,1359,-4,4,2,0,1,0⟩,⟨1359,1359,-4,4,0,-2,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 168 [13,16,14,12,13,13,14,12,13,14,15,14,16,11,12,13,13,11,12,15,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 192 [11,15,14,14,11,14,15,15,14,13,13,14,13,14,16,18,14,15,13,13,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 216 [12,16,16,15,13,17,11,12,14,14,11,12,15,14,13,15,12,11,16,14,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 240 [15,14,15,15,13,14,13,13,15,15,17,17,14,12,13,14,14,12,14,16,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 264 [12,13,13,11,12,16,17,14,14,13,11,15,14,12,11,14,15,14,14,14,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 159 288 [13,14,14,14,15,14,12,13,14,13,12,14,13,14,16,13,11,12,13,14,11,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 159 312 [13,15,15,11,13,18,12,11,15,14,14,15,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 160) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 0 [11,13,12,13,14,15,15,14,15,12,12,13,13,12,14,15,13,13,12,14,15,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 24 [14,16,11,14,13,13,11,12,14,13,14,13,15,11,14,12,12,11,13,12,14,17,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 48 [15,14,12,13,15,14,12,14,15,13,15,13,15,14,15,14,14,13,15,11,14,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 72 [15,14,14,14,16,13,11,13,12,15,11,13,12,13,16,13,15,16,14,12,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 96 [13,15,13,14,15,14,13,12,14,15,15,15,11,15,14,14,11,13,13,16,12,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 120 [15,12,13,11,13,12,15,13,14,14,14,12,12,14,14,14,12,15,14,14,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 144 [14,14,16,14,17,11,15,14,14,11,14,14,14,13,14,14,11,14,12,15,11,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 168 [14,13,13,14,14,12,13,13,16,12,17,14,15,14,13,13,14,14,13,13,14,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 192 [14,13,11,12,14,13,13,13,15,11,14,12,14,11,16,12,15,14,12,15,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 216 [14,15,12,15,15,15,13,12,14,14,16,13,14,15,14,11,14,14,13,11,13,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 240 [15,13,11,13,12,15,11,14,12,14,15,13,13,14,15,12,12,14,13,12,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 264 [16,14,15,14,15,14,15,14,11,14,16,14,11,14,15,13,13,17,13,11,14,12,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 160 288 [13,12,15,14,13,13,14,12,12,13,14,13,12,15,14,14,14,12,16,13,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 160 312 [14,11,14,14,12,11,15,14,15,15,13,14,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
