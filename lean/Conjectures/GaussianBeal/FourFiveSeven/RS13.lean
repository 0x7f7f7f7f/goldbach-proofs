import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS13 : List (Nat × Nat × Nat) := [(7,26880,132),(7,26880,133),(7,26880,134),(7,26880,135),(7,26880,136),(7,26880,137),(7,26880,138),(7,26880,139)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS13 : ∀ t ∈ rowsS13, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 132) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 3 [14,12,15,14,13,12,15,14,16,12,15,14,12,13,17,14,12,11,15,14,15,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 27 [14,14,14,13,11,13,15,15,11,14,14,14,17,12,16,16,13,13,12,14,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 51 [15,14,13,15,13,12,14,15,15,12,11,15,14,13,11,14,14,13,15,14,15,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 75 [14,11,15,17,15,14,12,14,14,13,13,12,14,15,13,12,13,14,13,13,14,14,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 99 [16,14,12,11,14,14,13,11,14,14,18,13,13,14,11,13,14,17,11,14,15,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 123 [15,14,14,13,12,15,16,12,12,14,16,13,13,14,12,12,13,13,16,12,11,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 147 [11,16,16,15,13,14,12,11,13,14,14,11,16,14,13,13,13,14,14,13,15,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 171 [13,12,12,14,13,15,15,15,12,13,15,15,12,11,15,14,13,11,12,14,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 195 [11,12,15,15,11,14,13,14,15,13,14,17,15,14,12,18,13,13,12,14,14,13,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 219 [13,12,14,14,14,12,11,14,15,15,11,14,14,14,13,13,13,11,14,15,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 243 [14,14,12,14,15,17,15,12,14,16,13,12,15,13,15,14,14,14,12,14,14,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 267 [15,15,13,11,13,16,13,13,16,14,11,13,15,14,11,14,14,16,15,12,18,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 132 291 [12,15,15,14,12,13,13,13,14,14,16,12,16,14,15,12,11,14,17,14,11,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 132 315 [15,14,15,11,13,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 133) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 2 [15,11,14,14,12,14,14,13,12,15,13,13,14,15,14,15,14,14,13,15,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 26 [14,13,13,11,14,13,13,11,14,15,12,15,14,13,11,13,15,14,11,16,15,12,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 50 [14,12,14,14,14,15,13,13,14,13,14,12,13,15,13,13,16,14,13,14,11,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 74 [11,15,14,12,14,14,13,11,12,13,16,11,14,15,12,14,14,13,12,14,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 98 [16,16,14,13,14,15,15,14,14,15,15,13,14,11,13,13,14,11,14,15,12,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 122 [11,13,13,14,11,14,14,12,15,13,14,12,14,13,13,15,15,15,15,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 146 [13,13,15,14,13,14,11,14,13,13,11,15,13,12,13,14,13,11,13,14,14,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 170 [12,13,13,13,12,14,14,13,15,14,14,13,14,13,13,14,16,16,15,16,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 194 [13,13,15,11,14,14,12,14,14,13,11,12,14,13,11,15,14,12,13,14,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 218 [15,15,14,13,15,15,13,13,14,16,15,13,16,13,15,13,11,13,14,13,11,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 242 [15,14,12,11,13,14,14,11,14,16,12,14,15,14,12,14,13,14,15,13,14,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 266 [13,14,14,13,13,15,14,14,14,11,14,15,12,11,15,15,12,14,15,13,11,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 133 290 [11,16,13,12,13,13,13,12,14,13,14,15,13,14,14,15,14,13,13,15,14,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 133 314 [13,16,11,13,13,13,11,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 134) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 2 [14,14,13,14,15,13,11,13,14,13,11,15,14,14,13,12,13,14,13,12,13,14,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 26 [15,12,13,13,13,12,15,13,14,15,15,14,11,13,14,14,11,14,15,14,15,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 50 [12,13,15,11,14,13,15,13,14,14,15,14,14,14,14,13,15,13,12,13,14,12,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 74 [13,14,14,14,13,11,13,15,13,11,14,14,14,15,12,14,11,13,13,15,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 98 [15,13,14,14,14,15,13,15,15,14,14,12,14,13,13,12,17,13,14,15,13,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 122 [15,13,11,14,14,14,13,15,13,11,12,17,13,11,14,14,17,14,13,13,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 146 [14,14,14,15,12,12,14,12,12,12,13,15,14,13,13,11,13,14,13,11,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 170 [14,12,11,12,14,12,11,15,13,13,13,13,14,14,13,13,13,14,18,13,14,12,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 194 [12,12,14,15,13,14,14,14,11,14,15,12,11,13,14,15,14,14,17,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 218 [13,13,15,15,14,15,14,13,14,14,15,14,14,13,12,15,14,13,12,14,12,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 242 [13,11,14,15,14,11,14,14,13,14,14,12,11,12,13,14,11,13,15,14,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 266 [15,13,14,14,15,14,14,12,15,13,12,12,14,13,15,14,15,14,11,13,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 134 290 [15,15,14,14,15,11,13,13,13,11,15,14,17,14,13,12,14,14,14,12,14,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 134 314 [12,14,13,13,12,13,15,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 135) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 2 [13,14,15,18,11,14,14,13,11,16,13,13,13,14,13,11,12,14,13,11,12,16,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 26 [13,16,13,12,12,13,15,12,15,14,14,14,13,14,14,12,12,15,15,14,14,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 50 [14,11,13,15,14,13,14,13,11,12,14,14,11,12,14,15,13,15,15,14,12,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 74 [12,14,17,15,14,15,13,14,14,12,13,14,15,13,11,16,15,12,11,15,14,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 98 [17,11,12,15,14,11,12,16,15,13,13,14,14,12,12,14,13,12,13,14,13,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 122 [14,14,12,13,14,14,14,11,14,13,13,11,13,14,13,14,15,14,11,12,15,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 146 [14,16,14,13,14,14,12,12,15,15,12,15,15,15,13,12,14,14,14,12,14,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 170 [11,15,15,12,11,13,14,13,13,15,14,11,12,14,15,11,12,13,15,14,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 194 [13,13,14,12,13,14,13,14,12,14,14,12,12,14,14,14,13,11,14,14,12,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 218 [14,14,16,15,11,12,14,16,11,12,17,15,15,14,13,15,12,12,16,15,12,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 242 [13,12,13,14,13,16,14,15,17,14,11,14,14,12,11,14,16,16,14,15,13,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 266 [14,11,12,14,14,14,13,15,14,12,13,13,15,12,13,13,16,15,12,12,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 135 290 [14,14,15,11,15,13,12,11,14,15,14,15,13,15,11,12,13,13,11,12,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 135 314 [14,15,12,13,14,14,12,17,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 136) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 2 [13,14,13,16,13,14,14,12,13,17,16,12,13,11,13,14,13,11,12,13,13,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 26 [11,13,14,13,11,14,14,15,14,13,14,14,14,14,14,14,15,13,15,13,16,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 50 [12,14,16,13,12,16,11,12,13,13,11,12,15,15,14,12,13,11,14,13,13,11,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 74 [13,15,14,15,14,15,13,13,14,13,14,14,14,14,13,14,15,12,12,13,14,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 98 [13,14,12,11,12,13,14,14,12,13,11,13,15,13,11,14,17,15,12,17,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 122 [15,15,13,14,18,14,14,13,14,16,12,14,15,14,12,14,11,13,13,13,11,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 163
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 136 146 [13,12,14,11,13,14,12,11,14,13,13,15,13,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 136) (y := 163) (n := 13) gsOK [⟨1432,1351,-27,0,-3,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 164 [15,14,13,13,13,15,14,13,13,12,12,14,13,12,14,11,14,14,12,11,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 188 [12,13,11,13,15,13,11,15,13,14,13,14,17,14,14,15,15,13,14,14,15,17,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 212 [18,14,12,14,15,13,12,14,11,14,13,13,11,12,12,14,13,12,14,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 236 [15,13,14,14,13,14,14,14,14,13,13,15,13,16,13,15,14,14,15,12,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 260 [14,11,13,15,16,11,12,14,13,12,12,15,11,13,15,13,11,14,14,13,15,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 136 284 [15,13,13,13,14,13,14,14,14,15,13,13,12,14,14,14,12,14,11,14,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 325
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 136 308 [13,13,13,12,14,11,15,17,13,11,13,13,13,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 137) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 2 [14,13,12,16,12,13,14,14,14,12,14,15,16,12,14,16,14,13,14,14,14,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 26 [13,14,11,15,14,15,13,13,14,11,13,15,14,11,15,12,15,14,15,12,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 50 [15,14,12,13,15,14,12,13,15,14,15,13,14,16,13,11,14,14,14,11,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 74 [15,16,11,13,15,13,11,14,12,14,15,12,12,14,15,14,14,14,14,12,15,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 98 [14,14,16,13,13,14,15,12,11,14,15,15,11,15,14,13,14,13,13,11,14,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 122 [14,12,13,15,14,12,13,15,14,14,13,16,12,15,14,14,12,14,13,15,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 146 [13,11,16,15,14,11,14,15,16,13,13,14,11,13,14,16,11,15,12,15,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 170 [14,14,15,15,13,12,14,15,15,12,13,16,14,14,14,16,13,13,11,13,14,15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 194 [14,13,13,15,14,11,13,15,14,11,14,12,13,14,13,12,13,13,14,14,13,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 218 [15,14,12,12,15,13,14,13,15,14,14,11,12,14,16,11,14,14,13,14,15,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 242 [15,14,11,14,12,14,15,14,12,15,15,14,13,14,15,12,13,14,13,12,14,16,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 266 [15,14,15,14,11,13,15,14,11,14,15,13,13,13,15,11,15,13,15,11,15,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 137 290 [13,12,14,14,14,15,14,15,12,14,14,14,12,15,14,13,13,14,14,15,14,11,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 137 314 [14,11,14,14,14,13,12,16,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 138) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 1 [14,12,11,14,13,12,11,14,16,13,13,14,15,14,13,13,15,14,15,14,16,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 25 [13,13,15,14,14,15,15,12,11,13,15,12,11,14,14,15,14,14,12,11,15,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 49 [14,16,13,14,13,14,12,12,15,13,14,16,16,14,15,13,13,13,14,12,16,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 73 [12,11,13,14,12,11,13,14,15,13,16,12,11,13,14,12,11,14,14,15,16,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 97 [14,13,15,14,13,15,14,16,13,13,14,14,15,13,14,15,13,12,11,16,15,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 121 [13,13,14,15,12,11,14,16,12,11,14,14,14,14,13,13,13,14,13,14,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 145 [17,13,14,13,14,14,14,15,14,14,12,11,15,13,12,11,13,15,15,16,13,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 169 [15,12,11,14,14,15,13,13,14,13,13,13,17,15,14,14,14,13,13,13,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 193 [14,14,14,12,11,15,14,12,11,15,13,13,14,14,12,11,15,15,12,11,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 217 [15,13,14,14,14,15,14,16,14,14,16,13,13,14,14,14,15,15,13,14,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 241 [12,11,15,14,15,14,14,12,11,13,14,12,11,15,15,14,15,12,14,13,14,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 265 [15,15,14,14,15,12,12,13,14,14,13,16,14,12,11,13,15,12,11,14,14,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 138 289 [12,11,15,14,12,11,15,15,13,14,15,13,14,14,13,14,15,14,15,14,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 138 313 [15,14,14,14,15,14,12,11,13,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 139) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 1 [11,14,15,13,11,12,17,14,14,17,14,11,13,13,13,11,16,14,14,17,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 25 [13,15,12,16,15,14,15,15,13,12,15,14,12,12,14,15,15,11,12,16,15,11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 49 [14,14,13,14,11,14,14,15,11,13,14,13,14,16,13,12,14,14,13,12,16,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 73 [15,12,12,14,14,13,12,15,16,15,11,13,14,13,11,14,13,15,14,16,15,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 97 [13,11,16,15,13,14,13,17,12,14,14,13,12,15,15,14,14,14,15,12,13,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 121 [14,14,14,11,13,14,14,11,13,13,14,14,13,15,11,13,13,14,11,16,13,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 145 [13,12,12,13,13,12,13,14,13,13,14,13,12,16,15,15,12,17,15,17,11,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 169 [11,14,14,14,13,13,14,11,14,13,12,11,14,13,15,14,14,15,12,13,14,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 193 [13,13,14,14,13,12,13,13,13,12,14,14,14,11,13,15,13,11,15,14,14,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 217 [11,14,13,13,11,17,13,14,14,16,16,12,13,13,15,12,15,15,14,15,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 241 [14,13,12,15,15,16,11,13,13,13,11,12,15,14,14,15,15,11,14,13,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 265 [14,14,14,14,12,15,13,13,12,14,13,14,14,12,12,12,15,15,12,12,15,16,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 139 289 [12,14,15,11,13,15,16,14,16,15,11,15,13,13,11,13,16,18,14,13,15,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 139 313 [14,12,14,17,13,14,17,12,12,14,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
