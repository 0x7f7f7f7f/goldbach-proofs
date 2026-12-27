import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS21 : List (Nat × Nat × Nat) := [(7,26880,190),(7,26880,191),(7,26880,192),(7,26880,193),(7,26880,194),(7,26880,195),(7,26880,196),(7,26880,197)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS21 : ∀ t ∈ rowsS21, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 190) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 2 [14,14,13,14,13,14,16,11,15,15,14,11,13,12,14,15,14,12,11,13,15,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 26 [12,15,14,14,12,16,13,15,17,15,13,15,14,16,14,12,14,13,15,14,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 50 [11,13,14,14,11,14,12,14,15,15,12,11,13,13,14,11,15,12,15,13,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 74 [13,13,13,14,14,14,13,13,13,15,16,14,14,14,12,13,14,11,14,16,13,11,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 98 [13,15,13,12,11,13,14,16,11,15,12,16,15,14,12,14,14,15,14,14,15,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 122 [13,16,14,14,13,13,16,13,14,14,11,14,16,16,11,15,12,14,13,14,12,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 146 [13,11,17,12,14,15,15,12,14,16,13,13,14,15,15,16,13,15,14,15,16,16,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 170 [13,15,14,11,15,15,13,11,17,12,13,14,14,12,11,14,14,13,11,15,12,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 194 [12,14,14,13,15,13,13,14,13,15,13,14,15,14,15,14,13,15,13,13,11,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 218 [11,15,12,15,14,13,12,11,13,15,14,11,15,12,14,15,13,12,14,14,12,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 242 [15,16,14,14,13,14,14,14,13,14,14,14,13,11,14,13,16,11,16,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 266 [11,15,15,14,11,14,12,13,14,13,12,14,14,13,13,13,16,14,13,12,14,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 190 290 [14,16,17,16,14,15,11,14,13,16,11,16,12,13,15,13,12,11,13,16,14,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 190 314 [13,15,15,12,15,14,14,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 191) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 2 [15,16,15,15,12,13,14,12,12,14,14,16,15,14,15,12,11,14,14,12,11,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 26 [13,15,14,11,12,13,14,11,15,18,14,14,12,13,14,13,14,13,14,13,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 67
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 191 50 [13,12,13,13,13,16,16,14,12,11,16,13,12,11,15,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h67 : y < 68
    · obtain rfl : y = 67 := by omega
      exact good_of_flags (r := 7) (x := 191) (y := 67) (n := 14) gsOK [⟨1351,1351,28,-96,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 68 [14,14,11,13,14,14,11,14,16,15,16,13,13,15,13,14,13,16,14,14,12,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 92 [12,15,13,15,14,15,16,12,11,14,14,12,11,14,13,14,13,16,14,11,15,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 116 [14,14,15,16,14,12,13,14,12,14,17,15,15,12,14,16,13,12,13,14,16,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 140 [12,11,13,16,12,11,13,13,13,13,15,14,11,12,14,13,11,14,15,15,13,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 164 [12,12,13,15,15,13,12,13,14,12,12,13,15,13,14,13,14,12,11,15,13,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 188 [13,14,15,14,14,11,13,15,14,11,15,15,17,14,12,14,14,12,13,15,15,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 212 [14,14,15,12,14,15,14,14,13,14,12,11,14,13,12,11,16,16,14,15,14,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 259
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 191 236 [16,14,11,14,14,15,14,14,13,15,14,14,15,16,15,14,12,14,14,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 260
    · obtain rfl : y = 259 := by omega
      exact good_of_flags (r := 7) (x := 191) (y := 259) (n := 14) gsOK [⟨1351,1351,28,96,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 260 [17,14,15,12,11,14,15,12,11,13,15,15,14,14,14,11,14,15,14,11,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 191 284 [13,13,14,13,12,13,13,17,15,12,14,13,12,12,13,15,13,13,16,14,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 325
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 191 308 [12,11,15,14,16,15,14,14,11,12,13,14,11,16,16,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 192) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 2 [13,13,15,16,16,14,12,13,13,13,12,14,13,13,14,13,13,14,14,12,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 26 [14,11,13,14,14,11,13,14,16,16,15,14,11,14,14,13,11,13,13,15,14,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 50 [12,14,14,12,15,13,15,16,14,13,13,14,12,15,15,16,14,17,11,14,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 74 [13,15,14,17,14,11,12,14,14,11,13,15,14,16,13,13,12,13,14,12,12,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 98 [14,13,14,13,12,13,12,14,15,14,15,11,13,13,13,11,12,15,15,14,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 122 [16,13,11,13,15,14,14,13,14,12,13,14,14,12,16,14,14,14,13,14,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 146 [14,15,13,14,11,13,14,14,11,13,13,15,14,15,15,11,12,15,12,11,16,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 170 [13,13,12,13,13,14,12,13,14,16,14,13,12,13,13,13,14,13,13,14,15,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 194 [13,11,13,13,13,14,15,13,11,14,15,14,11,14,14,14,15,15,12,12,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 218 [16,14,15,13,12,13,12,13,13,14,14,14,14,15,11,12,13,13,11,13,13,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 242 [13,11,13,14,12,11,14,17,14,15,14,13,12,12,13,13,12,17,14,15,15,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 266 [14,13,13,15,16,14,16,11,13,13,12,11,13,13,14,15,14,14,11,13,13,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 192 290 [15,15,15,13,13,12,13,13,14,12,14,14,14,14,13,12,13,14,14,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 192 314 [11,13,14,13,11,13,15,15,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 193) (u := 161) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h2 : y < 26
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 2 [13,12,13,13,11,13,14,13,11,13,13,14,15,13,13,15,15,14,14,13,14,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h26 : y < 50
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 26 [16,13,13,12,13,13,13,12,13,15,11,14,14,14,11,13,13,13,12,14,15,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 50 [13,11,14,16,14,14,14,13,15,14,15,14,13,13,13,17,15,14,14,13,12,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 74 [12,15,15,11,13,15,13,11,15,14,13,12,13,16,11,13,13,14,11,15,13,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 98 [14,14,14,14,12,13,15,13,14,14,14,15,14,12,13,13,13,12,15,14,11,16,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 122 [11,13,14,15,12,14,14,11,12,15,15,11,14,13,14,14,14,13,14,13,13,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 146 [13,17,14,14,13,13,12,15,13,13,12,13,15,11,16,15,13,11,13,16,15,12,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 170 [11,13,14,16,11,13,14,13,14,17,13,14,15,13,13,14,14,13,14,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 194 [16,16,12,12,14,14,11,15,14,13,11,12,15,15,12,14,15,11,13,13,13,11,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 218 [13,14,13,13,16,14,12,13,13,13,13,16,15,14,14,15,12,13,14,14,12,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 242 [13,14,15,11,14,15,14,12,15,15,11,13,14,12,11,13,14,13,15,17,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 290
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 266 [15,14,15,14,13,14,13,15,13,12,13,13,14,12,15,14,11,14,14,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h290 : y < 314
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 193 290 [12,16,14,11,13,14,13,11,13,14,15,15,13,14,13,13,13,14,16,16,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h314 : y < 325
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 193 314 [13,13,12,13,13,13,12,13,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 194) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 3 [13,11,15,14,12,11,14,14,12,14,14,14,11,13,14,14,11,12,15,16,12,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 27 [13,13,13,14,12,15,14,13,12,13,13,14,15,13,13,14,13,15,11,14,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 51 [15,14,13,15,14,11,13,14,15,11,12,15,14,14,12,15,14,13,13,13,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 75 [15,12,14,15,15,15,13,14,14,13,15,11,15,14,12,11,15,13,14,16,16,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 99 [14,16,11,12,13,15,14,12,14,14,14,15,16,15,12,12,14,14,12,15,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 123 [14,14,13,15,11,14,15,14,11,13,16,15,15,15,13,11,14,13,13,11,12,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 147 [12,13,16,14,13,14,16,12,14,14,14,12,14,15,15,15,15,15,15,15,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 171 [13,11,15,13,13,13,15,14,11,13,15,15,11,12,13,13,14,12,13,15,16,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 195 [12,14,15,14,12,16,14,14,14,14,13,15,13,16,11,14,14,12,11,15,15,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 219 [14,11,13,15,13,11,12,15,14,13,12,13,15,15,13,14,16,12,12,14,15,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 243 [13,14,13,15,15,16,13,11,16,15,13,11,14,13,14,13,14,16,11,13,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 267 [15,14,14,12,13,16,13,13,16,14,12,13,14,14,12,16,14,14,13,13,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 194 291 [11,13,14,15,11,14,14,13,14,14,14,11,12,15,15,11,12,13,14,13,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 194 315 [12,13,14,12,12,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 195) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 3 [14,14,15,13,14,13,14,14,12,13,11,13,12,14,11,14,14,14,15,12,12,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 27 [16,11,15,16,17,16,15,15,14,14,14,13,15,15,13,13,12,14,15,13,14,15,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 51 [15,12,14,11,13,12,13,11,14,14,16,13,12,13,11,14,12,14,11,14,18,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 75 [16,14,13,13,14,13,16,15,17,14,13,12,13,15,14,14,16,14,12,13,11,12,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 99 [11,13,15,14,15,12,12,11,13,12,13,11,15,14,13,14,14,13,15,12,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 123 [15,14,14,15,13,13,14,14,13,14,16,12,15,11,13,12,14,11,13,13,15,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 163
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 7 195 147 [11,14,12,13,11,14,14,14,15,14,13,13,13,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 195) (y := 163) (n := 14) gsOK [⟨1223,1351,32,0,-4,0,1,0⟩,⟨1479,1351,32,0,4,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 164 [14,14,18,14,13,14,14,16,13,14,14,12,13,11,14,12,12,11,14,16,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 188 [11,13,12,16,11,15,14,13,14,14,14,13,15,13,14,15,14,15,13,14,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 212 [14,13,14,15,12,13,11,14,12,12,11,15,13,15,14,12,12,11,12,12,13,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 236 [13,14,16,14,12,14,13,17,16,15,14,13,14,14,13,15,12,14,14,17,13,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 260 [13,12,14,11,13,15,14,14,12,13,11,13,12,14,11,16,14,15,15,13,13,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 195 284 [13,14,16,15,14,13,13,14,16,15,15,17,15,15,12,15,11,13,12,12,11,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 324
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 7 195 308 [13,12,13,11,13,12,14,11,14,14,14,14,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 196) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 3 [14,13,12,12,15,14,13,15,14,14,12,12,15,16,12,14,14,15,15,11,16,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 27 [13,14,15,13,15,14,11,12,13,13,11,16,14,16,15,13,12,14,14,13,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 51 [14,15,13,12,12,15,13,12,16,14,14,15,11,13,15,14,11,13,13,15,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 75 [14,13,16,11,13,16,14,15,15,12,15,13,13,12,14,19,15,15,14,15,12,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 99 [12,14,13,16,15,11,15,15,12,11,14,14,13,13,14,13,11,13,13,13,11,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 123 [14,14,12,14,15,13,12,14,16,14,17,14,14,12,12,15,13,12,14,15,14,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 147 [14,14,11,14,15,14,13,14,14,11,13,12,14,11,15,16,17,15,15,12,14,12,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 171 [13,14,13,14,15,13,12,13,14,14,12,15,14,15,14,11,13,15,12,11,13,14,18,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 195 [15,13,11,13,15,14,11,14,13,14,16,15,12,13,13,13,12,14,14,13,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 219 [12,16,15,12,16,15,14,13,11,15,14,12,11,16,14,15,16,20,14,11,13,13,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 243 [15,15,14,15,13,12,15,13,13,12,14,13,13,15,14,14,12,13,16,14,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 267 [15,11,13,15,12,11,13,15,14,14,14,14,11,14,13,14,11,13,15,15,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 196 291 [14,12,12,14,15,13,15,13,14,12,13,15,15,12,15,16,14,14,11,15,16,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 196 315 [14,16,14,14,15,11,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 197) (u := 160) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h3 : y < 27
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 3 [15,12,11,15,14,12,14,14,14,14,14,13,13,13,14,14,14,15,13,15,15,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h27 : y < 51
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 27 [15,14,14,15,11,14,14,12,11,15,15,12,13,16,13,11,13,16,12,11,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 51 [15,13,15,13,13,13,14,14,14,14,17,15,13,13,13,13,14,14,14,14,14,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 75 [12,11,13,13,12,13,16,13,11,13,14,12,11,17,14,12,13,13,13,16,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 99 [15,13,14,14,14,15,13,13,13,12,14,15,14,15,11,13,15,12,11,14,13,12,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 123 [13,11,13,14,12,11,14,14,12,16,13,14,15,12,13,14,13,14,13,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 147 [14,12,13,14,15,15,15,11,14,16,12,11,13,13,12,13,13,14,11,13,14,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 171 [14,12,16,15,16,14,14,12,14,14,14,14,14,14,13,13,14,14,14,12,16,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 195 [11,14,14,12,11,14,13,12,13,15,16,11,14,14,12,11,15,14,12,15,14,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 219 [13,13,14,15,13,14,14,14,15,14,15,14,13,15,13,14,14,11,13,17,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 243 [12,14,15,14,11,14,13,12,11,14,14,12,14,13,14,13,14,14,14,13,14,16,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 291
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 267 [13,14,14,14,13,13,15,14,15,14,11,14,15,12,11,15,14,12,14,16,14,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h291 : y < 315
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 197 291 [12,11,14,14,12,15,14,13,15,12,14,14,15,15,13,15,13,13,13,13,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 324
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 197 315 [14,13,14,11,13,15,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
