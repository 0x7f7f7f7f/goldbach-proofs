import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS10 : List (Nat × Nat × Nat) := [(7,26880,108),(7,26880,109),(7,26880,110),(7,26880,111),(7,26880,112),(7,26880,113),(7,26880,114),(7,26880,115)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS10 : ∀ t ∈ rowsS10, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 108) (u := 154) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h9 : y < 33
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 9 [11,14,15,13,11,17,12,12,14,13,12,11,14,14,14,11,14,12,13,14,15,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 33 [15,14,14,15,14,14,13,14,15,14,14,15,14,14,14,14,16,11,14,13,13,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 57 [16,14,12,12,11,13,14,13,11,15,12,15,16,13,12,18,13,13,16,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 81 [14,15,13,14,15,17,16,12,16,13,11,12,13,12,11,15,12,14,15,15,12,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 105 [13,11,13,12,14,13,13,12,14,13,13,15,14,16,14,13,14,14,13,15,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 129 [13,14,14,11,14,14,14,11,12,12,16,13,17,12,11,14,15,13,11,14,12,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 153 [12,15,16,14,15,13,13,15,14,13,15,13,14,15,13,13,15,13,15,15,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 177 [11,14,12,14,15,14,12,11,17,14,15,11,12,12,13,14,13,12,14,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 201 [14,16,14,14,13,13,14,15,13,16,14,13,13,11,14,13,14,11,13,12,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 225 [11,15,16,14,11,15,12,12,14,12,12,14,15,12,15,17,16,14,14,15,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 249 [14,13,15,14,13,17,11,13,15,15,11,15,12,13,14,13,12,11,12,14,15,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 297
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 108 273 [14,14,13,12,16,14,13,13,14,16,14,13,16,14,14,14,13,16,14,14,15,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h297 : y < 318
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 108 297 [15,14,13,11,13,12,14,13,14,12,11,13,13,12,11,18,12,13,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 109) (u := 154) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h9 : y < 33
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 9 [12,12,13,13,17,15,14,15,12,11,14,17,12,11,14,13,13,14,12,14,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 33 [11,14,15,15,13,13,13,13,15,14,14,15,14,14,12,13,13,13,12,14,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 57 [13,12,11,15,13,12,11,14,14,14,13,14,13,11,12,17,15,11,16,15,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 81 [15,13,13,17,16,14,14,12,14,13,12,12,14,13,14,13,14,13,12,11,16,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 105 [14,14,14,13,13,17,11,12,16,16,11,13,13,14,14,14,13,13,13,13,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 129 [12,14,14,12,12,14,14,13,15,16,13,12,11,14,13,12,11,13,13,14,14,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 153 [14,14,14,11,14,14,17,14,12,15,14,15,12,14,18,14,13,12,14,14,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 177 [13,14,14,14,12,11,14,13,12,11,14,15,15,14,13,13,11,12,14,13,11,16,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 201 [14,13,13,14,14,13,14,14,14,14,12,15,15,12,12,17,14,14,13,14,14,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 225 [15,12,11,13,14,13,14,14,13,11,12,14,13,11,14,13,15,17,13,13,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 249 [15,15,15,12,15,17,12,12,14,13,13,13,14,13,12,11,14,15,12,11,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 297
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 109 273 [13,14,11,14,14,14,11,14,14,15,13,14,15,13,13,14,13,15,15,14,12,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h297 : y < 318
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 109 297 [12,14,12,13,13,14,14,12,11,18,13,12,11,15,13,16,18,13,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 110) (u := 155) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h8 : y < 32
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 8 [12,12,13,13,12,14,15,14,14,13,13,16,13,14,13,15,14,14,15,11,13,12,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 32 [16,14,15,14,15,16,11,12,16,13,11,13,14,14,15,13,13,12,13,14,16,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 56 [14,15,16,13,14,13,15,13,13,13,15,15,11,13,14,15,11,14,17,13,14,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 80 [14,14,13,11,14,16,17,14,14,13,12,13,14,14,12,15,15,16,15,13,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 104 [14,17,14,13,15,11,13,16,12,11,14,13,16,14,13,14,11,15,14,15,11,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 128 [13,13,13,12,14,13,14,12,16,16,16,15,14,12,14,13,12,15,14,16,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 152 [13,13,11,13,14,14,14,14,14,11,13,16,13,11,14,14,14,13,13,13,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 176 [12,14,14,15,14,15,12,14,13,12,14,16,15,15,16,11,13,13,13,11,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 200 [15,14,11,15,13,15,11,13,14,14,15,13,13,12,12,15,13,12,16,14,14,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 224 [13,13,15,13,16,15,15,15,11,13,13,13,11,13,14,14,18,15,13,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 272
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 248 [14,14,13,13,17,14,12,15,13,14,12,15,15,14,13,14,15,14,13,14,15,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 296
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 110 272 [15,11,15,13,13,11,13,14,15,14,14,14,11,14,15,12,11,15,15,14,16,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h296 : y < 319
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 110 296 [12,12,13,12,15,14,14,15,14,13,14,15,14,14,14,13,15,14,11,13,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 111) (u := 155) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h8 : y < 32
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 8 [14,13,11,13,14,13,14,13,15,14,12,15,13,13,14,13,16,14,13,13,14,12,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 32 [14,12,15,16,11,14,14,14,11,14,15,14,12,14,15,11,13,14,14,11,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 56 [13,15,14,14,14,16,12,14,14,15,14,14,14,15,12,15,14,15,12,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 80 [13,11,13,15,14,12,14,14,11,15,14,13,11,14,14,14,14,14,14,14,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 116
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 7 111 104 [15,16,14,15,13,15,13,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 117
    · obtain rfl : y = 116 := by omega
      exact good_of_flags (r := 7) (x := 111) (y := 116) (n := 14) gsOK [⟨1591,1190,-52,-47,-1,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 117 [14,11,13,15,16,11,12,14,13,12,16,14,11,16,14,13,11,14,13,15,14,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 141 [15,13,13,15,14,13,14,14,15,13,13,12,15,13,14,12,13,14,11,14,16,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 165 [15,13,12,14,14,11,14,14,15,11,14,14,15,14,14,13,14,16,13,13,15,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 210
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 111 189 [13,15,13,14,12,14,14,15,12,14,15,11,13,14,12,11,15,16,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h210 : y < 211
    · obtain rfl : y = 210 := by omega
      exact good_of_flags (r := 7) (x := 111) (y := 210) (n := 14) gsOK [⟨1591,1512,-52,47,-1,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 211 [11,14,14,14,11,14,15,13,15,14,15,16,14,13,13,14,13,13,14,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 259
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 235 [14,13,16,12,14,13,11,14,16,13,11,13,13,14,12,14,14,11,15,14,15,11,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h259 : y < 283
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 259 [14,14,15,14,14,12,15,13,14,14,16,14,13,14,13,13,12,13,13,13,12,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h283 : y < 307
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 111 283 [14,15,14,11,13,14,13,12,15,15,11,14,12,16,11,13,14,14,14,15,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h307 : y < 319
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 7 111 307 [16,12,14,15,14,14,14,14,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 112) (u := 155) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h8 : y < 32
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 8 [11,15,14,13,14,14,14,11,13,14,14,11,12,14,16,13,12,14,14,13,14,18,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 32 [13,14,13,12,13,14,15,14,12,13,14,14,13,11,13,14,14,11,15,13,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 56 [11,16,16,14,11,12,14,13,16,12,14,13,13,14,14,13,12,15,14,15,12,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 80 [13,12,13,13,15,13,11,13,14,14,11,14,13,12,14,15,14,11,13,18,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 104 [14,14,12,14,14,14,14,16,14,12,13,14,15,12,13,15,16,14,14,14,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 128 [14,15,13,11,14,14,13,13,14,13,11,14,14,15,11,12,14,17,14,12,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 152 [15,15,12,13,14,14,12,14,14,15,15,19,15,15,14,13,11,13,14,14,11,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 176 [13,15,13,11,14,18,14,11,12,15,14,13,12,14,13,13,14,14,13,12,13,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 200 [13,14,14,13,13,14,15,15,14,11,16,14,14,11,14,15,14,14,14,13,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 224 [11,12,15,17,13,12,13,15,14,12,14,14,12,14,13,13,12,13,16,14,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 272
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 248 [13,14,11,15,14,16,11,14,14,14,14,13,14,11,15,13,14,11,12,13,15,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 296
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 112 272 [14,15,13,13,15,12,13,13,14,12,14,13,14,13,12,14,16,14,13,11,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h296 : y < 319
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 112 296 [13,17,13,14,14,14,11,13,15,14,11,12,14,14,14,12,14,14,13,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 113) (u := 156) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h7 : y < 31
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 7 [14,13,15,16,12,14,11,14,12,13,11,13,16,15,14,12,12,11,12,12,13,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 31 [13,14,12,13,14,16,13,14,16,15,14,16,15,13,12,15,13,15,13,14,18,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 55 [12,12,12,11,13,16,14,13,12,15,11,13,12,14,11,14,14,13,16,13,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 79 [13,13,14,14,15,12,12,15,13,17,14,15,15,15,12,14,11,13,12,13,11,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 103 [13,12,13,11,14,12,15,11,14,13,14,15,18,15,12,13,14,14,16,14,15,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 127 [17,13,14,17,13,15,14,12,14,11,14,12,14,11,13,14,15,15,12,15,11,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 151 [11,14,13,14,15,14,12,13,14,12,15,14,19,14,15,12,13,14,12,14,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 175 [12,14,11,13,12,15,11,15,16,14,13,12,13,11,14,12,14,11,14,15,13,17,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 199 [17,14,13,14,16,14,15,13,13,13,12,16,17,15,14,13,14,12,15,11,13,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 223 [14,14,14,13,12,14,11,13,12,14,11,15,15,15,13,17,13,16,12,12,16,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 247 [14,13,13,13,12,13,15,14,14,14,12,13,11,13,12,15,11,14,13,15,13,12,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 271 [12,12,14,11,17,13,13,15,14,16,12,13,16,15,13,16,15,14,13,15,13,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 319
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 113 295 [14,15,14,12,13,11,12,12,12,11,13,16,15,14,12,14,11,13,12,13,11,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h319 : y < 320
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 113 319 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 114) (u := 156) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h7 : y < 31
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 7 [14,15,15,14,13,14,12,12,14,13,12,13,15,14,15,11,14,13,12,11,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 31 [15,14,11,12,13,15,11,16,15,15,16,15,12,15,14,13,12,17,15,13,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 55 [13,14,16,12,15,17,14,14,11,15,13,12,11,17,15,14,15,14,14,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 79 [14,14,14,15,13,12,16,13,12,12,16,15,15,16,16,13,12,14,13,12,12,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 103 [15,11,13,14,13,11,16,13,15,13,13,14,11,13,15,13,11,14,14,15,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 127 [13,13,12,15,14,14,14,14,13,12,12,14,14,12,15,14,15,16,11,15,17,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 151 [15,17,16,17,14,11,12,13,14,11,13,15,14,16,13,12,14,13,12,12,14,17,15,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 175 [15,14,12,12,17,15,12,15,15,14,16,11,13,14,12,11,14,14,13,14,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 199 [14,14,11,12,14,16,14,13,12,14,16,14,12,14,14,14,15,14,15,12,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 223 [16,16,15,14,11,12,14,13,11,14,15,15,15,16,15,11,12,14,15,11,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 247 [14,12,14,14,14,12,13,14,15,14,15,17,12,12,14,15,12,14,14,17,16,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 271 [14,11,13,15,16,14,15,17,11,14,13,15,11,16,15,15,16,15,12,15,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 319
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 114 295 [15,13,16,14,14,12,12,14,13,12,15,13,15,14,11,13,14,12,11,14,13,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h319 : y < 320
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 114 319 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 115) (u := 156) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h7 : y < 31
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 7 [14,12,15,14,13,14,14,14,13,16,15,14,14,15,13,15,14,14,12,12,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h31 : y < 55
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 31 [11,14,13,12,11,14,14,12,14,15,15,11,12,15,12,11,14,13,12,15,16,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 55 [13,15,14,13,14,16,14,13,13,13,14,13,12,13,15,14,14,11,14,15,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 79 [12,14,13,14,11,12,13,12,11,14,14,12,13,14,14,16,14,14,13,13,14,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 103 [15,13,14,14,14,13,15,14,15,16,11,15,15,12,11,15,13,12,16,14,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 127 [12,11,14,15,12,16,14,14,14,12,12,14,13,14,13,14,14,13,13,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 151 [15,14,15,11,15,14,12,11,14,13,12,13,14,13,11,13,13,12,11,14,16,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 175 [15,14,13,13,13,13,14,13,14,14,13,13,13,14,12,12,13,13,14,15,11,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 199 [11,14,13,12,14,14,16,11,14,16,12,11,16,15,12,15,15,14,15,13,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 223 [15,16,14,14,13,14,13,13,14,15,14,13,13,11,14,13,12,11,14,12,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 247 [11,13,13,12,11,16,13,12,14,14,16,14,12,13,14,14,13,14,13,15,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 295
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 271 [14,13,15,14,15,15,11,14,14,12,11,16,12,12,15,16,14,11,14,13,12,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h295 : y < 319
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 115 295 [12,14,14,13,15,12,12,14,14,15,14,15,14,13,15,15,14,13,13,14,14,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h319 : y < 320
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 115 319 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
