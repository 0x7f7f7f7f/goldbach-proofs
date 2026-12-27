import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS24 : List (Nat × Nat × Nat) := [(7,26880,214),(7,26880,215),(7,26880,216),(7,26880,217),(7,26880,218),(7,26880,219),(7,26880,220),(7,26880,221)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS24 : ∀ t ∈ rowsS24, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 214) (u := 155) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h8 : y < 32
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 8 [12,14,16,13,14,14,15,12,13,14,14,12,11,14,13,13,11,13,14,13,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 32 [13,14,14,11,13,17,14,14,12,14,14,13,13,12,15,15,13,12,13,15,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 56 [12,14,14,16,12,11,15,14,13,11,14,14,15,13,15,14,11,13,17,16,11,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 80 [14,13,13,14,13,12,12,16,15,13,12,14,13,14,16,14,13,12,14,15,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 104 [14,13,11,14,15,13,14,15,14,11,15,15,14,11,13,15,14,14,14,14,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 128 [14,14,13,12,13,14,14,13,13,14,12,13,13,16,12,11,13,15,14,11,12,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 152 [13,15,11,14,15,15,11,14,13,13,15,13,16,14,13,14,12,15,15,13,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 176 [13,14,12,12,13,15,14,12,11,15,14,13,11,13,13,14,13,14,13,11,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 200 [14,13,14,14,13,13,14,15,13,12,13,15,15,12,14,16,13,14,15,13,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 224 [12,11,14,15,13,11,13,13,15,13,13,13,11,13,15,15,11,12,14,14,14,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 272
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 248 [13,13,12,15,17,13,12,14,15,13,16,14,14,12,14,14,15,12,11,15,13,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 296
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 214 272 [14,13,13,16,13,11,13,15,15,11,13,14,14,14,12,14,13,17,14,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h296 : y < 319
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 214 296 [13,14,13,14,14,13,12,13,14,14,12,11,14,14,13,11,15,14,13,14,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 215) (u := 155) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h8 : y < 32
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 8 [15,13,12,14,14,15,15,14,14,14,15,13,13,13,14,14,16,14,14,13,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 32 [15,11,15,14,12,13,15,12,11,13,19,14,11,15,14,12,13,14,16,12,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 56 [14,15,14,13,15,13,13,14,13,14,14,14,14,13,11,13,13,12,11,14,15,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 80 [14,11,12,14,13,11,13,14,12,12,14,14,12,15,12,14,14,13,13,14,15,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 104 [15,14,14,15,14,12,14,11,16,14,14,11,14,14,12,14,15,13,11,13,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 128 [14,12,13,13,13,12,15,13,14,17,14,13,15,14,13,14,15,17,14,16,15,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 152 [11,14,13,12,11,13,14,12,13,14,13,11,13,14,14,11,14,13,12,12,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 176 [14,14,15,15,14,17,15,13,14,14,15,14,14,17,13,13,16,11,14,13,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 200 [12,14,14,14,11,13,16,13,11,14,13,12,13,13,15,12,14,12,14,15,13,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 224 [12,12,16,14,13,14,14,14,12,15,11,13,13,12,11,13,14,12,13,14,12,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 272
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 248 [13,11,15,14,12,12,14,13,12,13,14,13,14,13,13,14,13,13,15,13,14,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 296
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 215 272 [13,14,14,11,16,13,13,11,14,15,12,13,19,13,11,12,15,14,11,14,15,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h296 : y < 319
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 215 296 [14,12,13,14,13,14,15,14,14,14,13,14,15,14,14,14,15,15,13,13,11,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 216) (u := 155) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h8 : y < 32
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 8 [11,14,13,13,11,14,15,14,15,15,13,15,15,14,12,14,17,15,14,12,13,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 56
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 32 [14,15,15,14,18,15,11,12,14,12,11,14,14,13,15,13,16,11,12,15,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 56 [14,14,13,14,14,12,12,14,14,14,16,14,12,14,13,12,12,14,13,14,15,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 80 [15,14,13,11,14,14,16,14,12,14,11,13,15,13,11,14,14,16,15,13,13,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h104 : y < 128
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 104 [16,14,14,14,14,12,13,13,13,12,15,14,14,15,14,16,11,14,15,13,11,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 128 [14,15,13,11,12,14,14,11,15,15,15,13,13,12,14,13,13,14,14,14,14,15,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 152 [14,13,12,14,13,14,14,15,13,11,13,17,14,11,13,15,13,13,14,13,11,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 200
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 176 [11,15,14,14,14,13,13,14,14,12,13,14,15,15,16,12,14,13,12,12,13,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 200 [14,15,11,13,15,13,11,15,14,16,14,13,16,11,13,14,14,11,14,14,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h224 : y < 248
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 224 [12,12,14,14,15,15,14,14,12,14,16,13,12,14,12,14,15,14,13,11,14,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 272
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 248 [15,15,16,14,13,14,11,12,13,14,11,14,15,14,14,14,12,12,14,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 296
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 216 272 [14,12,13,15,12,12,15,13,15,14,14,14,11,12,14,12,11,15,17,14,15,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h296 : y < 319
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 216 296 [12,13,14,11,13,16,18,14,12,13,15,15,13,15,15,14,15,13,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 217) (u := 154) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h9 : y < 33
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 9 [13,11,15,17,13,17,15,15,11,12,14,15,11,12,15,15,14,12,14,13,12,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 33 [12,13,16,14,14,13,13,16,13,12,14,15,14,15,11,13,14,15,11,14,14,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 57 [15,11,12,14,15,11,12,14,16,15,17,13,14,12,14,13,14,12,18,14,18,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 81 [15,13,12,14,13,15,15,11,13,13,14,11,15,15,13,13,14,15,11,12,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 105 [14,14,14,14,13,13,12,16,14,13,12,17,16,15,16,12,12,16,14,12,16,16,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 129 [11,13,16,14,11,14,14,12,13,15,13,11,12,13,15,11,12,14,13,14,14,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 153 [13,15,14,12,13,15,16,14,14,13,15,14,14,14,15,15,14,11,13,15,13,11,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 177 [13,14,14,14,11,12,15,14,11,12,14,15,14,12,14,14,12,13,15,14,12,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 201 [15,12,13,15,12,12,15,15,15,17,11,14,14,15,11,14,14,14,13,14,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 225 [14,11,12,16,14,14,14,15,15,12,13,14,14,12,15,15,14,13,12,13,16,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 249 [17,14,17,11,13,13,13,11,14,13,17,15,15,13,11,12,15,14,11,12,15,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 297
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 217 273 [14,14,12,16,14,14,12,16,14,15,14,12,13,15,14,14,13,14,15,13,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h297 : y < 318
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 217 297 [11,14,14,12,14,16,16,11,12,16,14,11,12,16,15,18,14,17,16,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 218) (u := 154) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h9 : y < 33
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 9 [12,14,14,14,12,14,11,13,15,13,11,12,14,15,13,12,16,11,13,14,13,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 33 [13,13,15,15,14,15,13,15,16,14,14,15,12,14,13,15,13,12,13,14,14,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 57 [14,14,13,11,12,13,14,15,12,12,11,14,16,13,11,14,15,13,15,13,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 81 [13,15,15,14,14,14,16,14,14,15,12,14,18,13,12,13,11,15,13,13,11,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 105 [13,12,13,11,13,14,13,11,15,14,14,16,14,14,14,14,14,15,13,15,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 129 [13,15,15,12,14,16,15,12,13,11,13,14,13,11,12,13,14,14,12,13,11,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 153 [11,13,14,15,14,15,13,14,15,14,15,13,15,13,14,16,14,15,14,13,12,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 177 [12,14,11,14,14,14,11,12,13,13,14,12,14,11,15,15,13,11,15,16,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 201 [13,15,13,15,14,13,13,13,13,15,14,14,15,12,13,14,14,12,14,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 225 [12,14,14,16,12,14,11,14,17,13,11,16,14,13,15,14,13,13,15,15,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 249 [14,13,15,14,16,14,12,14,15,13,12,12,11,15,13,13,11,12,13,13,14,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 297
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 218 273 [13,14,13,11,13,15,14,13,12,16,14,13,15,16,14,15,14,15,16,14,14,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h297 : y < 318
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 218 297 [14,13,13,12,15,11,13,15,13,11,12,14,15,13,12,14,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 219) (u := 154) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h9 : y < 33
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 9 [14,14,12,14,15,13,12,14,15,14,13,16,13,14,15,11,14,14,14,11,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h33 : y < 57
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 33 [15,14,11,13,15,14,11,14,12,14,14,13,12,15,13,14,13,14,14,12,14,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 57 [14,14,14,15,14,13,14,13,11,14,14,14,11,14,14,14,13,13,15,11,15,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 81 [14,12,16,14,13,12,15,14,14,15,15,16,12,13,14,15,12,13,17,14,14,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 105 [13,11,17,14,12,11,15,15,15,12,14,14,11,12,14,15,11,14,12,14,17,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 129 [12,13,14,14,14,12,14,15,14,12,13,15,16,15,13,15,17,12,11,14,15,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 153 [15,14,13,13,13,11,14,15,14,11,14,12,13,15,13,12,13,14,14,13,15,14,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 177 [15,13,12,12,17,15,13,15,15,15,14,11,14,15,13,11,14,14,13,13,12,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 225
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 201 [17,14,11,14,12,15,13,12,12,13,13,12,15,16,15,12,12,13,17,12,14,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h225 : y < 249
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 225 [14,13,17,13,11,16,13,13,11,15,15,15,13,14,15,11,14,14,15,11,14,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h249 : y < 273
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 249 [15,12,15,13,14,14,13,14,12,13,14,13,12,14,14,14,13,16,14,14,14,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 297
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 219 273 [14,11,14,13,14,13,14,15,11,14,14,14,11,14,12,13,15,14,12,14,16,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h297 : y < 318
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 219 297 [14,12,13,14,13,12,15,14,14,15,14,13,15,13,11,14,15,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 220) (u := 153) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h10 : y < 34
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 10 [15,13,13,14,13,13,13,14,16,14,15,17,12,12,13,13,14,13,13,14,14,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 34 [13,13,12,11,14,14,13,14,15,12,11,13,13,12,11,15,15,16,14,14,15,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 58 [14,15,15,16,15,14,13,12,13,14,12,15,17,15,15,12,11,14,15,12,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 82 [14,13,12,11,15,16,12,11,14,16,15,15,13,13,13,14,15,14,15,14,14,14,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 106 [13,14,14,13,15,14,18,13,12,11,13,14,12,11,13,13,13,15,15,12,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 130 [11,16,15,14,14,13,14,13,13,13,17,16,15,14,15,16,13,12,14,17,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 154 [15,12,11,15,14,12,11,13,14,14,14,13,12,11,13,16,12,11,15,14,14,14,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 178 [14,12,13,15,16,14,15,15,17,13,13,14,13,14,13,13,15,15,12,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 202 [15,15,13,13,14,12,11,13,13,12,11,14,17,14,16,14,14,13,13,12,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 226 [15,14,15,13,14,13,14,15,15,15,14,12,11,15,15,12,11,14,14,14,14,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 250 [15,14,12,11,15,16,17,15,12,13,14,12,13,14,15,15,15,15,13,12,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 298
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 220 274 [14,15,16,15,12,11,13,13,12,11,15,14,13,14,14,12,11,14,13,12,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h298 : y < 317
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 220 298 [14,14,13,13,13,12,12,18,16,13,15,14,14,14,13,13,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 221) (u := 153) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h10 : y < 34
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 10 [16,14,11,14,13,13,11,14,13,15,17,15,13,12,14,13,15,12,13,15,13,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h34 : y < 58
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 34 [12,12,15,15,12,15,15,15,11,13,15,14,11,13,12,15,14,13,14,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h58 : y < 82
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 58 [14,14,14,14,13,13,12,12,14,13,12,16,14,14,15,15,14,12,14,16,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 82 [15,11,12,14,14,11,14,14,14,14,14,14,11,13,13,15,11,15,15,14,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 106 [15,14,12,12,14,15,13,13,14,14,12,13,14,13,12,14,14,14,11,13,16,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 130 [14,15,15,14,15,11,13,13,13,11,13,13,16,14,13,13,12,13,13,13,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 154 [14,13,13,12,13,14,13,12,14,16,14,11,13,13,13,11,14,13,14,15,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 178 [13,14,11,14,14,13,15,13,13,12,13,13,13,12,15,14,15,15,14,14,12,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 202 [12,13,14,14,11,14,14,13,11,13,13,13,14,15,14,11,12,13,16,11,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 250
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 226 [15,16,12,15,13,14,12,14,13,14,13,14,13,12,14,14,12,12,15,14,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h250 : y < 274
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 250 [13,11,14,15,16,13,14,15,11,14,13,12,11,14,13,13,14,14,14,12,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h274 : y < 298
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 221 274 [14,14,13,15,12,13,12,13,15,14,12,16,16,15,11,16,16,12,11,15,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h298 : y < 317
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 221 298 [14,11,16,14,13,11,14,15,17,15,14,14,12,13,13,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
