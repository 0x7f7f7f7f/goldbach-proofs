import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS18 : List (Nat × Nat × Nat) := [(7,26880,168),(7,26880,169),(7,26880,170),(7,26880,171),(7,26880,172),(7,26880,173),(7,26880,174)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS18 : ∀ t ∈ rowsS18, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 168) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 0 [13,14,13,14,16,14,14,13,12,14,14,14,12,13,16,14,11,15,14,12,11,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 24 [13,15,14,11,13,13,14,11,14,14,14,16,13,14,14,13,13,15,14,15,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 48 [14,12,13,13,13,12,14,14,13,11,14,14,12,11,14,13,12,13,14,14,11,12,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 72 [11,16,15,14,15,15,14,13,12,13,15,13,16,12,15,14,15,12,12,14,14,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 96 [14,15,11,13,13,12,11,16,15,12,15,14,14,11,12,15,15,11,13,15,15,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 120 [13,14,12,13,14,15,14,14,13,16,12,12,13,14,14,12,14,16,14,11,15,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 144 [13,14,12,15,14,14,11,13,14,13,11,12,16,13,15,13,15,15,13,17,13,16,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 168 [15,13,15,12,12,13,13,13,12,14,14,15,11,14,14,12,11,14,15,12,14,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 192 [14,13,14,11,12,15,14,14,13,15,14,14,12,13,14,15,14,14,15,15,14,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 216 [12,12,14,14,15,11,16,15,12,11,13,13,12,15,14,14,11,12,13,14,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 240 [16,12,15,14,15,13,12,14,14,15,16,14,16,15,12,15,15,12,12,14,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 264 [13,12,11,13,13,12,14,14,14,11,14,13,14,11,13,13,14,16,12,15,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 168 288 [14,14,13,15,14,13,13,12,13,14,13,12,13,16,13,11,15,15,12,11,14,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 168 312 [15,14,11,13,13,14,11,14,14,14,15,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 169) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 0 [13,14,15,12,14,14,14,14,15,13,12,15,14,15,12,15,13,12,15,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 24 [13,11,14,14,14,11,13,14,13,14,14,13,11,15,15,13,11,13,15,13,12,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 48 [13,14,14,12,13,15,15,12,14,13,13,15,13,14,15,12,13,15,11,13,14,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 72 [16,14,14,14,14,11,13,14,14,11,12,15,14,12,14,13,13,15,15,13,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 96 [12,13,14,14,14,15,13,15,14,13,15,11,17,14,13,11,12,13,16,14,15,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 120 [14,16,11,15,14,15,12,13,13,14,14,13,15,12,16,14,14,12,13,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 144 [14,13,14,13,11,14,14,14,11,14,13,12,13,13,14,11,13,14,15,11,15,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 168 [13,13,14,12,13,14,12,14,14,13,12,14,13,13,14,13,13,14,13,14,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 192 [15,11,15,13,14,13,13,13,11,15,14,15,11,15,14,13,12,12,15,13,15,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 216 [14,13,17,12,15,13,14,15,13,15,13,14,14,14,11,15,15,14,11,14,16,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 240 [14,11,13,15,12,11,13,14,13,12,13,14,14,13,15,13,12,15,13,14,12,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 264 [15,14,14,16,13,14,14,11,15,15,14,11,13,14,13,16,13,14,11,13,15,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 169 288 [15,16,12,13,14,14,14,14,13,12,14,14,14,12,14,13,13,13,13,13,16,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 169 312 [11,15,14,15,11,14,15,13,14,13,13,11,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 170) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 0 [13,12,13,15,11,12,15,16,11,14,17,16,15,12,13,15,14,13,14,15,16,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 24 [14,14,14,14,14,14,14,12,13,14,11,12,14,13,11,13,14,14,12,14,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 48 [14,11,14,13,14,15,13,12,14,15,14,13,15,15,13,16,14,14,12,12,13,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 72 [12,14,14,11,12,14,13,11,15,15,15,12,13,14,11,12,14,14,11,14,15,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 96 [13,17,13,13,13,15,14,16,16,13,14,13,13,13,14,13,15,12,14,14,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 120 [11,14,14,13,12,14,14,11,12,14,17,11,14,13,14,17,13,13,14,13,14,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 144 [14,15,13,14,13,13,15,13,16,13,12,14,14,11,12,15,14,11,13,15,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 168 [11,12,14,14,11,14,15,14,16,13,13,13,14,15,14,15,15,14,13,14,13,14,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 192 [14,14,14,12,17,14,11,12,14,13,11,14,14,14,12,14,16,11,12,14,14,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 216 [14,14,14,13,13,14,15,15,13,16,13,14,13,17,14,13,15,13,15,14,12,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 240 [12,13,13,11,15,15,15,12,13,14,11,12,14,14,11,15,12,13,14,12,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 264 [14,15,16,14,13,15,14,12,14,16,14,13,13,12,13,14,11,12,15,13,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 170 288 [12,14,13,11,12,14,13,11,13,14,14,14,13,13,14,14,13,13,15,15,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 170 312 [13,12,15,15,17,14,12,15,15,11,12,16,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 171) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 0 [15,15,11,14,15,12,11,14,16,17,14,14,14,11,12,15,16,11,14,15,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 24 [14,13,12,14,14,16,14,14,13,12,15,13,15,12,13,15,15,16,14,11,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 48 [14,14,14,15,16,15,11,12,15,14,11,15,14,14,14,12,13,16,14,12,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 72 [15,14,12,12,14,13,12,14,15,14,14,13,11,13,13,13,11,14,15,13,16,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 96 [13,14,15,11,14,15,14,15,12,15,16,13,12,13,14,14,15,14,13,12,13,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 120 [12,14,13,14,14,11,14,14,12,11,14,14,15,16,14,13,11,14,14,15,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 163
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 171 144 [15,12,13,14,12,12,16,14,16,13,13,13,12,13,13,16,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 171) (y := 163) (n := 17) gsOK [⟨1367,1351,8,0,2,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 164 [15,14,11,15,13,13,11,14,14,13,16,14,15,11,12,14,14,11,15,13,14,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 188 [13,14,12,14,13,15,16,14,14,12,12,14,14,12,13,14,14,14,12,11,15,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 212 [14,14,16,14,14,14,11,13,15,15,11,15,14,15,14,12,15,14,14,12,15,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 236 [15,14,12,13,13,13,12,14,14,14,16,14,11,14,13,12,11,13,15,13,15,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 260 [13,15,14,11,14,14,14,15,12,14,15,12,12,15,15,15,14,14,14,12,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 171 284 [14,15,15,16,13,11,15,14,15,11,14,13,13,15,14,13,11,13,14,15,11,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 327
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 171 308 [13,12,15,16,12,12,14,13,14,18,16,13,12,12,15,14,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 172) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 0 [14,14,14,13,12,13,13,14,15,15,13,11,13,12,15,11,13,12,14,14,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 24 [12,13,11,16,12,13,14,13,13,12,14,14,13,13,14,13,15,15,14,13,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 48 [15,14,15,15,11,13,12,15,11,14,12,14,15,14,13,11,14,12,13,11,15,12,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 72 [16,13,13,13,13,15,13,14,17,14,15,14,14,13,15,13,14,14,13,14,16,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 96 [13,11,16,12,14,14,14,15,11,13,12,13,11,14,12,15,14,13,13,13,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 120 [14,18,14,14,13,14,13,13,13,14,14,13,15,13,11,13,12,13,11,14,12,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 144 [13,11,12,12,13,11,13,12,17,13,13,16,15,12,12,14,17,14,13,23,13,13,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 168 [12,12,16,15,13,14,18,11,13,12,13,11,12,12,13,16,15,14,11,13,12,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 192 [12,14,15,13,14,14,13,13,14,13,14,14,14,17,14,13,13,13,13,14,14,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 216 [11,14,12,13,11,13,12,15,14,14,13,11,15,12,14,11,14,12,15,14,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 240 [15,14,13,14,16,13,17,13,14,15,13,14,13,13,15,17,14,11,16,12,13,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 264 [14,14,15,14,11,13,12,15,11,14,12,15,15,14,15,13,14,14,14,14,14,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 172 288 [13,13,14,14,13,12,14,13,14,14,11,15,12,13,11,13,12,14,13,14,14,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 172 312 [16,11,14,12,14,15,15,14,14,13,12,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 173) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 0 [15,14,13,13,12,14,15,14,12,14,14,14,13,15,14,12,14,14,13,12,11,13,18,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 24 [11,14,14,14,12,14,13,11,12,14,15,11,14,14,14,15,13,13,15,13,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 48 [15,12,14,13,14,14,14,13,12,15,15,13,12,11,14,15,13,11,13,13,13,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 72 [11,13,16,15,11,14,12,14,14,12,15,18,14,14,12,13,13,12,12,13,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 96 [13,12,15,14,14,12,11,15,15,14,11,14,14,14,12,14,14,11,14,15,15,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 120 [15,15,13,15,14,14,14,12,14,14,14,12,13,14,13,13,15,14,12,15,14,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 144 [15,15,13,11,13,14,13,14,15,15,11,13,14,14,11,15,14,15,15,15,15,16,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 168 [12,13,14,13,12,15,15,14,13,14,13,12,13,16,15,12,11,14,14,16,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 192 [14,14,14,11,14,14,14,11,14,14,14,15,13,16,15,15,13,12,15,16,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 216 [12,13,13,13,12,14,15,16,12,11,14,14,15,11,14,14,14,14,14,13,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 240 [11,13,14,17,16,12,14,14,12,13,12,15,15,14,12,15,14,13,14,14,14,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 264 [14,12,11,14,15,15,11,13,13,13,14,14,13,11,15,14,14,11,13,14,15,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 173 288 [14,14,13,12,15,13,12,12,14,14,12,14,13,13,12,13,17,13,12,11,13,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 173 312 [14,15,14,14,13,13,11,13,15,14,11,13,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 174) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 0 [17,14,13,11,16,14,12,13,13,14,12,13,14,15,15,15,13,14,14,14,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 24 [14,15,15,14,14,11,17,13,13,11,14,14,12,13,14,13,11,13,15,14,11,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 48 [14,14,13,12,14,14,13,15,14,14,17,14,13,14,15,15,14,15,15,13,13,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 72 [15,13,11,15,14,12,13,15,14,11,13,15,14,11,14,14,12,13,13,14,12,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 96 [16,12,13,14,14,13,13,16,16,14,14,14,13,13,13,11,14,18,14,11,17,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 120 [16,13,11,15,16,15,11,14,15,12,16,14,14,12,15,13,13,14,14,14,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 144 [15,14,12,14,15,14,14,16,11,13,15,14,11,15,15,12,13,15,12,11,12,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 168 [15,15,12,14,15,13,12,15,13,14,15,13,12,14,15,12,13,14,14,14,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 192 [16,11,14,13,15,11,16,14,12,15,15,16,11,13,15,15,11,14,17,12,13,17,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 216 [13,14,14,14,14,14,15,15,13,13,14,14,13,12,15,14,12,14,11,13,13,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 240 [13,12,13,15,14,11,13,15,13,11,14,15,12,13,15,13,12,13,13,13,15,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 264 [15,13,13,13,17,13,14,16,14,13,14,11,14,13,14,11,13,15,12,13,15,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 174 288 [14,14,11,14,14,12,13,14,17,12,13,13,15,16,13,14,14,13,14,13,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 174 312 [15,15,14,13,11,14,13,14,11,13,15,12,14,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
