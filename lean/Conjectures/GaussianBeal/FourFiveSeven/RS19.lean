import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS19 : List (Nat × Nat × Nat) := [(7,26880,175),(7,26880,176),(7,26880,177),(7,26880,178),(7,26880,179),(7,26880,180),(7,26880,181)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS19 : ∀ t ∈ rowsS19, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 175) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 0 [14,11,13,14,16,13,13,14,11,14,13,14,11,14,15,15,15,13,13,15,15,17,16,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 24 [13,16,14,12,14,14,12,12,13,15,14,14,14,14,11,12,14,13,11,14,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 48 [14,11,12,13,13,11,14,15,14,14,13,13,14,13,14,13,15,14,13,13,12,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 72 [12,14,13,14,13,14,13,11,15,14,14,11,14,14,14,14,14,13,11,12,15,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 96 [13,14,15,13,12,13,14,13,13,15,14,14,14,12,13,13,14,12,16,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 120 [11,13,15,13,11,13,14,16,15,14,14,11,13,13,12,11,15,14,18,15,15,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 144 [13,14,14,15,14,15,12,13,13,15,12,13,15,16,14,14,14,11,14,16,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 168 [14,15,15,14,11,15,13,14,11,15,14,16,13,14,14,14,13,14,15,16,17,14,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 192 [12,14,14,12,13,13,15,15,14,14,11,14,15,13,11,13,14,13,14,13,15,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 216 [14,11,14,13,13,16,14,14,13,13,12,14,15,14,14,14,12,13,15,12,12,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 240 [13,14,14,11,14,14,15,11,14,13,14,13,14,14,11,15,15,13,11,14,14,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 264 [13,14,14,13,14,13,13,15,13,12,13,13,12,12,14,13,15,14,16,13,11,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 175 288 [11,13,14,14,13,16,14,11,12,13,13,11,14,15,14,15,15,17,16,15,13,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 175 312 [16,14,12,14,14,14,12,14,13,13,15,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 176) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 0 [14,12,15,13,14,15,11,14,13,13,11,14,15,13,14,16,16,11,12,13,13,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 24 [13,14,12,14,13,12,12,13,14,12,14,19,15,14,14,15,13,14,14,13,15,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 48 [14,14,12,11,16,13,13,14,14,15,11,12,14,13,11,12,14,14,16,13,16,15,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 72 [13,14,12,13,14,13,14,14,14,14,14,13,14,15,15,14,11,15,15,15,11,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 96 [15,14,14,11,12,14,15,11,12,14,14,14,13,14,14,12,13,14,15,12,13,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 120 [13,13,15,12,12,13,14,14,15,11,15,13,14,11,14,14,12,15,14,15,11,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 144 [11,12,14,14,14,13,14,14,12,12,13,15,12,14,15,14,15,12,14,19,14,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 168 [15,14,11,15,13,12,11,13,14,13,14,13,14,11,12,14,13,11,12,15,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 192 [13,12,13,14,16,12,15,14,14,14,12,12,15,13,13,14,15,14,14,11,15,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 216 [14,14,13,14,14,13,11,12,15,14,11,12,14,14,15,14,15,14,12,15,15,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 240 [16,15,13,13,14,14,13,13,14,14,14,14,11,13,14,12,11,15,15,13,15,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 264 [12,14,13,11,12,15,14,14,14,14,15,12,12,14,14,12,15,16,16,14,13,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 176 288 [13,14,15,20,14,11,13,14,12,11,14,14,12,13,14,14,11,12,14,13,11,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 176 312 [14,14,15,13,12,13,14,14,12,15,14,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 177) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 0 [14,13,14,18,14,15,13,13,14,12,14,14,13,12,13,11,15,14,16,11,12,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 24 [12,14,11,14,15,12,11,14,17,13,13,15,14,15,14,13,14,14,13,13,15,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 48 [13,14,12,12,14,14,12,14,11,14,15,12,11,12,13,15,13,12,14,11,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 72 [14,15,14,14,12,14,14,14,20,14,15,14,13,13,14,13,15,14,15,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 96 [14,11,14,15,13,11,12,13,14,14,12,16,11,13,14,12,11,14,15,13,14,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 120 [14,14,14,13,15,14,16,14,14,15,12,14,12,14,16,13,12,14,11,14,16,12,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 144 [14,14,15,12,15,11,13,14,13,11,14,13,13,14,13,14,14,14,15,14,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 168 [14,13,14,14,13,12,13,13,13,12,15,11,15,14,13,11,12,12,15,13,12,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 192 [15,13,11,14,12,15,13,13,15,14,15,14,14,13,14,15,15,13,14,14,16,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 216 [14,13,12,15,11,14,14,14,11,12,14,15,13,12,14,11,13,14,13,11,15,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 240 [14,14,14,13,15,13,19,13,13,14,12,14,13,16,14,12,13,14,13,12,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 264 [13,11,12,12,16,14,12,13,11,13,14,12,11,13,13,12,13,12,16,14,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 177 288 [14,15,14,15,14,13,17,14,12,12,15,13,12,14,11,15,14,13,11,12,15,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 177 312 [14,11,13,13,13,11,14,14,13,15,13,17,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 178) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 0 [12,15,18,12,12,13,13,15,15,14,14,12,15,14,13,12,14,15,14,13,14,15,14,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 24 [11,12,14,12,11,15,13,16,14,13,14,11,14,15,13,11,18,12,13,15,16,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 48 [13,14,14,14,12,13,15,13,12,13,13,14,14,12,13,15,14,11,14,13,13,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 72 [15,15,16,14,11,12,15,13,11,16,12,14,15,12,12,17,13,13,13,14,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 96 [15,12,13,13,13,13,15,15,15,14,11,12,14,13,11,13,16,14,13,16,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 120 [13,11,16,12,14,14,13,12,14,13,12,13,14,15,12,13,14,15,12,14,15,14,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 144 [14,13,13,11,13,14,15,11,15,14,13,12,17,14,11,14,14,13,11,15,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 168 [12,14,18,12,14,14,16,12,15,13,14,12,14,14,13,15,15,14,16,14,11,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 192 [11,16,14,14,12,13,14,11,13,14,14,11,15,12,14,13,13,12,14,15,13,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 216 [12,14,13,12,12,14,15,15,15,14,14,14,13,11,15,14,14,11,14,14,14,13,14,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 240 [11,12,16,14,11,15,12,14,15,12,12,14,15,15,15,14,16,12,14,14,13,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 264 [13,12,14,13,14,13,11,13,15,14,11,13,14,13,13,14,14,11,15,15,13,11,17,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 178 288 [13,15,13,12,14,14,13,15,14,15,12,12,14,12,12,17,14,15,14,13,14,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 178 312 [13,14,15,11,14,14,15,15,14,14,11,12,17,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 179) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 0 [15,14,12,11,17,15,12,11,15,14,16,13,13,14,14,14,13,14,15,15,14,16,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 24 [12,13,13,13,16,14,14,15,12,11,13,14,12,11,13,13,15,13,13,12,11,16,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 48 [11,14,17,16,14,13,15,14,13,14,14,14,14,14,14,14,12,13,16,14,13,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 72 [14,12,11,14,12,12,11,14,14,13,15,15,12,11,14,15,12,11,15,14,13,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 96 [13,14,15,14,14,15,15,15,14,13,13,13,13,13,18,14,14,15,12,11,14,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 120 [15,15,15,16,14,12,11,14,14,12,11,15,18,14,14,13,14,14,12,14,15,17,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 163
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 179 144 [15,14,12,12,14,14,12,14,14,17,15,12,11,14,14,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 179) (y := 163) (n := 14) gsOK [⟨1351,1351,16,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 164 [13,13,12,11,14,14,12,11,16,17,14,13,12,13,13,12,12,14,16,15,14,18,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 188 [12,14,13,14,13,14,17,15,12,11,13,13,12,11,14,15,16,15,15,12,11,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 212 [11,15,14,13,17,14,13,14,14,13,13,16,15,15,14,13,15,13,14,14,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 236 [15,12,11,16,13,12,11,15,15,14,14,14,12,11,12,13,12,11,14,14,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 260 [15,13,12,14,14,14,13,14,14,13,13,13,15,14,14,15,18,14,12,11,14,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 179 284 [14,14,15,14,13,12,11,14,13,12,11,15,14,14,15,13,14,14,12,14,16,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 327
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 179 308 [15,13,13,13,13,14,13,13,15,13,15,12,11,15,17,12,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 180) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 0 [14,11,14,15,15,11,12,13,13,14,17,16,11,13,14,12,11,14,13,15,13,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 24 [16,13,13,12,13,15,15,14,15,13,12,14,14,12,12,15,14,14,11,15,15,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 48 [13,14,14,15,13,11,13,14,13,11,13,14,14,13,16,14,12,13,14,13,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 72 [13,13,13,12,14,16,12,12,14,16,15,11,13,14,14,11,13,14,14,14,13,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 96 [14,13,11,16,14,16,14,14,13,12,15,13,12,12,14,14,13,13,15,12,12,13,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 120 [12,17,15,14,11,14,15,13,11,13,15,15,15,15,15,11,14,13,12,11,13,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 144 [15,15,12,17,17,14,12,16,15,13,13,14,12,12,15,14,14,12,14,16,14,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 168 [16,11,12,13,14,13,15,15,11,13,18,17,11,15,15,15,14,15,13,12,12,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 192 [15,16,16,15,16,13,12,13,16,13,12,14,16,17,11,13,17,13,11,12,16,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 216 [14,11,12,13,15,11,14,13,14,15,13,15,12,13,13,13,12,14,14,14,14,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 240 [14,13,14,12,15,16,14,11,12,15,14,11,13,14,14,14,14,14,11,13,13,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 264 [15,14,14,14,14,12,13,13,14,12,14,15,14,14,14,13,12,15,15,15,12,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 180 288 [11,12,13,14,11,13,16,14,16,15,13,11,13,13,15,11,13,15,13,15,14,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 180 312 [14,14,12,15,17,13,14,14,12,12,15,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 181) (u := 162) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h1 : y < 25
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 1 [12,14,14,16,13,13,14,14,14,11,14,15,15,11,14,13,16,12,14,13,11,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h25 : y < 49
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 25 [11,13,15,15,12,14,15,13,14,13,15,14,13,13,16,14,14,15,13,13,14,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 49 [15,13,11,14,14,13,11,13,14,12,12,13,14,11,13,15,15,11,14,15,15,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 73 [14,14,12,14,14,14,12,14,14,15,13,14,19,13,13,14,14,13,14,11,13,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 97 [15,13,13,12,13,15,11,13,13,13,11,13,16,13,12,13,14,13,15,12,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 121 [15,14,14,13,14,15,14,12,13,15,15,13,11,15,15,15,11,14,14,16,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 145 [13,14,14,11,13,14,14,12,14,14,13,14,13,14,15,14,13,13,15,13,13,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 169 [13,14,14,14,13,11,13,14,14,11,14,14,13,12,14,13,11,15,13,14,11,16,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 193 [12,14,15,16,13,12,14,16,14,14,14,14,16,14,13,14,13,12,15,14,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 241
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 217 [15,13,11,13,14,14,12,15,14,11,13,14,15,11,13,15,14,12,13,14,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 265
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 241 [19,14,13,15,13,14,12,14,13,14,12,13,14,14,16,11,15,15,13,11,16,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h265 : y < 289
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 265 [14,13,11,12,14,14,11,13,14,13,12,14,16,15,16,15,14,14,13,15,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h289 : y < 313
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 181 289 [14,14,15,13,14,13,16,14,11,15,16,14,11,13,15,14,12,13,13,11,15,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 326
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 181 313 [15,15,14,12,14,14,13,14,13,15,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
