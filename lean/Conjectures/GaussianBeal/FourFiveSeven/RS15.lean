import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS15 : List (Nat × Nat × Nat) := [(7,26880,147),(7,26880,148),(7,26880,149),(7,26880,150),(7,26880,151),(7,26880,152),(7,26880,153)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS15 : ∀ t ∈ rowsS15, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 147) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 0 [15,14,11,12,13,13,11,12,15,15,15,14,13,14,13,13,14,15,14,13,15,17,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 24 [12,14,14,13,13,14,15,15,11,12,15,17,11,12,18,15,14,14,14,11,12,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 48 [12,15,13,14,14,13,14,14,12,15,15,16,13,14,13,16,14,12,13,15,13,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 72 [14,11,12,15,14,11,12,13,14,15,13,18,11,12,16,15,11,12,15,15,14,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 96 [13,12,16,14,14,16,15,14,15,13,13,14,14,13,12,14,14,15,11,12,13,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 120 [14,13,15,13,16,11,12,13,14,11,12,15,14,14,15,13,13,13,13,13,14,15,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 144 [15,15,13,12,13,14,12,14,15,14,17,11,12,14,14,11,12,13,13,15,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 168 [14,14,11,12,17,14,15,13,12,13,13,12,14,16,16,15,14,15,13,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 192 [15,14,14,15,11,12,14,14,11,12,15,14,16,14,13,11,12,13,14,11,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 216 [12,14,13,13,13,13,15,13,15,15,14,14,15,12,14,14,13,12,14,15,15,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 240 [15,11,12,17,14,16,14,14,11,12,13,16,11,12,14,15,14,15,13,16,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 264 [14,14,13,15,16,15,12,14,14,14,13,13,14,15,11,12,14,14,11,12,14,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 147 288 [17,11,12,18,16,11,12,15,15,14,14,14,14,13,12,13,13,17,16,14,14,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 147 312 [13,13,13,13,16,15,15,11,12,14,14,11,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 148) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 0 [11,12,14,13,11,13,14,13,14,14,15,11,13,14,13,11,13,18,15,14,14,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 24 [12,13,15,14,12,15,15,14,15,13,13,12,13,14,14,12,14,11,15,14,12,11,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 48 [13,15,14,13,11,17,15,13,11,13,17,15,14,14,14,14,13,12,14,14,14,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 72 [13,12,14,13,12,12,14,14,12,14,11,14,14,12,11,15,13,14,14,15,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 96 [15,11,13,15,13,13,13,13,22,14,12,13,15,14,12,14,15,13,12,15,13,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 120 [13,12,14,11,13,15,12,11,14,14,14,15,15,14,11,13,16,13,11,13,16,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 144 [15,15,14,12,13,14,12,12,13,15,17,14,13,13,12,14,14,14,12,15,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 168 [11,13,13,13,17,15,14,11,12,14,14,11,14,15,15,12,14,16,15,13,12,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 192 [12,14,15,16,13,14,13,12,12,15,13,12,14,11,13,13,12,11,14,15,12,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 216 [11,13,15,14,11,13,21,14,14,14,13,16,13,12,16,13,12,12,14,15,14,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 240 [12,12,14,13,12,13,11,13,14,12,11,14,13,12,14,14,16,11,13,13,13,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 264 [13,14,13,16,17,14,12,13,15,17,12,14,14,15,13,16,15,12,12,14,16,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 148 288 [14,13,13,11,13,13,15,13,15,15,11,13,16,13,11,13,15,14,13,13,16,17,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 148 312 [14,14,13,12,15,13,14,13,14,14,12,13,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 149) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 0 [13,14,14,14,13,14,13,13,17,11,13,14,14,11,16,12,14,13,14,12,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 24 [11,14,12,13,14,13,12,14,14,13,15,13,15,14,13,14,17,14,15,14,13,13,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 48 [14,16,11,13,14,13,11,13,12,16,14,13,12,11,14,14,13,11,15,12,13,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 72 [16,13,12,15,16,14,15,16,13,15,13,16,14,13,14,14,13,15,13,11,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 96 [15,12,15,14,13,12,11,13,14,14,11,15,12,14,14,13,12,15,14,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 120 [14,13,13,13,14,15,15,15,14,16,15,14,11,14,13,13,11,16,12,14,14,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 144 [13,16,14,11,13,12,12,14,14,12,15,14,14,14,19,13,14,14,16,13,15,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 168 [19,13,14,13,16,11,13,14,12,11,14,12,14,15,13,12,11,13,13,14,11,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 192 [14,14,12,13,15,15,13,15,16,16,14,13,14,13,13,13,13,13,14,14,13,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 216 [14,14,11,15,12,14,13,13,12,11,13,14,15,11,16,12,14,14,13,12,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 240 [14,14,14,15,14,15,13,15,15,14,15,15,12,13,15,11,12,14,13,11,16,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 264 [14,12,11,13,13,15,11,13,12,13,14,14,12,15,14,13,17,13,13,13,16,13,18,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 149 288 [14,14,15,13,15,13,13,13,11,13,14,14,11,13,12,13,14,14,12,11,13,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 149 312 [15,12,14,14,14,12,17,13,13,13,14,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 150) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 0 [14,13,13,13,15,15,12,15,14,12,12,13,14,14,15,14,14,12,11,13,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 24 [14,14,15,13,14,11,13,18,15,11,14,16,15,14,12,13,14,12,16,15,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 48 [13,14,12,12,16,15,15,15,13,15,12,11,13,15,12,11,14,15,14,13,15,16,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 72 [14,15,11,13,15,13,13,13,12,14,14,12,14,15,14,16,12,15,16,13,12,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 96 [14,14,13,12,11,13,13,12,11,15,15,16,14,15,13,11,12,15,14,11,15,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 120 [12,12,14,13,13,15,14,14,13,12,13,13,14,12,15,13,12,14,14,14,12,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 154
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 7 150 144 [12,11,15,15,14,13,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 155
    · obtain rfl : y = 154 := by omega
      exact good_of_flags (r := 7) (x := 150) (y := 154) (n := 14) gsOK [⟨1358,1327,1,-2,11,-2,1,-7⟩] (by decide +kernel) (by decide +kernel)
    by_cases h155 : y < 172
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 150 155 [13,11,14,15,13,15,12,14,17,13,12,15,14,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 173
    · obtain rfl : y = 172 := by omega
      exact good_of_flags (r := 7) (x := 150) (y := 172) (n := 14) gsOK [⟨1358,1375,1,2,11,2,1,7⟩] (by decide +kernel) (by decide +kernel)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 173 [12,12,15,14,14,14,16,16,12,11,15,14,12,11,14,14,13,12,14,16,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 197 [11,14,14,13,15,14,14,14,12,12,15,14,15,16,12,13,16,12,12,13,16,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 221 [15,12,11,14,13,12,11,13,14,14,13,14,14,11,14,15,16,11,15,14,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 245 [14,12,13,14,13,15,14,12,16,13,13,12,15,15,13,14,16,14,12,11,15,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 293
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 269 [15,14,15,16,15,15,11,12,13,14,11,14,16,15,15,15,12,14,14,12,14,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h293 : y < 317
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 150 293 [12,15,17,14,12,13,14,16,14,13,14,12,11,13,14,12,11,14,13,15,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h317 : y < 327
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 7 150 317 [12,13,15,11,15,16,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 151) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 0 [14,11,14,14,15,14,12,13,12,12,18,12,12,15,14,15,14,13,13,14,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 24 [14,18,13,11,14,17,13,11,14,15,15,13,15,13,11,13,14,12,11,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 48 [15,12,12,13,13,12,14,13,15,14,15,13,14,13,12,14,13,14,14,14,11,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 72 [11,14,15,15,13,16,14,11,13,14,13,11,14,14,15,13,13,13,12,17,13,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 96 [14,14,13,13,13,15,14,13,13,15,14,15,15,11,14,13,14,11,14,13,14,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 120 [11,14,14,13,11,15,13,13,14,13,14,12,13,14,14,12,15,14,14,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 144 [12,13,14,15,14,15,11,13,14,15,11,14,13,15,14,15,13,11,13,14,14,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 168 [13,15,14,14,12,15,13,14,12,15,14,15,14,14,12,13,14,13,13,14,14,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 192 [13,14,13,11,13,13,13,14,14,16,11,13,13,14,11,14,14,15,14,13,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 216 [14,12,15,15,13,15,13,13,13,15,13,14,14,14,13,16,11,14,13,18,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 240 [16,14,13,11,13,14,13,11,13,15,13,16,16,13,12,12,13,13,12,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 264 [12,13,13,13,15,14,15,13,14,11,13,13,12,11,15,14,13,14,14,14,11,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 151 288 [11,14,16,14,16,15,14,12,13,18,14,12,13,17,14,14,13,14,14,14,13,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 151 312 [14,15,11,12,17,12,11,13,12,14,15,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 152) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 0 [13,14,13,12,15,13,11,13,14,13,11,15,13,14,14,15,14,15,14,13,13,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 24 [15,14,15,16,14,12,13,13,13,12,14,13,11,13,14,13,11,14,15,13,12,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 48 [13,15,13,11,13,13,15,15,14,14,15,13,13,14,13,15,16,14,16,13,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 72 [13,13,12,14,14,11,15,13,13,11,13,13,14,12,15,13,11,13,14,14,11,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 96 [14,14,13,14,14,12,13,13,14,14,12,15,14,13,13,12,13,13,13,12,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 120 [14,14,11,12,15,13,12,15,15,11,14,13,13,11,12,13,13,16,13,14,14,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 144 [14,15,13,15,14,13,13,14,12,14,14,15,12,13,14,11,16,15,13,11,13,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 168 [13,14,11,15,13,13,11,13,13,13,14,16,14,16,13,15,16,14,14,13,14,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 192 [12,12,14,14,14,12,16,15,11,13,16,12,11,13,14,14,12,14,13,11,13,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 216 [13,14,13,16,12,13,14,13,13,12,14,14,14,14,14,16,13,14,12,14,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 240 [15,11,14,14,14,11,14,14,16,12,14,13,11,14,13,14,11,14,13,14,15,14,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 264 [14,13,13,13,15,13,14,15,15,13,14,12,13,15,14,12,14,14,11,14,15,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 152 288 [14,13,12,13,14,11,14,13,14,11,13,15,15,14,15,14,15,13,13,13,14,16,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 152 312 [13,13,14,16,12,14,14,14,12,14,15,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 153) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 0 [14,15,14,17,11,15,14,13,11,14,13,14,15,15,14,11,13,15,14,11,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 24 [12,14,13,15,14,16,14,12,14,14,14,12,14,14,16,14,13,14,15,14,13,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 48 [12,11,14,14,13,14,13,14,11,14,14,14,11,12,15,14,14,12,13,14,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 72 [12,13,14,16,12,16,13,15,15,14,14,15,14,14,11,14,14,13,11,14,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 96 [14,11,15,15,16,11,12,18,16,13,12,13,13,15,14,14,14,12,14,13,16,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 120 [15,14,12,15,14,16,13,11,16,13,16,11,14,15,13,12,15,15,11,15,15,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 144 [13,14,15,12,14,14,16,13,14,15,12,15,14,14,12,13,14,14,16,13,15,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 168 [11,14,14,15,11,15,14,13,15,14,13,11,15,14,14,11,12,14,15,15,12,16,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 192 [14,16,14,12,15,14,15,12,13,15,14,15,12,14,15,13,13,11,15,14,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 216 [14,15,14,14,11,13,15,17,11,12,15,15,15,12,13,14,14,13,13,14,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 240 [12,13,14,15,14,13,15,16,13,15,11,15,14,13,11,14,13,14,14,14,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 264 [15,11,12,14,13,13,12,13,14,13,14,13,13,12,12,14,13,12,14,14,16,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 153 288 [15,13,14,11,14,14,13,11,14,15,14,16,14,14,11,13,14,14,11,12,13,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 153 312 [13,15,15,13,14,14,12,13,14,15,12,17,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
