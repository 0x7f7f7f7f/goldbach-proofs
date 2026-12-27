import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS2 : List (Nat × Nat × Nat) := [(7,26880,35),(7,26880,36),(7,26880,37),(7,26880,38),(7,26880,39),(7,26880,40),(7,26880,41),(7,26880,42),(7,26880,43),(7,26880,44),(7,26880,45)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS2 : ∀ t ∈ rowsS2, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 35) (u := 102) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h61 : y < 85
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 61 [12,14,14,11,14,14,14,12,12,17,13,12,14,14,16,13,13,16,14,13,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 85 [14,15,17,14,14,11,15,14,13,11,16,14,14,12,16,14,11,12,16,15,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 109 [12,13,14,13,12,16,15,14,15,13,16,13,14,13,14,15,15,13,13,15,13,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 133 [13,17,11,14,14,15,12,14,13,11,12,15,14,11,13,15,14,12,13,15,13,12,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 157 [14,15,14,16,16,12,15,12,15,15,13,15,14,17,14,11,13,15,14,11,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 181 [13,15,11,12,13,14,11,16,14,14,12,18,14,13,12,15,14,16,14,14,15,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 205 [13,14,15,13,15,14,15,15,11,14,14,14,11,14,15,13,12,15,15,11,12,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 253
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 35 229 [14,14,15,12,14,14,15,12,13,14,18,16,13,13,13,14,13,13,14,15,14,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h253 : y < 266
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 35 253 [13,11,13,17,12,11,14,14,14,12,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 36) (u := 103) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h60 : y < 84
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 60 [13,14,11,12,14,13,15,14,14,11,12,13,13,11,14,15,14,14,13,14,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h84 : y < 108
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 84 [14,16,14,15,15,12,13,14,13,12,13,14,15,18,13,11,12,14,13,11,12,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h108 : y < 132
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 108 [14,15,11,14,14,12,11,15,15,17,14,13,14,14,12,13,14,13,14,14,15,15,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 132 [13,14,12,14,14,14,13,14,11,12,14,14,11,12,15,14,13,14,12,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 180
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 156 [13,15,13,14,15,14,14,13,14,13,15,14,14,15,14,12,13,13,13,12,12,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h180 : y < 204
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 180 [16,11,12,13,13,11,12,14,14,13,14,13,11,13,13,12,11,15,15,13,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 228
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 204 [12,14,13,13,14,17,16,15,12,12,13,13,12,16,14,14,13,16,11,12,14,13,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 36 228 [14,17,15,14,14,11,14,13,14,11,15,15,13,15,14,14,14,14,14,14,13,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 267
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 36 252 [14,12,14,13,12,12,13,14,16,14,13,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 37) (u := 104) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h59 : y < 83
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 59 [13,13,13,13,14,15,14,15,11,14,15,13,11,16,14,13,12,17,13,11,13,12,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 83 [13,12,15,15,15,13,15,13,12,12,14,16,12,13,14,13,13,13,15,14,14,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 107 [14,11,14,14,12,11,15,14,14,13,13,13,11,14,12,13,11,13,12,15,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 131 [13,12,14,16,14,12,15,15,15,14,14,15,14,14,13,13,13,15,11,18,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 155 [14,13,15,13,15,11,14,12,17,11,13,12,15,14,15,14,13,14,12,13,14,17,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 179 [14,13,14,13,13,15,14,13,15,15,15,11,13,15,13,11,13,14,14,15,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 203 [12,13,11,14,12,13,14,13,14,14,15,12,12,14,14,12,13,15,13,13,13,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 251
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 37 227 [13,14,14,14,11,15,14,12,11,13,16,13,15,15,15,11,14,12,12,11,14,12,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h251 : y < 268
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 37 251 [12,13,14,15,12,14,15,13,12,15,14,16,13,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 38) (u := 106) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h57 : y < 81
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 57 [15,14,12,17,15,15,13,16,14,15,15,13,14,13,12,15,14,14,12,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 105
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 81 [13,12,14,16,13,12,11,12,15,15,11,14,16,15,13,14,16,15,14,15,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 105 [14,14,13,14,12,13,13,12,14,15,15,12,11,14,14,14,11,14,12,12,15,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 129 [19,14,13,11,15,14,13,12,14,13,14,14,13,14,14,14,14,14,14,13,14,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 163
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 7 38 153 [12,14,14,13,12,11,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 38) (y := 163) (n := 12) gsOK [⟨726,1351,-125,0,5,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 164 [12,13,14,14,12,11,13,14,13,11,15,15,13,14,13,13,13,13,14,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 188 [14,13,12,14,14,16,12,14,14,20,12,11,14,15,12,11,13,12,14,13,14,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 212 [16,13,11,14,14,12,13,14,14,14,14,14,14,14,15,13,16,15,13,13,16,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 38 236 [16,16,12,12,11,14,15,14,11,13,12,13,15,14,12,11,14,14,15,11,14,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 270
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 7 38 260 [15,13,15,13,16,15,18,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 39) (u := 107) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h56 : y < 80
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 39 56 [13,14,14,11,16,16,12,14,13,13,12,14,16,13,14,14,13,12,13,17,13,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 95
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 39 80 [14,15,15,14,15,11,13,16,15,11,14,16,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 96
    · obtain rfl : y = 95 := by omega
      exact good_of_flags (r := 7) (x := 39) (y := 95) (n := 14) gsOK [⟨767,63,-124,-68,8,6,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 39 96 [11,13,13,13,11,14,14,12,14,13,12,12,13,14,13,13,14,14,12,13,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 39 120 [13,13,14,13,15,13,11,12,13,14,11,15,13,13,15,14,14,11,13,13,14,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 39 144 [12,15,13,13,12,14,14,14,15,16,14,12,14,14,12,12,14,15,13,21,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 39 168 [12,13,13,11,13,15,16,14,13,13,11,13,13,16,11,14,16,12,13,13,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 39 192 [15,14,14,15,12,13,14,12,12,14,15,14,14,14,13,14,11,13,14,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 231
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 39 216 [14,13,13,11,12,14,13,11,14,13,12,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 232
    · obtain rfl : y = 231 := by omega
      exact good_of_flags (r := 7) (x := 39) (y := 231) (n := 14) gsOK [⟨767,2639,-124,68,8,-6,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 39 232 [14,14,14,15,14,12,15,15,13,12,16,14,16,15,13,15,14,11,14,17,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 271
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 39 256 [14,13,15,13,11,13,14,14,11,15,15,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 40) (u := 108) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h55 : y < 79
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 55 [15,12,11,14,14,14,13,14,13,11,13,15,14,11,13,16,14,17,13,15,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h79 : y < 103
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 79 [15,15,14,15,16,13,13,15,14,14,12,14,15,15,13,11,12,15,13,11,15,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h103 : y < 127
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 103 [14,13,11,12,14,14,11,14,15,16,14,12,15,14,14,13,14,14,14,14,14,15,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h127 : y < 151
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 127 [13,14,14,14,14,13,15,14,11,13,15,12,11,13,14,15,16,14,15,11,12,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 151 [15,17,14,15,12,14,14,15,12,14,15,15,15,15,15,13,12,16,14,13,12,16,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 199
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 175 [15,11,14,13,12,11,16,14,15,15,14,14,11,12,15,13,11,14,16,14,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h199 : y < 223
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 199 [13,12,15,15,14,14,14,14,13,14,13,13,15,12,14,15,15,14,11,13,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 247
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 223 [14,15,14,15,16,11,13,15,12,11,14,15,16,14,12,13,14,15,13,14,15,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h247 : y < 271
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 40 247 [15,13,12,13,16,16,13,17,14,15,13,11,13,16,13,11,14,14,14,14,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h271 : y < 272
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 40 271 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 41) (u := 109) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 54 [12,12,15,13,15,12,15,16,11,14,15,12,11,14,14,14,14,14,15,11,13,16,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 78 [15,15,13,15,14,15,15,12,15,13,13,12,13,14,13,13,15,13,12,12,13,13,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 102 [15,11,14,13,14,11,14,13,13,15,15,13,11,15,13,12,11,13,14,14,15,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 126 [12,12,14,14,12,15,14,15,14,13,14,12,14,13,13,12,14,16,11,15,13,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 150 [13,14,15,15,15,11,12,14,14,11,14,18,13,13,14,17,14,12,13,14,12,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 174 [15,13,13,14,12,15,14,15,12,15,14,11,14,14,13,11,13,14,13,16,14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 198 [14,12,11,15,15,14,16,13,14,14,12,12,13,16,12,13,15,16,13,13,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 222 [13,12,15,16,11,14,13,12,11,14,15,14,13,14,14,11,13,14,16,11,15,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 41 246 [13,15,15,12,12,15,13,12,15,14,13,14,13,14,12,12,15,14,12,15,15,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 273
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 41 270 [16,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 42) (u := 110) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 53 [14,14,12,16,14,15,14,14,13,13,13,14,14,16,13,13,14,13,11,14,14,16,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 77 [15,14,14,12,15,11,13,14,16,11,12,15,14,14,12,14,16,13,14,13,14,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 101 [16,13,16,12,13,14,15,15,14,14,15,11,14,15,12,11,12,13,17,13,12,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 125 [14,14,11,12,15,14,14,12,14,16,15,13,12,15,14,13,14,13,14,13,15,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 149 [15,14,14,15,11,16,13,13,11,12,14,16,13,12,15,11,13,15,14,11,12,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 173 [12,15,14,13,15,13,14,15,15,14,13,13,14,13,14,16,12,13,15,15,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 197 [15,11,12,14,13,13,12,15,11,13,17,14,11,12,12,16,14,12,15,14,13,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 221 [14,12,15,13,15,13,12,15,13,14,13,14,15,14,11,14,13,15,11,12,15,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 42 245 [15,11,14,13,15,11,12,15,13,14,12,14,13,14,13,15,14,14,14,13,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 274
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 42 269 [14,15,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 43) (u := 111) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 52 [15,14,11,15,14,13,13,12,15,14,12,13,13,14,14,12,15,15,13,12,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 76 [14,14,12,14,11,15,12,15,11,13,14,13,14,16,13,11,14,14,14,11,16,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 100 [12,16,15,14,15,14,15,13,12,15,15,13,12,13,14,14,12,15,14,12,14,11,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 124 [13,11,14,15,13,13,14,13,11,12,15,14,11,14,15,16,15,13,13,13,14,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 148 [14,12,14,14,12,12,13,15,17,13,14,16,12,13,11,16,12,13,11,15,14,14,17,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 172 [13,11,12,14,14,11,14,14,14,13,13,14,14,13,15,15,16,14,12,14,15,12,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 196 [14,13,14,15,14,12,13,11,16,12,13,11,13,15,12,14,13,14,11,14,15,16,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 220 [15,14,15,13,16,15,12,14,14,14,15,12,14,14,13,12,13,15,13,13,13,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 43 244 [11,15,12,14,11,14,14,14,13,14,13,11,14,15,16,11,14,14,13,13,12,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 275
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 43 268 [14,13,14,15,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 44) (u := 112) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 51 [13,11,14,14,13,13,15,12,11,14,13,12,11,13,14,16,15,13,12,14,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 75 [15,14,14,13,14,13,14,13,12,12,16,14,15,15,11,14,18,14,11,13,16,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 99 [12,11,13,13,12,11,16,13,14,14,14,12,12,16,13,12,13,14,14,15,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 123 [13,15,14,14,16,16,14,11,15,14,13,11,13,15,16,14,14,12,11,14,15,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 147 [15,14,14,12,12,14,13,14,12,16,17,14,15,14,13,14,13,14,14,13,16,14,17,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 171 [11,14,14,13,11,12,14,14,15,15,12,11,15,13,12,11,13,14,15,15,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 195 [15,12,14,16,15,14,14,16,13,14,13,14,14,15,14,14,14,11,13,15,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 219 [13,13,15,12,11,14,13,12,11,15,13,13,15,13,12,13,17,13,12,15,15,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 44 243 [12,13,13,14,13,14,13,14,15,14,11,14,16,13,11,14,15,15,14,13,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 276
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 44 267 [12,11,16,14,14,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 45) (u := 113) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 50 [13,15,12,12,14,15,14,11,15,13,12,11,14,13,12,14,15,13,11,13,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 74 [17,14,14,12,15,14,12,12,14,14,15,14,15,15,13,14,12,14,14,12,12,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 98 [11,14,14,12,11,14,13,12,13,14,13,11,14,14,15,11,13,14,14,16,12,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 122 [13,13,14,15,13,16,15,15,13,12,15,14,13,12,14,15,13,11,15,13,12,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 146 [12,14,15,14,11,13,14,14,11,12,13,14,16,14,13,15,13,13,13,15,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 170 [13,12,12,14,13,13,12,14,15,13,11,15,13,12,11,13,15,12,14,15,13,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 194 [15,11,13,15,16,15,14,16,13,13,13,16,16,14,12,15,14,13,13,12,15,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 218 [14,14,14,11,13,14,12,11,14,14,12,14,14,15,11,12,13,14,11,13,14,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 45 242 [15,14,13,12,12,14,16,12,13,14,17,13,12,14,13,13,12,13,15,14,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 277
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 45 266 [11,14,16,12,14,16,13,11,12,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
