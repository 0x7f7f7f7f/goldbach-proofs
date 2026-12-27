import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS34 : List (Nat × Nat × Nat) := [(7,26880,314),(7,26880,315),(7,26880,316),(7,26880,317),(7,26880,318),(7,26880,319),(7,26880,320),(7,26880,321),(7,26880,322),(7,26880,323),(7,26880,324),(7,26880,325),(7,26880,326)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS34 : ∀ t ∈ rowsS34, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 314) (u := 63) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 314 100 [11,14,14,12,11,16,14,14,12,13,13,11,15,13,15,11,14,15,16,13,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 314 124 [13,14,14,14,14,12,13,13,12,12,17,13,14,15,14,14,12,11,13,13,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 314 148 [13,14,14,15,11,13,15,14,11,15,17,14,15,13,17,16,17,13,15,13,17,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 314 172 [15,14,12,15,14,13,14,14,14,12,11,14,14,12,11,14,14,15,13,14,18,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 314 196 [14,11,14,14,14,14,13,14,13,12,13,13,15,16,13,12,15,13,15,12,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 227
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 314 220 [14,15,12,11,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 315) (u := 61) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 315 102 [16,13,14,14,14,14,14,11,14,14,12,11,14,14,15,13,14,15,11,13,14,13,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 315 126 [16,14,14,13,13,12,12,13,15,12,14,15,14,14,13,13,13,13,15,13,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 315 150 [11,14,14,12,11,12,13,14,15,14,15,11,12,13,12,11,16,14,16,14,13,12,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 315 174 [13,13,12,13,14,14,14,13,15,13,13,14,14,13,14,15,13,11,15,13,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 315 198 [14,14,16,15,11,13,13,13,11,16,14,14,15,13,14,12,12,14,14,12,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 225
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 315 222 [13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 316) (u := 58) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 316 105 [14,15,14,14,13,13,12,14,15,14,12,14,14,11,15,14,14,11,12,15,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 316 129 [11,15,13,13,11,13,14,13,15,13,14,15,14,12,12,16,16,13,13,14,13,13,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 316 153 [14,14,14,12,14,15,11,13,14,13,11,13,14,14,12,15,14,11,14,14,14,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 316 177 [14,14,14,13,15,15,12,12,13,16,14,14,16,14,14,14,12,13,13,15,12,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 222
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 316 201 [14,15,12,11,13,13,15,12,14,13,11,13,15,14,11,14,13,13,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 317) (u := 56) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 317 107 [14,14,13,13,13,15,12,12,15,14,12,15,14,14,15,12,13,18,15,14,11,14,17,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 317 131 [11,15,14,12,14,15,17,11,14,15,14,11,12,13,14,13,12,13,14,12,12,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 317 155 [14,17,14,12,14,13,15,14,15,14,15,14,13,11,13,17,14,11,14,13,12,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 317 179 [11,13,14,14,11,12,13,15,14,12,17,15,14,12,13,15,12,15,17,14,12,13,15,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 220
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 317 203 [13,12,15,14,13,16,11,14,15,12,11,15,14,14,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 318) (u := 53) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 318 110 [11,15,15,13,14,14,14,14,15,14,17,16,14,13,14,13,13,14,13,14,14,12,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 318 134 [12,14,11,12,12,12,11,16,14,14,15,12,14,11,16,12,14,11,13,15,13,15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 318 158 [13,14,14,15,14,15,13,16,13,13,13,14,12,16,14,15,13,12,14,11,15,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 318 182 [15,14,14,15,12,12,11,12,12,13,11,14,15,12,14,13,14,14,13,14,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 217
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 318 206 [18,13,15,13,13,13,14,14,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 319) (u := 50) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 319 113 [14,15,11,14,13,14,11,14,15,15,15,14,12,13,14,13,12,14,15,13,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 319 137 [12,14,13,12,14,14,14,14,11,13,14,13,11,13,14,15,15,15,15,11,12,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 319 161 [15,15,15,15,15,12,13,13,12,12,15,15,15,16,13,13,12,14,14,13,12,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 319 185 [14,11,13,13,12,11,14,13,14,13,16,13,11,13,14,14,11,14,16,15,15,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 214
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 319 209 [13,13,12,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 320) (u := 47) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 320 116 [12,11,14,14,12,14,14,13,11,12,14,12,11,15,15,12,14,13,15,15,14,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 320 140 [14,15,14,15,14,18,13,14,14,13,13,12,15,13,11,15,15,12,11,14,14,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 320 164 [15,11,13,14,12,11,15,15,12,14,15,12,14,13,13,13,14,17,13,16,14,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 211
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 320 188 [13,15,13,15,15,13,14,11,16,15,12,11,14,12,12,13,14,13,11,13,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 321) (u := 43) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 321 120 [14,15,11,14,15,13,11,13,14,15,13,13,14,11,13,15,16,11,13,14,13,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 321 144 [14,13,13,13,12,15,13,14,12,13,14,14,14,13,13,12,13,14,13,11,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 321 168 [13,13,13,13,13,13,11,13,13,15,11,14,14,13,14,13,12,13,13,13,13,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 207
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 321 192 [13,12,13,14,13,15,14,14,12,14,16,13,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 322) (u := 39) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 322 124 [14,15,14,14,16,14,12,11,14,14,12,11,13,13,15,12,15,13,11,12,13,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 322 148 [15,17,12,12,15,14,12,13,15,16,14,12,14,14,12,12,12,14,13,12,13,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 322 172 [11,14,15,12,11,17,15,14,12,15,13,11,12,14,15,11,16,14,14,12,12,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 203
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 322 196 [12,13,15,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 323) (u := 35) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 323 128 [14,14,12,12,13,13,12,15,15,13,15,14,11,12,12,14,11,12,14,14,14,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 323 152 [14,17,13,11,15,15,13,15,14,13,12,13,12,14,13,15,14,15,15,12,13,17,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 199
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 323 176 [15,13,14,14,14,11,12,13,12,11,12,13,16,13,15,16,11,14,14,12,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 324) (u := 30) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 324 133 [13,15,13,12,13,16,13,12,14,14,15,12,13,14,13,14,11,14,13,12,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 324 157 [13,15,14,11,14,12,14,11,14,12,14,15,14,14,16,13,12,12,14,13,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 194
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 324 181 [13,12,15,14,14,12,14,15,14,11,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 325) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 325 138 [14,17,16,13,14,14,13,14,16,15,13,14,12,14,14,12,13,14,13,12,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 325 162 [11,17,12,14,14,14,12,11,13,14,13,11,13,14,12,14,14,15,16,13,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 189
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 325 186 [15,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 326) (u := 17) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 326 146 [12,13,12,14,14,14,14,13,14,12,13,13,13,12,15,14,13,21,13,14,16,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 181
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 326 170 [14,11,13,14,14,13,14,13,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
