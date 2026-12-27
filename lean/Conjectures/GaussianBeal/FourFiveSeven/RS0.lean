import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS0 : List (Nat × Nat × Nat) := [(7,26880,0),(7,26880,1),(7,26880,2),(7,26880,3),(7,26880,4),(7,26880,5),(7,26880,6),(7,26880,7),(7,26880,8),(7,26880,9),(7,26880,10),(7,26880,11),(7,26880,12),(7,26880,13),(7,26880,14),(7,26880,15),(7,26880,16),(7,26880,17),(7,26880,18),(7,26880,19),(7,26880,20),(7,26880,21)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS0 : ∀ t ∈ rowsS0, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 0) (u := 17) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 0 146 [14,13,11,14,15,16,14,14,13,11,15,15,13,11,14,14,16,17,15,14,14,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 181
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 0 170 [16,12,13,14,14,15,16,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 1) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 1 138 [18,15,13,14,13,14,13,12,14,14,13,13,14,14,14,11,13,14,13,11,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 1 162 [12,14,11,14,14,13,11,12,13,13,13,12,13,13,13,14,13,13,13,12,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 189
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 1 186 [14,16,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 2) (u := 30) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 2 133 [14,15,14,11,14,14,14,14,14,14,14,13,13,15,15,15,12,14,14,13,12,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 2 157 [13,15,14,12,14,11,14,12,13,11,14,15,14,15,14,13,11,13,14,14,11,16,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 194
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 2 181 [13,13,13,14,13,14,13,14,14,12,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 3) (u := 35) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h128 : y < 152
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 3 128 [17,14,11,14,13,15,11,13,15,13,15,14,12,11,14,13,12,11,14,14,17,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h152 : y < 176
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 3 152 [12,15,14,12,14,14,15,16,12,15,13,15,14,15,12,15,16,14,14,11,14,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h176 : y < 199
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 3 176 [13,13,18,14,14,12,11,13,13,12,11,13,15,13,15,13,12,16,14,13,12,13,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 4) (u := 39) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 4 124 [14,14,13,14,14,14,13,12,15,14,13,12,15,16,14,11,15,14,12,11,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 4 148 [14,14,11,13,13,15,11,13,14,13,14,14,15,14,17,15,17,14,15,14,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 4 172 [12,15,13,14,12,14,14,14,11,14,14,12,11,14,15,12,13,15,15,11,13,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 203
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 4 196 [14,14,13,14,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 5) (u := 43) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 5 120 [16,14,11,15,13,12,12,14,16,15,13,13,15,12,13,17,14,12,15,14,13,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 5 144 [14,14,15,13,11,15,13,14,11,14,13,15,15,14,13,11,13,15,13,11,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 5 168 [13,14,15,16,13,14,12,14,13,15,12,13,15,13,13,12,13,15,14,13,15,11,13,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 207
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 5 192 [14,11,15,13,13,15,15,13,11,12,13,15,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 6) (u := 47) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 6 116 [11,12,15,13,11,13,15,14,12,13,15,11,12,14,14,11,14,13,15,15,12,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 6 140 [13,17,14,15,17,14,15,14,13,12,14,14,14,15,12,14,14,11,12,16,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 6 164 [14,12,14,15,11,12,14,14,11,15,13,13,14,12,14,14,16,14,17,15,14,17,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 211
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 6 188 [15,13,12,15,15,14,14,12,14,13,11,12,15,14,11,13,16,13,12,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 7) (u := 50) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 7 113 [16,13,12,14,14,14,12,14,16,13,16,16,11,13,13,12,11,15,14,15,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 7 137 [12,14,14,11,15,16,14,14,12,13,13,14,12,13,13,14,15,14,14,12,14,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 7 161 [13,15,14,15,13,11,14,15,14,11,14,13,15,14,13,14,11,14,13,13,11,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 7 185 [16,12,13,14,12,12,14,13,14,15,13,16,12,12,13,14,12,15,15,14,15,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 214
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 7 209 [14,14,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 8) (u := 53) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h110 : y < 134
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 8 110 [12,13,15,13,14,14,13,13,13,15,14,14,14,15,14,16,14,16,14,13,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h134 : y < 158
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 8 134 [11,13,12,13,11,15,12,13,14,13,14,11,13,12,12,11,13,12,14,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h158 : y < 182
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 8 158 [13,12,14,14,15,17,15,14,13,12,13,13,13,13,13,14,14,11,13,12,12,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 206
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 8 182 [14,14,14,14,11,16,12,13,11,13,12,14,14,12,14,13,13,15,13,15,14,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h206 : y < 217
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 8 206 [13,16,13,13,13,14,14,13,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 9) (u := 56) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 9 107 [15,15,14,15,14,14,11,12,17,14,11,14,14,16,15,12,15,13,13,14,12,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 9 131 [12,14,14,12,15,15,14,12,13,15,14,12,11,14,14,13,11,14,14,14,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 9 155 [14,16,16,11,14,15,14,13,15,14,14,15,14,12,15,15,13,12,14,13,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 9 179 [12,13,13,14,12,11,14,16,13,11,14,15,15,12,14,13,11,12,15,13,11,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 220
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 9 203 [15,12,15,15,14,14,12,14,17,12,12,13,13,16,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 10) (u := 58) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h105 : y < 129
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 10 105 [14,13,14,15,13,13,11,14,14,14,11,16,16,12,13,14,13,11,14,14,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h129 : y < 153
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 10 129 [12,14,14,13,12,13,15,14,14,13,13,15,16,12,13,14,14,13,15,14,15,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 177
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 10 153 [14,14,14,11,12,16,12,14,14,13,11,14,13,14,11,15,12,12,14,13,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h177 : y < 201
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 10 177 [15,14,15,14,14,14,13,12,15,15,14,14,14,14,15,13,11,14,14,14,11,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 222
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 10 201 [14,14,13,11,13,14,14,11,15,15,12,13,13,14,12,14,14,16,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 11) (u := 61) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 11 102 [14,14,13,15,14,14,15,12,14,12,12,12,14,14,13,14,17,14,11,13,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 11 126 [14,14,15,13,13,11,13,14,14,11,15,14,14,15,13,12,14,15,12,12,14,14,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 11 150 [12,15,13,12,12,14,13,13,18,16,13,11,15,13,15,11,14,16,17,14,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 11 174 [14,15,11,14,15,14,13,12,12,15,13,12,13,15,14,14,15,12,13,14,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 11 198 [16,14,14,14,11,13,14,13,11,14,17,14,13,13,13,11,12,12,13,11,16,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 225
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 11 222 [13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 12) (u := 63) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 12 100 [12,14,14,11,12,14,14,14,15,14,13,12,12,16,15,12,13,15,14,15,14,15,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 12 124 [14,15,14,16,14,11,15,14,12,11,14,13,14,13,15,15,11,12,14,15,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 12 148 [15,14,16,14,12,12,13,14,12,14,15,14,14,13,13,17,13,13,14,14,16,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 12 172 [14,12,11,14,15,14,15,13,13,11,12,15,14,11,12,16,15,14,13,13,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 12 196 [15,12,13,15,14,15,13,12,15,16,13,15,13,16,13,11,15,15,12,11,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 227
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 12 220 [14,14,11,12,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 13) (u := 66) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h97 : y < 121
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 13 97 [11,16,16,14,11,12,13,14,13,12,15,11,14,16,14,11,14,14,13,16,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 145
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 13 121 [13,14,14,13,13,16,14,13,12,14,16,12,16,16,13,12,17,11,13,14,15,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 13 145 [14,15,12,14,11,13,14,15,11,14,14,13,13,16,14,15,13,13,17,13,14,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 193
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 13 169 [13,14,13,14,12,15,14,14,12,14,11,15,14,14,11,12,15,13,13,12,17,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 217
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 13 193 [15,11,15,14,12,13,13,15,13,13,13,13,13,13,14,14,13,15,13,13,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h217 : y < 230
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 13 217 [13,12,15,11,13,13,13,11,12,13,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 14) (u := 68) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 14 95 [16,13,12,14,16,13,13,14,13,14,13,11,14,16,14,11,15,14,13,15,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 14 119 [14,14,11,14,12,14,14,12,12,15,13,13,14,14,15,12,14,16,14,12,14,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 14 143 [13,13,14,14,11,13,13,18,11,16,16,16,14,16,14,11,12,16,14,11,15,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 14 167 [12,12,13,15,13,15,15,15,12,17,13,13,12,13,13,14,14,13,14,16,13,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 14 191 [13,11,15,14,14,14,14,15,11,12,14,14,11,14,12,14,13,13,12,12,14,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 232
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 14 215 [15,12,14,15,13,12,14,14,14,14,13,13,15,13,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 15) (u := 70) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 15 93 [13,14,14,14,12,13,13,14,14,14,15,14,13,14,13,14,14,14,14,15,14,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 15 117 [14,12,11,13,14,15,13,15,12,11,13,14,12,11,15,17,15,13,14,15,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 15 141 [15,14,14,13,13,12,12,13,17,13,14,14,16,13,12,11,15,15,12,11,16,15,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 15 165 [15,12,11,15,15,12,11,14,15,14,14,14,17,13,12,12,14,14,14,14,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 213
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 15 189 [13,15,13,13,15,17,15,12,11,13,13,12,11,15,13,15,14,14,12,11,13,14,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h213 : y < 234
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 15 213 [14,15,14,13,13,14,13,13,14,14,15,14,14,14,14,13,12,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 16) (u := 72) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h91 : y < 115
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 16 91 [14,15,15,11,14,15,15,11,14,14,14,15,15,14,12,13,14,12,12,15,13,15,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h115 : y < 139
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 16 115 [12,12,13,13,12,12,16,15,14,11,13,13,13,11,12,15,15,14,13,14,11,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 16 139 [11,14,12,14,15,13,14,12,13,14,13,12,15,14,16,13,14,15,12,15,14,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 16 163 [17,14,11,13,14,15,11,15,13,14,15,14,16,11,14,13,14,11,14,14,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 211
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 16 187 [12,13,14,12,12,14,14,13,16,15,12,12,13,13,13,12,14,15,16,11,12,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h211 : y < 235
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 16 211 [12,16,15,16,14,16,11,12,13,14,11,14,15,16,13,14,14,12,15,15,13,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 236
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 7 16 235 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 17) (u := 74) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h89 : y < 113
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 17 89 [14,14,14,11,14,15,14,11,15,14,12,12,14,14,11,14,14,14,11,12,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 137
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 17 113 [15,14,13,13,15,14,13,12,15,16,15,12,14,16,12,12,14,13,14,13,11,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h137 : y < 161
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 17 137 [11,12,15,13,12,14,14,11,14,14,12,11,12,14,14,12,13,13,14,15,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 185
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 17 161 [15,14,15,14,16,14,15,13,13,15,13,14,14,11,13,14,12,11,12,14,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 17 185 [11,14,15,12,11,14,14,15,12,13,13,14,13,12,12,15,13,12,15,15,15,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h209 : y < 233
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 17 209 [15,13,13,14,15,13,11,14,15,12,11,13,13,13,12,13,13,11,12,14,15,11,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 238
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 17 233 [13,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 18) (u := 76) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h87 : y < 111
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 18 87 [12,14,14,13,12,14,13,14,15,14,13,12,13,14,11,12,15,13,11,13,14,16,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h111 : y < 135
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 18 111 [13,11,15,15,15,11,14,14,13,13,14,14,13,14,13,13,13,12,13,13,15,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h135 : y < 159
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 18 135 [16,12,15,14,12,17,14,11,12,15,13,11,13,15,14,14,14,14,11,18,14,16,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 183
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 18 159 [15,14,13,14,12,13,14,13,15,14,12,15,14,17,12,13,13,14,14,15,13,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h183 : y < 207
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 18 183 [11,12,13,17,11,13,16,12,15,13,15,11,15,14,14,11,14,13,14,13,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 231
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 18 207 [14,14,14,12,15,15,15,12,13,14,16,15,13,14,12,14,15,11,12,14,14,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h231 : y < 240
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 18 231 [15,14,14,13,11,14,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 19) (u := 78) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h85 : y < 109
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 19 85 [15,15,13,14,12,12,13,13,12,17,15,15,14,13,14,13,12,12,14,16,13,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h109 : y < 133
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 19 109 [14,11,13,14,14,11,13,13,14,13,12,14,11,14,12,13,11,14,13,13,14,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h133 : y < 157
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 19 133 [14,12,13,13,15,13,13,14,14,16,14,13,16,14,14,14,17,13,11,14,16,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h157 : y < 181
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 19 157 [14,13,15,12,13,11,12,12,14,11,15,14,14,14,12,14,15,13,12,13,17,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h181 : y < 205
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 19 181 [15,13,13,15,14,14,14,14,16,14,13,11,13,13,12,11,14,13,14,13,12,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h205 : y < 229
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 19 205 [12,13,11,14,13,14,14,12,13,14,13,12,14,14,15,15,14,16,14,12,12,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h229 : y < 242
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 7 19 229 [13,15,15,17,11,13,14,12,11,14,14,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 20) (u := 80) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h83 : y < 107
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 20 83 [13,12,14,15,14,14,11,19,15,13,11,13,14,16,13,15,15,14,15,12,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 131
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 20 107 [15,15,14,12,13,13,13,12,13,14,14,14,11,15,12,14,11,13,12,14,15,14,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 155
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 20 131 [12,15,15,11,14,15,15,15,14,15,15,12,12,14,14,16,14,16,16,14,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h155 : y < 179
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 20 155 [12,13,14,14,14,11,13,12,14,11,13,12,14,13,14,14,11,13,14,13,11,14,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h179 : y < 203
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 20 179 [14,15,13,13,12,12,16,15,14,15,15,16,14,12,15,15,12,12,15,13,15,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h203 : y < 227
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 20 203 [12,13,11,15,12,14,14,13,14,11,14,14,13,11,13,15,15,14,13,14,14,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 244
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 20 227 [15,15,13,15,14,13,12,13,15,20,12,13,13,16,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 21) (u := 81) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h82 : y < 106
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 21 82 [13,13,14,15,16,11,14,17,13,11,13,14,14,14,13,14,11,15,16,12,11,17,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 130
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 21 106 [14,13,13,13,14,14,12,14,15,13,12,14,14,14,14,13,13,16,14,17,15,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h130 : y < 154
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 21 130 [15,14,11,13,13,13,14,14,16,11,13,14,12,11,14,15,12,16,13,13,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 178
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 21 154 [15,15,13,12,14,15,13,14,13,17,14,13,14,16,14,11,14,15,15,11,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h178 : y < 202
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 21 178 [13,15,11,16,14,12,11,14,14,12,15,13,14,13,13,14,12,14,15,13,12,15,15,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h202 : y < 226
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 21 202 [13,15,13,13,14,14,14,14,11,14,15,13,11,13,13,14,14,14,14,11,12,17,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h226 : y < 245
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 21 226 [15,15,12,14,13,13,14,13,14,12,13,17,13,12,15,16,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
