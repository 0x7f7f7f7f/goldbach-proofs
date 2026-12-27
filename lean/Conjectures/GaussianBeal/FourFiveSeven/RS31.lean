import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS31 : List (Nat × Nat × Nat) := [(7,26880,275),(7,26880,276),(7,26880,277),(7,26880,278),(7,26880,279),(7,26880,280),(7,26880,281),(7,26880,282),(7,26880,283),(7,26880,284),(7,26880,285)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS31 : ∀ t ∈ rowsS31, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 275) (u := 119) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h44 : y < 68
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 44 [12,15,13,11,14,16,16,11,16,13,13,14,15,14,17,13,13,14,15,14,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h68 : y < 92
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 68 [13,14,12,13,13,13,12,15,14,11,13,14,15,11,13,14,13,12,13,14,11,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h92 : y < 116
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 92 [11,14,13,14,14,13,14,14,13,14,13,13,14,14,13,15,13,14,14,12,14,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h116 : y < 140
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 116 [14,17,11,14,13,14,11,13,13,14,12,15,14,11,14,14,14,11,15,16,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 140 [15,16,14,13,13,14,16,15,14,13,14,14,12,14,15,13,12,16,14,11,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 164 [13,15,14,12,14,15,11,13,15,13,11,13,14,14,14,15,15,13,13,14,14,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 188 [14,14,15,15,15,12,14,14,14,12,13,16,11,14,13,13,11,13,13,13,12,17,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 212 [14,13,14,11,14,14,14,16,14,13,14,13,13,14,13,13,14,13,13,13,13,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 275 236 [14,13,12,14,14,11,13,14,13,11,15,14,13,12,14,16,11,13,13,14,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 283
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 7 275 260 [14,13,14,14,15,13,14,13,18,13,15,13,13,13,15,12,15,15,14,12,13,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 276) (u := 118) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h45 : y < 69
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 45 [11,15,15,15,11,15,15,14,15,13,15,11,14,14,14,11,12,14,14,13,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h69 : y < 93
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 69 [15,15,13,12,16,15,14,12,13,15,17,15,12,15,15,14,15,11,14,14,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h93 : y < 117
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 93 [13,14,15,14,11,13,15,14,11,12,13,13,13,12,15,14,12,13,14,17,12,12,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h117 : y < 141
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 117 [12,13,15,14,15,12,14,14,13,13,11,15,14,13,11,14,14,13,13,14,14,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 141 [13,11,12,14,14,15,12,14,14,13,14,14,14,12,12,14,16,12,13,12,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 165 [14,12,14,11,16,14,12,11,13,13,13,13,14,14,11,15,13,14,11,12,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 213
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 189 [14,14,14,13,14,13,12,14,14,15,12,13,14,14,14,12,16,13,16,14,11,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h213 : y < 237
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 213 [11,17,13,13,12,14,15,11,13,13,14,11,12,14,16,13,12,13,16,13,13,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h237 : y < 261
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 276 237 [12,14,14,12,16,13,16,15,12,16,17,15,13,11,13,15,15,11,14,16,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h261 : y < 282
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 7 276 261 [11,14,14,14,11,12,13,14,14,12,15,13,15,13,15,16,12,15,16,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 277) (u := 117) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h46 : y < 70
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 46 [14,13,14,14,14,14,12,15,11,12,12,13,11,14,15,14,13,12,13,11,13,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h70 : y < 94
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 70 [14,14,15,15,13,13,13,14,15,17,14,14,16,16,13,13,16,14,14,17,13,15,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h94 : y < 118
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 94 [13,11,14,12,14,11,14,13,14,14,12,13,11,12,12,13,11,14,14,13,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h118 : y < 142
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 118 [14,14,13,13,15,14,14,13,13,12,12,13,14,13,14,15,12,14,11,13,12,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 142 [14,16,13,12,14,11,12,12,14,11,13,15,14,13,14,14,14,13,15,17,15,21,15,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 166 [15,14,14,14,14,14,13,16,14,12,14,11,12,12,13,11,14,15,13,12,12,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 190 [12,14,11,15,14,13,14,13,12,12,13,13,14,14,16,14,14,13,14,13,14,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 214 [14,14,12,13,11,12,12,14,11,14,14,14,14,12,13,11,13,12,13,11,13,15,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 262
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 277 238 [14,13,15,13,13,15,15,14,14,17,15,14,13,14,13,15,15,13,14,12,15,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h262 : y < 281
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 277 262 [14,11,13,14,15,13,12,14,11,12,12,16,11,14,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 278) (u := 116) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h47 : y < 71
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 47 [12,14,16,17,13,13,14,12,13,13,13,12,13,14,15,13,11,13,13,13,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h71 : y < 95
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 71 [16,16,14,11,13,13,15,11,14,13,15,15,15,12,15,13,12,12,13,14,13,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h95 : y < 119
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 95 [12,13,13,14,12,14,16,16,14,11,13,13,13,11,13,14,16,16,14,14,11,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 143
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 119 [11,13,14,15,15,14,12,15,14,12,12,15,15,14,13,14,13,12,12,15,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 143 [14,16,11,16,15,12,11,15,15,15,16,14,17,11,14,13,14,11,14,15,15,16,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 191
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 167 [14,14,13,12,17,14,15,15,15,16,12,12,15,15,12,15,14,13,14,11,13,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 215
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 191 [13,14,13,14,15,15,11,12,14,15,11,14,16,16,14,13,12,15,13,13,12,14,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h215 : y < 239
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 215 [15,14,14,12,13,14,13,12,14,16,15,14,11,14,13,13,11,14,14,15,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h239 : y < 263
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 278 239 [12,14,15,11,15,15,15,14,14,12,15,13,14,12,13,15,15,13,14,14,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h263 : y < 280
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 278 263 [12,14,15,14,14,11,13,14,13,11,13,14,13,17,15,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 279) (u := 115) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 48 [14,12,13,13,14,14,13,14,14,14,13,14,16,15,16,14,14,13,13,13,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 72 [11,15,14,12,11,14,14,12,17,13,13,11,16,13,12,11,15,14,12,13,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 96 [12,14,13,14,14,14,15,15,14,13,14,14,13,16,15,15,14,11,14,14,12,11,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 120 [12,13,14,16,11,14,13,12,11,17,14,12,14,13,15,14,12,13,13,13,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 144 [13,13,15,13,15,14,15,14,16,15,11,14,14,12,11,15,19,12,14,17,13,11,19,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 168 [12,11,14,14,12,15,15,14,15,13,16,13,15,13,14,14,14,14,14,13,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 192 [16,13,14,11,14,18,12,11,13,13,12,15,13,13,11,13,14,12,11,13,14,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 216 [16,15,13,13,13,13,13,15,15,14,13,14,13,13,12,14,14,13,14,14,11,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 279 240 [11,13,15,12,13,14,17,11,14,14,12,11,13,16,12,14,13,14,14,13,13,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 279
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 279 264 [15,16,15,13,14,14,14,13,13,14,13,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 280) (u := 114) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h49 : y < 73
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 280 49 [14,14,11,13,14,14,11,13,15,14,14,14,14,15,15,12,16,12,13,14,15,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h73 : y < 97
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 280 73 [13,13,14,13,12,15,15,14,11,14,15,14,11,12,15,16,12,13,16,11,13,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h97 : y < 119
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 280 97 [14,12,14,15,13,13,15,12,15,13,12,14,13,13,12,14,15,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h119 : y < 120
    · obtain rfl : y = 119 := by omega
      exact good_of_flags (r := 7) (x := 280) (y := 119) (n := 13) gsOK [⟨1160,488,117,-44,1,-7,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 280 120 [14,15,11,14,15,16,11,15,14,16,15,13,14,11,13,13,14,11,14,13,14,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 280 144 [14,13,13,14,12,15,14,18,12,13,14,13,14,14,13,12,12,16,15,11,15,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 280 168 [14,14,14,13,14,14,11,17,13,15,11,13,14,14,14,13,15,13,13,14,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 207
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 280 192 [14,12,14,14,15,15,13,15,12,15,16,14,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h207 : y < 208
    · obtain rfl : y = 207 := by omega
      exact good_of_flags (r := 7) (x := 280) (y := 207) (n := 13) gsOK [⟨1160,2214,117,44,1,7,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h208 : y < 232
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 280 208 [11,13,14,14,13,15,14,11,13,14,14,11,14,16,12,16,14,13,15,13,12,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 256
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 280 232 [14,14,12,15,14,12,15,15,12,12,13,15,13,11,14,15,15,11,14,13,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h256 : y < 278
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 7 280 256 [11,15,13,14,11,15,12,15,15,13,13,14,14,15,14,12,13,14,13,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 281) (u := 113) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h50 : y < 74
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 50 [14,14,15,11,15,17,13,12,15,13,11,12,14,14,11,13,14,13,12,13,16,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 98
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 74 [14,14,14,12,14,16,13,14,13,15,15,13,15,16,13,14,11,14,14,13,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h98 : y < 122
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 98 [12,16,15,11,12,13,14,11,14,15,13,12,13,15,15,12,13,14,14,15,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h122 : y < 146
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 122 [12,13,14,16,13,14,14,14,13,11,14,15,13,11,14,14,14,12,17,13,11,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 146 [11,14,14,13,12,14,16,14,12,14,13,14,14,13,15,13,13,13,13,14,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 194
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 170 [13,14,11,13,15,13,11,13,13,14,12,14,14,11,12,14,18,11,14,14,14,12,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 218
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 194 [14,12,13,13,14,14,13,15,14,13,12,13,14,15,14,15,14,14,13,11,15,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h218 : y < 242
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 218 [14,16,13,12,13,13,11,12,15,15,11,14,15,13,12,13,14,14,12,13,14,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h242 : y < 266
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 281 242 [15,15,13,13,13,15,14,12,14,14,14,14,11,14,15,14,11,13,14,14,12,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h266 : y < 277
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 7 281 266 [12,14,15,11,14,17,16,12,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 282) (u := 112) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h51 : y < 75
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 51 [12,12,13,16,13,14,13,11,12,13,13,11,12,15,14,14,14,13,11,13,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h75 : y < 99
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 75 [15,13,13,13,15,12,12,13,14,14,15,14,14,15,12,14,14,13,12,15,15,16,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 123
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 99 [11,12,13,14,11,12,16,14,14,15,14,11,14,13,14,11,14,15,14,15,16,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h123 : y < 147
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 123 [13,15,13,13,13,15,14,12,14,16,13,12,15,14,15,14,16,11,12,16,13,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 147 [14,13,14,13,11,13,13,12,11,16,14,14,14,14,13,12,17,12,14,13,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 195
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 171 [12,12,14,14,12,13,14,14,14,16,11,12,14,15,11,12,15,13,15,13,15,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 219
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 195 [13,11,14,15,13,14,13,15,13,13,14,16,16,15,14,16,13,12,13,13,13,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h219 : y < 243
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 219 [13,14,16,11,12,13,13,11,12,15,15,15,16,16,11,14,13,13,11,15,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h243 : y < 267
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 282 243 [13,14,12,12,15,13,14,13,15,14,12,13,13,14,12,13,14,14,14,15,11,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h267 : y < 276
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 7 282 267 [11,12,14,14,14,16,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 283) (u := 111) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h52 : y < 76
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 52 [17,14,12,16,15,14,13,13,14,14,14,13,13,14,15,11,15,15,14,11,13,13,18,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h76 : y < 100
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 76 [17,15,11,13,12,14,11,14,12,16,15,12,15,17,13,12,12,16,15,12,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 100 [14,15,15,14,14,14,14,16,11,14,14,12,11,13,16,13,12,15,13,11,14,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 148
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 124 [13,12,14,16,16,13,16,13,12,13,18,16,12,15,16,14,14,13,15,15,13,15,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 148 [16,11,14,15,13,11,13,15,15,16,13,13,11,13,12,12,11,13,12,13,14,15,16,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 196
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 172 [14,12,13,15,13,12,15,15,15,16,13,15,15,14,13,14,15,16,11,16,17,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 196 [16,14,15,15,14,11,13,12,15,11,13,12,13,15,12,13,15,14,12,12,14,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 244
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 220 [14,14,14,13,15,15,13,13,14,14,14,11,15,15,12,11,14,17,16,12,16,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h244 : y < 268
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 283 244 [12,13,11,13,12,15,18,14,17,13,13,12,14,15,15,12,16,14,13,13,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h268 : y < 275
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 283 268 [14,13,15,15,11,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 284) (u := 110) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h53 : y < 77
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 53 [14,13,14,14,15,13,15,14,15,13,15,14,15,12,14,13,13,14,12,16,14,13,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h77 : y < 101
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 77 [14,14,15,11,14,12,15,15,13,12,11,14,15,15,11,15,16,13,13,14,13,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h101 : y < 125
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 101 [14,14,13,15,14,15,13,13,15,15,14,12,15,15,13,12,11,13,17,13,11,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 149
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 125 [14,13,12,11,13,15,14,11,14,14,12,13,12,15,14,13,14,14,14,14,14,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 149 [13,14,14,14,12,15,13,13,12,11,14,14,12,11,13,12,12,14,13,12,11,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 197
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 173 [11,14,14,14,14,13,16,14,13,14,13,13,13,13,14,16,12,14,12,14,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h197 : y < 221
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 197 [14,12,11,14,13,12,11,13,12,13,18,14,12,11,14,16,15,11,13,15,15,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h221 : y < 245
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 221 [14,15,13,13,13,14,14,15,14,13,13,13,15,15,12,15,16,13,12,11,14,16,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 269
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 284 245 [13,12,16,14,14,12,11,14,14,15,11,14,14,14,14,12,15,13,15,14,16,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h269 : y < 274
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 7 284 269 [15,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 285) (u := 109) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h54 : y < 78
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 54 [13,11,16,13,15,11,16,15,12,16,14,12,12,13,12,13,13,15,14,12,13,15,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h78 : y < 102
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 78 [15,16,13,16,15,14,15,11,15,14,12,11,16,15,14,15,14,12,11,12,14,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h102 : y < 126
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 102 [15,12,15,14,12,12,13,16,14,14,15,13,12,15,16,13,12,15,15,15,14,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h126 : y < 150
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 126 [11,13,13,14,11,13,14,14,15,14,13,11,12,15,13,11,20,14,12,13,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 150 [15,15,15,14,14,12,13,14,13,12,13,14,16,19,15,14,13,11,14,13,14,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 198
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 174 [15,15,15,14,11,13,13,14,11,14,19,12,14,15,12,12,13,14,15,13,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h198 : y < 222
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 198 [14,14,12,14,13,14,13,16,15,15,11,13,15,15,11,14,15,13,13,15,13,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h222 : y < 246
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 222 [16,11,15,16,12,13,13,12,12,12,13,15,14,15,15,12,12,14,15,12,15,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h246 : y < 270
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 285 246 [13,15,15,11,15,15,14,11,14,15,14,14,12,13,11,12,14,15,11,15,15,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h270 : y < 273
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 285 270 [15,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
