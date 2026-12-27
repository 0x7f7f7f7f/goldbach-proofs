import Conjectures.GaussianBeal.FourFiveSeven.Gates

namespace G45.Box


def rowsS17 : List (Nat × Nat × Nat) := [(7,26880,161),(7,26880,162),(7,26880,163),(7,26880,164),(7,26880,165),(7,26880,166),(7,26880,167)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKS17 : ∀ t ∈ rowsS17, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 7) (M := 26880) (x := 161) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 0 [12,13,14,14,12,11,15,15,15,11,15,14,15,14,14,14,13,13,18,16,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 24 [13,14,13,14,15,14,12,14,15,13,12,11,13,14,13,11,14,12,13,15,14,12,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 48 [18,14,11,14,14,14,15,12,16,14,13,13,15,13,14,13,14,14,13,13,15,16,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 72 [14,14,13,12,11,14,14,13,11,15,12,14,15,14,12,11,14,15,13,11,18,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 96 [13,16,15,15,14,16,15,15,12,15,14,14,13,13,15,14,12,15,14,13,12,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 120 [13,11,15,12,12,15,14,12,11,15,14,14,11,13,14,13,13,15,13,15,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 161
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 161 144 [15,13,16,15,12,14,13,15,13,12,14,15,13,12,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 162
    · obtain rfl : y = 161 := by omega
      exact good_of_flags (r := 7) (x := 161) (y := 161) (n := 14) gsOK [⟨1351,1355,-2,-2,-1,-1,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 161 162 [11,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 166
    · obtain rfl : y = 165 := by omega
      exact good_of_flags (r := 7) (x := 161) (y := 165) (n := 14) gsOK [⟨1351,1347,-2,2,-1,1,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h166 : y < 190
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 166 [14,16,12,11,13,16,14,11,13,16,13,14,12,16,15,14,16,14,13,14,16,16,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h190 : y < 214
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 190 [14,14,14,14,12,14,13,15,12,11,14,16,12,11,15,12,13,15,14,12,11,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h214 : y < 238
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 214 [11,13,16,13,13,13,14,16,12,16,16,15,13,15,16,15,13,14,13,15,17,12,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h238 : y < 262
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 238 [14,12,11,14,16,13,11,15,12,13,14,14,12,11,13,14,14,11,15,15,16,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h262 : y < 286
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 262 [14,13,13,13,15,14,14,14,15,12,15,13,14,14,12,14,17,12,12,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h286 : y < 310
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 161 286 [14,12,13,14,14,12,11,13,15,13,11,14,15,14,14,13,13,14,13,12,14,15,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h310 : y < 327
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 7 161 310 [14,14,14,13,15,14,16,12,15,15,15,12,11,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 162) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 0 [13,14,14,11,12,13,16,11,13,15,13,13,13,14,11,12,13,14,11,14,15,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 24 [14,12,13,14,13,14,14,15,12,15,16,13,12,14,13,13,15,13,15,14,11,13,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 48 [11,14,14,15,13,15,13,11,13,14,14,11,16,15,12,16,14,12,12,14,13,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 72 [13,12,15,13,12,12,13,13,13,14,14,15,17,11,13,13,13,11,14,14,14,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 96 [11,14,13,14,11,15,15,12,13,14,12,12,13,13,15,15,16,16,12,13,13,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 120 [16,15,14,14,15,14,11,13,14,15,11,16,16,14,15,13,13,11,13,13,15,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 163
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 162 144 [12,14,12,12,12,14,14,14,13,13,15,12,13,14,14,12,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 164 [12,15,14,11,14,14,13,11,16,14,14,14,14,13,11,12,12,14,11,15,13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 188 [13,12,14,13,15,13,16,15,12,15,14,14,12,14,15,14,13,15,15,14,11,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 212 [11,15,15,15,15,13,13,11,12,13,13,11,16,16,12,13,14,13,12,12,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 236 [14,12,14,13,13,12,17,15,14,14,14,14,14,11,12,13,15,11,14,14,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 260 [11,12,14,15,11,15,15,12,14,13,13,12,13,16,13,15,13,13,12,13,17,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 162 284 [15,14,15,14,14,14,11,13,15,15,11,15,14,14,14,14,14,11,13,14,14,11,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 327
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 162 308 [12,13,13,12,12,14,13,13,14,15,13,12,15,14,12,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 163) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 0 [15,18,13,13,13,15,13,15,15,16,14,14,11,15,14,13,11,14,15,13,13,16,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 24 [12,15,14,11,13,14,13,16,12,14,16,13,12,13,14,14,12,14,14,13,13,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 48 [15,14,14,14,15,11,13,14,13,11,15,13,14,14,14,12,11,12,16,14,11,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 72 [15,12,14,14,13,13,14,14,14,13,15,15,13,13,15,15,13,16,14,14,16,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 99
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 163 96 [14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h99 : y < 100
    · obtain rfl : y = 99 := by omega
      exact good_of_flags (r := 7) (x := 163) (y := 99) (n := 15) gsOK [⟨1095,1095,0,-64,4,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h100 : y < 124
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 100 [14,15,13,15,13,11,14,16,13,11,14,15,15,13,13,13,15,14,13,16,14,15,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h124 : y < 131
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 163 124 [14,14,12,13,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h131 : y < 132
    · obtain rfl : y = 131 := by omega
      exact good_of_flags (r := 7) (x := 163) (y := 131) (n := 16) gsOK [⟨1351,1479,0,-32,-4,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h132 : y < 156
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 132 [14,14,14,11,14,15,12,11,15,14,14,12,14,14,11,13,13,13,11,14,14,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h156 : y < 162
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 7 163 156 [13,15,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_lo (by decide)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_lo (by decide)
    by_cases h165 : y < 189
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 165 [14,13,13,13,16,13,13,15,15,14,14,11,13,14,13,11,14,14,12,14,14,15,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h189 : y < 195
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 7 163 189 [15,13,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 196
    · obtain rfl : y = 195 := by omega
      exact good_of_flags (r := 7) (x := 163) (y := 195) (n := 15) gsOK [⟨1351,1223,0,32,-4,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h196 : y < 220
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 196 [12,16,14,14,12,13,13,15,13,16,13,15,14,14,15,14,13,14,15,15,13,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h220 : y < 227
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 7 163 220 [14,11,14,16,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h227 : y < 228
    · obtain rfl : y = 227 := by omega
      exact good_of_flags (r := 7) (x := 163) (y := 227) (n := 15) gsOK [⟨1095,1607,0,64,4,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h228 : y < 252
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 228 [11,13,14,14,11,13,15,14,14,15,14,16,15,13,14,15,15,13,14,14,13,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h252 : y < 276
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 252 [13,12,15,13,16,13,11,14,15,12,11,12,14,14,14,14,16,11,13,14,13,11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h276 : y < 300
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 276 [13,14,15,13,14,13,14,13,14,14,12,14,14,14,12,13,15,13,12,15,14,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h300 : y < 324
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 163 300 [14,15,12,11,14,15,14,13,15,13,11,13,13,15,11,13,14,15,16,15,13,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h324 : y < 327
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 163 324 [13,17,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 164) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 0 [14,13,14,12,14,14,14,12,15,15,15,13,15,12,12,12,14,13,12,15,15,11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 24 [14,11,13,13,13,14,15,14,11,14,13,13,11,17,14,12,14,13,13,15,12,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 48 [12,12,14,15,15,14,12,12,13,15,15,12,16,15,11,14,12,13,11,14,14,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 72 [15,11,14,14,13,11,14,14,14,14,14,13,15,12,13,14,14,12,13,14,14,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 96 [12,17,14,15,12,14,14,11,15,13,13,11,12,13,13,14,15,13,11,13,14,13,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 120 [15,15,16,14,14,14,12,15,13,16,12,14,14,15,14,13,14,12,13,12,13,12,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 163
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 164 144 [11,14,14,14,11,13,14,14,14,15,13,11,15,13,13,11,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 164 [13,15,14,12,14,13,15,12,14,15,14,14,13,14,12,13,14,14,12,15,14,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 212
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 188 [13,11,14,14,13,15,14,14,11,15,13,15,11,14,14,13,15,15,16,15,12,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h212 : y < 236
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 212 [12,13,15,14,14,14,12,12,14,13,16,12,14,13,11,15,14,18,11,12,12,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h236 : y < 260
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 236 [14,11,14,14,14,11,15,14,13,14,14,14,14,12,13,13,13,12,15,15,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h260 : y < 284
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 260 [12,13,12,13,12,15,15,11,15,15,14,11,12,13,15,16,14,12,11,13,14,12,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h284 : y < 308
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 164 284 [14,14,14,12,14,17,12,14,14,14,12,13,16,14,13,13,14,12,14,14,14,12,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h308 : y < 327
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 7 164 308 [11,13,14,12,11,12,15,13,15,16,16,11,13,14,13,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 165) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 0 [11,13,13,15,11,12,13,14,15,12,14,14,15,14,13,13,15,13,13,16,14,14,14,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 24 [15,14,13,13,16,14,11,15,15,15,11,12,16,14,13,12,13,11,13,15,13,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 48 [13,14,12,13,14,14,14,16,15,15,13,14,14,13,16,14,15,18,13,14,13,13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 72 [14,14,14,11,12,13,16,12,12,15,11,12,14,14,11,12,14,16,13,12,14,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 96 [12,16,14,16,13,14,14,14,12,14,14,13,14,14,14,15,11,16,13,18,11,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 120 [13,12,14,11,13,13,13,11,12,13,13,13,12,14,13,15,12,15,14,15,13,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 144 [13,13,14,16,13,13,13,14,15,11,15,16,14,11,12,14,16,12,12,23,11,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 168 [11,12,14,16,16,12,15,14,14,13,14,15,13,13,14,15,13,14,13,15,14,15,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 192 [14,13,11,14,14,13,11,12,14,13,14,12,13,11,13,14,15,11,12,17,13,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 216 [14,13,14,14,14,14,12,13,14,13,14,15,13,15,12,14,15,13,14,11,13,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 240 [12,13,14,12,12,16,11,12,15,14,11,12,14,14,14,12,15,14,14,14,14,17,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 264 [15,13,13,13,13,15,16,15,13,13,14,14,11,14,13,14,11,12,14,16,14,12,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 165 288 [14,14,15,11,12,15,15,15,12,14,15,13,13,13,15,17,13,14,14,16,14,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 165 312 [14,13,16,14,13,11,16,14,14,11,12,15,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 166) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 0 [12,16,11,13,14,13,13,13,13,11,14,15,13,11,15,15,14,13,12,17,17,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 24 [14,16,12,14,15,13,12,14,13,14,13,14,15,12,14,11,15,12,13,11,14,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 48 [17,12,11,15,15,15,11,15,14,14,14,13,15,14,12,17,13,15,13,12,15,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 72 [13,13,14,13,14,18,12,14,11,13,12,14,11,14,16,12,12,14,14,11,13,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 96 [17,15,14,14,14,13,13,14,12,14,13,14,12,15,14,14,12,14,14,13,14,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 120 [13,11,14,12,14,11,14,15,13,14,14,16,11,13,13,15,11,14,15,14,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 144 [15,15,14,14,16,12,17,14,12,12,14,13,14,12,14,16,12,13,11,14,12,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 168 [14,12,14,14,13,11,12,14,17,11,15,14,13,15,15,15,14,12,14,13,15,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 192 [14,13,12,15,14,13,13,16,13,12,13,11,13,12,13,11,13,15,13,14,14,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 216 [14,16,11,14,14,14,12,13,14,14,13,14,14,15,17,12,15,15,13,12,14,14,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 240 [15,13,12,14,11,14,12,13,11,17,14,13,14,13,14,11,13,16,15,11,14,15,14,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 264 [12,13,15,13,14,14,14,15,12,15,16,15,12,12,17,14,14,16,14,12,13,11,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 166 288 [13,11,16,14,13,13,14,14,11,14,15,13,11,15,14,15,12,15,17,18,12,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 166 312 [15,12,13,15,14,12,13,13,14,14,14,13,12,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 7) (M := 26880) (x := 167) (u := 163) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 0 [14,12,14,15,14,16,14,11,14,13,14,11,13,15,14,15,14,12,11,13,13,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 48
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 24 [14,14,16,13,12,14,13,16,12,14,14,14,14,14,13,12,13,14,14,14,14,14,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 72
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 48 [11,12,16,12,11,13,15,15,14,13,12,11,15,13,12,11,15,14,15,14,13,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 96
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 72 [13,12,13,15,15,15,15,14,14,13,12,13,13,15,14,14,14,11,13,12,14,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h96 : y < 120
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 96 [14,14,15,12,11,13,14,12,11,15,13,15,14,13,12,13,13,13,12,15,16,17,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 120 [13,13,12,14,15,13,14,15,14,15,11,13,14,14,11,14,14,15,15,17,12,11,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 159
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 167 144 [12,11,15,15,13,14,13,12,16,13,13,12,14,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 7) (x := 167) (y := 159) (n := 13) gsOK [⟨1343,1343,4,-4,0,-2,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 167 160 [13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 7) (x := 167) (y := 163) (n := 13) gsOK [⟨1359,1351,4,0,2,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 7 167 164 [12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 7) (x := 167) (y := 167) (n := 14) gsOK [⟨1343,1359,4,4,0,2,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 192
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 168 [14,17,14,11,13,13,16,11,13,14,14,15,16,12,11,13,17,12,11,17,15,15,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h192 : y < 216
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 192 [12,13,13,13,12,15,14,15,14,13,15,13,12,13,14,14,14,18,15,15,11,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h216 : y < 240
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 216 [11,14,13,16,14,15,12,11,13,14,12,11,16,14,13,15,15,12,13,12,14,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 240 [14,16,14,14,12,13,13,14,15,15,15,16,14,11,14,13,15,11,13,13,15,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h264 : y < 288
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 264 [11,13,15,12,11,14,14,15,16,13,12,12,15,12,12,15,15,13,14,14,14,14,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 312
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 7 167 288 [13,13,14,14,14,14,11,15,13,13,11,13,16,13,14,13,12,11,13,13,12,11,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 327
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 7 167 312 [14,15,14,12,14,14,13,12,14,15,13,15,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45.Box
