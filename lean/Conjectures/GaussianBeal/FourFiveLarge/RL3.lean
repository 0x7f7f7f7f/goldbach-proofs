import Conjectures.GaussianBeal.FourFiveLarge.Gates

namespace G45Large.Box


def rowsL3 : List (Nat × Nat × Nat) := [(17,66,157),(17,66,158),(17,66,159),(17,66,160),(17,66,161),(17,66,162),(17,66,163),(17,66,164),(17,66,165),(17,66,166),(17,66,167),(17,66,168),(17,66,169),(17,66,170),(17,66,171),(19,42,157),(19,42,158),(19,42,159),(19,42,160),(19,42,161),(19,42,162),(19,42,163),(19,42,164),(19,42,165),(19,42,166),(19,42,167),(19,42,168),(19,42,169)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKL3 : ∀ t ∈ rowsL3, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 17) (M := 66) (x := 157) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 169
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 17 157 158 [12,15,13,11,17,19,18,12,13,16,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 158) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 170
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 17 158 157 [14,15,13,17,12,16,13,15,11,18,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 159) (u := 7) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h156 : y < 159
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 159 156 [14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 17) (x := 159) (y := 159) (n := 16) gsOK [⟨1607,1607,-4,-4,-64,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 159 160 [13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 17) (x := 159) (y := 163) (n := 13) gsOK [⟨1351,1351,-4,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 159 164 [12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 17) (x := 159) (y := 167) (n := 15) gsOK [⟨1607,1095,-4,4,-64,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 171
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 159 168 [15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 160) (u := 7) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h156 : y < 171
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 17 160 156 [14,14,14,14,12,14,14,17,14,14,11,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 161) (u := 7) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h156 : y < 171
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 17 161 156 [11,15,15,14,14,13,15,13,15,13,13,14,16,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 162) (u := 8) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h155 : y < 163
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 17 162 155 [16,13,15,14,14,11,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 172
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 17 162 164 [14,11,12,13,13,16,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 163) (u := 8) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h155 : y < 162
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 17 163 155 [12,15,11,12,13,13,13] = true by decide +kernel)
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
    by_cases h165 : y < 172
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 17 163 165 [14,14,14,12,11,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 164) (u := 8) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h155 : y < 163
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 17 164 155 [15,13,13,13,13,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 172
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 17 164 164 [13,12,11,14,14,14,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 165) (u := 7) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h156 : y < 171
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 17 165 156 [12,15,15,14,15,13,14,13,14,13,15,13,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 166) (u := 7) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h156 : y < 171
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 17 166 156 [14,14,15,13,11,13,16,15,15,14,12,13,15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 167) (u := 7) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h156 : y < 159
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 167 156 [15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 17) (x := 167) (y := 159) (n := 14) gsOK [⟨1095,1607,4,-4,-64,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 167 160 [13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 17) (x := 167) (y := 163) (n := 17) gsOK [⟨1479,1351,4,0,32,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 167 164 [11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 17) (x := 167) (y := 167) (n := 14) gsOK [⟨1095,1095,4,4,-64,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 171
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 167 168 [14,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 168) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 170
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 17 168 157 [14,14,12,16,11,13,12,14,12,15,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 169) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 169
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 17 169 158 [13,14,14,12,15,14,16,11,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 170) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 17 170 159 [14,14,14,14,15,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 171) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 17 171 162 [12,19,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 157) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 166
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 19 157 161 [11,13,15,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 158) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 19 158 159 [15,15,12,13,13,14,12,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 159) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 159
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 19 159 158 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 19) (x := 159) (y := 159) (n := 15) gsOK [⟨1863,1863,-4,-4,-128,0,1,0⟩,⟨839,1863,-4,-4,0,-128,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 19 159 160 [14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 19) (x := 159) (y := 163) (n := 13) gsOK [⟨1351,1351,-4,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 19 159 164 [13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 19) (x := 159) (y := 167) (n := 15) gsOK [⟨1863,839,-4,4,-128,0,1,0⟩,⟨839,839,-4,4,0,128,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 169
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 19 159 168 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 160) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 169
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 19 160 158 [11,14,12,14,13,13,13,13,11,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 161) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 170
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 19 161 157 [18,14,12,14,16,12,15,11,15,13,11,13,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 162) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 163
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 19 162 157 [14,12,13,13,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 170
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 19 162 164 [15,11,14,13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 163) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 162
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 19 163 157 [14,14,13,14,13] = true by decide +kernel)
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
    by_cases h165 : y < 170
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 19 163 165 [13,13,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 164) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 163
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 19 164 157 [13,14,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 170
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 19 164 164 [14,12,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 165) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 170
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 19 165 157 [13,16,11,13,16,11,13,12,15,13,12,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 166) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 169
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 19 166 158 [12,15,11,14,14,13,14,14,12,16,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 167) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 159
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 19 167 158 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 19) (x := 167) (y := 159) (n := 15) gsOK [⟨1863,1863,4,-4,0,128,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 167
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 19 167 160 [14,14,13,15,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 19) (x := 167) (y := 167) (n := 15) gsOK [⟨1863,839,4,4,0,-128,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 169
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 19 167 168 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 168) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 19 168 159 [14,14,15,14,14,13,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 19) (M := 42) (x := 169) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 166
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 19 169 161 [12,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45Large.Box
