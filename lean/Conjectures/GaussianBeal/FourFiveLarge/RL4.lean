import Conjectures.GaussianBeal.FourFiveLarge.Gates

namespace G45Large.Box


def rowsL4 : List (Nat × Nat × Nat) := [(23,22,159),(23,22,160),(23,22,161),(23,22,162),(23,22,163),(23,22,164),(23,22,165),(23,22,166),(23,22,167),(29,11,160),(29,11,161),(29,11,162),(29,11,163),(29,11,164),(29,11,165),(29,11,166),(31,10,160),(31,10,161),(31,10,162),(31,10,163),(31,10,164),(31,10,165),(31,10,166),(37,6,161),(37,6,162),(37,6,163),(37,6,164),(37,6,165)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKL4 : ∀ t ∈ rowsL4, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 23) (M := 22) (x := 159) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 163
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 23 159 161 [11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 23) (x := 159) (y := 163) (n := 13) gsOK [⟨1351,1351,-4,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 166
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 23 159 164 [14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 160) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 167
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 23 160 160 [14,15,11,14,12,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 161) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 23 161 159 [13,11,14,16,19,15,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 162) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 163
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 23 162 159 [14,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 168
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 23 162 164 [13,12,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 163) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 162
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 23 163 159 [13,14,13] = true by decide +kernel)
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
    by_cases h165 : y < 168
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 23 163 165 [13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 164) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 163
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 23 164 159 [12,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 168
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 23 164 164 [15,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 165) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 23 165 159 [15,12,15,14,13,14,16,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 166) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 167
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 23 166 160 [16,16,12,15,11,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 23) (M := 22) (x := 167) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 166
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 23 167 161 [12,16,15,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 29) (M := 11) (x := 160) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 29 160 162 [14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 29) (M := 11) (x := 161) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 166
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 29 161 161 [14,11,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 29) (M := 11) (x := 162) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 29 162 160 [15,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 29 162 164 [15,12,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 29) (M := 11) (x := 163) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 162
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 29 163 160 [16,14] = true by decide +kernel)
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
    by_cases h165 : y < 167
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 29 163 165 [13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 29) (M := 11) (x := 164) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 29 164 160 [14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 29 164 164 [14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 29) (M := 11) (x := 165) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 166
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 29 165 161 [14,12,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 29) (M := 11) (x := 166) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 29 166 162 [14,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 31) (M := 10) (x := 160) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 31 160 162 [15,23,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 31) (M := 10) (x := 161) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 163
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 31 161 161 [12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 31) (x := 161) (y := 163) (n := 13) gsOK [⟨1287,1351,-2,0,32,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 166
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 31 161 164 [14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 31) (M := 10) (x := 162) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 31 162 160 [11,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 31 162 164 [13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 31) (M := 10) (x := 163) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 162
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 31 163 160 [13,13] = true by decide +kernel)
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
    by_cases h165 : y < 167
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 31 163 165 [13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 31) (M := 10) (x := 164) (u := 3) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 31 164 160 [11,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 31 164 164 [13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 31) (M := 10) (x := 165) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 166
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 31 165 161 [14,15,15,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 31) (M := 10) (x := 166) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 31 166 162 [15,17,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 37) (M := 6) (x := 161) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 37 161 162 [14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 37) (M := 6) (x := 162) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 163
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 37 162 161 [12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 166
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 37 162 164 [13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 37) (M := 6) (x := 163) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 162
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 37 163 161 [15] = true by decide +kernel)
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
    by_cases h165 : y < 166
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 37 163 165 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 37) (M := 6) (x := 164) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 163
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 37 164 161 [11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 166
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 37 164 164 [15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 37) (M := 6) (x := 165) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 37 165 162 [15,17,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45Large.Box
