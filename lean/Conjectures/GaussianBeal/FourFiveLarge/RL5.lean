import Conjectures.GaussianBeal.FourFiveLarge.Gates

namespace G45Large.Box


def rowsL5 : List (Nat × Nat × Nat) := [(41,5,161),(41,5,162),(41,5,163),(41,5,164),(41,5,165),(43,5,161),(43,5,162),(43,5,163),(43,5,164),(43,5,165),(47,4,161),(47,4,162),(47,4,163),(47,4,164),(47,4,165),(53,3,162),(53,3,163),(53,3,164),(59,3,162),(59,3,163),(59,3,164),(61,3,162),(61,3,163),(61,3,164),(67,2,162),(67,2,163),(67,2,164),(71,2,162)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKL5 : ∀ t ∈ rowsL5, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 41) (M := 5) (x := 161) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 41 161 162 [15,17,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 41) (M := 5) (x := 162) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 163
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 41 162 161 [14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 166
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 41 162 164 [13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 41) (M := 5) (x := 163) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 162
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 41 163 161 [12] = true by decide +kernel)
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
        (show chkR gs 41 163 165 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 41) (M := 5) (x := 164) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 162
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 41 164 161 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_of_flags (r := 41) (x := 164) (y := 162) (n := 14) gsOK [⟨1351,1335,1,-1,8,-8,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_of_flags (r := 41) (x := 164) (y := 164) (n := 13) gsOK [⟨1351,1367,1,1,8,8,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h165 : y < 166
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 41 164 165 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 41) (M := 5) (x := 165) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 41 165 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 41) (x := 165) (y := 163) (n := 17) gsOK [⟨1607,1351,2,0,128,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 41 165 164 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 43) (M := 5) (x := 161) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 43 161 162 [14,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 43) (M := 5) (x := 162) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 163
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 43 162 161 [11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 166
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 43 162 164 [12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 43) (M := 5) (x := 163) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 162
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 43 163 161 [15] = true by decide +kernel)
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
        (show chkR gs 43 163 165 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 43) (M := 5) (x := 164) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 163
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 43 164 161 [12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 166
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 43 164 164 [12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 43) (M := 5) (x := 165) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 165
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 43 165 162 [14,17,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 47) (M := 4) (x := 161) (u := 0) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h163 : y < 164
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 47 161 163 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 47) (M := 4) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 47 162 162 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 47 162 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 47) (M := 4) (x := 163) (u := 2) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h161 : y < 162
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 47 163 161 [15] = true by decide +kernel)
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
        (show chkR gs 47 163 165 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 47) (M := 4) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 47 164 162 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 47 164 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 47) (M := 4) (x := 165) (u := 0) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h163 : y < 164
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 47 165 163 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 53) (M := 3) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 53 162 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 53 162 164 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 53) (M := 3) (x := 163) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_lo (by decide)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_lo (by decide)
    exfalso
    omega
  · refine row_of (r := 53) (M := 3) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 53 164 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 53 164 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 59) (M := 3) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 59 162 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 59 162 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 59) (M := 3) (x := 163) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_lo (by decide)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_lo (by decide)
    exfalso
    omega
  · refine row_of (r := 59) (M := 3) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 59 164 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 59 164 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 61) (M := 3) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 61 162 162 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 61 162 164 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 61) (M := 3) (x := 163) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_lo (by decide)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_lo (by decide)
    exfalso
    omega
  · refine row_of (r := 61) (M := 3) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_of_flags (r := 61) (x := 164) (y := 162) (n := 12) gsOK [⟨1351,1415,1,-1,-32,32,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_of_flags (r := 61) (x := 164) (y := 164) (n := 12) gsOK [⟨1351,1287,1,1,-32,-32,1,0⟩] (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · refine row_of (r := 67) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 67 162 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 67 162 164 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 67) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_lo (by decide)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_lo (by decide)
    exfalso
    omega
  · refine row_of (r := 67) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 67 164 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 67 164 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 71) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 71 162 162 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 71 162 164 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45Large.Box
