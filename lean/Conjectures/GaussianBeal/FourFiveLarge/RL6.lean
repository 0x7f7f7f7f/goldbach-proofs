import Conjectures.GaussianBeal.FourFiveLarge.Gates

namespace G45Large.Box


def rowsL6 : List (Nat × Nat × Nat) := [(71,2,163),(71,2,164),(73,2,162),(73,2,163),(73,2,164),(79,2,162),(79,2,163),(79,2,164),(83,2,162),(83,2,163),(83,2,164),(89,2,162),(89,2,163),(89,2,164),(97,2,162),(97,2,163),(97,2,164),(101,2,162),(101,2,163),(101,2,164)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKL6 : ∀ t ∈ rowsL6, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 71) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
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
  · refine row_of (r := 71) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 71 164 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 71 164 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 73) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 73 162 162 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 73 162 164 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 73) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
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
  · refine row_of (r := 73) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 73 164 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 73 164 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 79) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 79 162 162 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 79 162 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 79) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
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
  · refine row_of (r := 79) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 79 164 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 79 164 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 83) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 83 162 162 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 83 162 164 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 83) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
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
  · refine row_of (r := 83) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 83 164 162 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 83 164 164 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 89) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 89 162 162 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 89 162 164 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 89) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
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
  · refine row_of (r := 89) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 89 164 162 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 89 164 164 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 97) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 97 162 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 97 162 164 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 97) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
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
  · refine row_of (r := 97) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 97 164 162 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 97 164 164 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 101) (M := 2) (x := 162) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 101 162 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 101 162 164 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 101) (M := 2) (x := 163) (u := 1) (by decide) (by decide) ?_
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
  · refine row_of (r := 101) (M := 2) (x := 164) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · obtain rfl : y = 162 := by omega
      exact good_of_flags (r := 101) (x := 164) (y := 162) (n := 14) gsOK [⟨1351,2375,1,-1,-512,512,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 165
    · obtain rfl : y = 164 := by omega
      exact good_of_flags (r := 101) (x := 164) (y := 164) (n := 13) gsOK [⟨1351,327,1,1,-512,-512,1,0⟩] (by decide +kernel) (by decide +kernel)
    exfalso
    omega

end G45Large.Box
