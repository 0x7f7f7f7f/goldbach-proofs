import Conjectures.GaussianBeal.FourFiveLarge.Gates

namespace G45Large.Box


def rowsL2 : List (Nat × Nat × Nat) := [(13,242,153),(13,242,154),(13,242,155),(13,242,156),(13,242,157),(13,242,158),(13,242,159),(13,242,160),(13,242,161),(13,242,162),(13,242,163),(13,242,164),(13,242,165),(13,242,166),(13,242,167),(13,242,168),(13,242,169),(13,242,170),(13,242,171),(13,242,172),(13,242,173),(13,242,174),(13,242,175),(13,242,176),(13,242,177),(13,242,178),(17,66,155),(17,66,156)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKL2 : ∀ t ∈ rowsL2, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 13) (M := 242) (x := 153) (u := 11) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h152 : y < 175
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 13 153 152 [12,13,14,13,14,14,13,12,14,13,14,14,14,13,14,11,14,13,14,13,14,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 154) (u := 12) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 154 151 [13,11,14,12,14,17,16,15,15,14,17,16,15,15,17,14,16,15,15,18,14,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 176
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 13 154 175 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 155) (u := 13) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 155 150 [14,11,14,13,11,12,13,14,14,13,13,11,16,15,16,12,13,14,14,13,13,12,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 177
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 13 155 174 [13,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 156) (u := 13) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 156 150 [13,14,14,11,12,14,12,14,14,14,11,15,13,11,13,15,12,13,14,13,11,13,12,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 177
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 13 156 174 [14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 157) (u := 14) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 157 149 [14,19,14,13,13,12,13,16,12,12,18,13,15,11,14,12,16,13,17,12,11,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 178
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 13 157 173 [14,13,14,19,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 158) (u := 14) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 158 149 [14,14,12,15,13,15,12,13,12,15,12,14,14,14,14,13,14,14,12,15,12,14,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 178
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 13 158 173 [13,15,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 159) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 159
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 13 159 148 [16,11,15,14,15,15,15,17,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 13) (x := 159) (y := 159) (n := 14) gsOK [⟨1287,1287,-4,-4,16,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 13 159 160 [14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 13) (x := 159) (y := 163) (n := 14) gsOK [⟨1351,1351,-4,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 13 159 164 [15,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 13) (x := 159) (y := 167) (n := 14) gsOK [⟨1287,1415,-4,4,16,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 179
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 13 159 168 [13,16,12,17,16,15,15,14,15,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 160) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 160 148 [11,13,14,16,13,14,14,11,14,13,11,13,14,12,16,17,15,11,14,13,12,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 179
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 13 160 172 [14,14,14,15,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 161) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 161 148 [15,15,13,14,12,13,14,14,14,11,13,12,14,13,12,13,11,14,13,11,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 179
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 13 161 172 [14,13,11,14,13,15,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 162) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 163
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 13 162 148 [15,15,12,15,14,12,14,14,14,14,14,13,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 179
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 13 162 164 [13,14,11,14,13,13,14,14,13,11,14,16,11,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 163) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 162
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 13 163 148 [16,13,15,11,13,13,14,12,13,14,14,14,15,14] = true by decide +kernel)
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
    by_cases h165 : y < 179
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 13 163 165 [14,15,14,13,13,14,12,14,13,14,11,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 164) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 163
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 13 164 148 [14,13,11,13,15,11,15,14,14,15,13,13,11,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 179
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 13 164 164 [12,13,12,14,14,15,13,14,15,12,16,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 165) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 165 148 [13,13,12,14,11,13,14,14,15,12,14,11,14,14,11,12,12,14,14,12,14,11,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 179
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 13 165 172 [14,13,12,14,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 166) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 172
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 166 148 [12,14,15,13,15,14,14,12,14,12,12,12,14,11,16,15,15,12,14,12,11,12,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h172 : y < 179
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 13 166 172 [13,14,15,14,15,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 167) (u := 15) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h148 : y < 159
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 13 167 148 [15,12,12,15,13,12,16,14,12,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 13) (x := 167) (y := 159) (n := 14) gsOK [⟨1415,1287,4,-4,16,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 167
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 13 167 160 [13,14,12,15,12,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 13) (x := 167) (y := 167) (n := 14) gsOK [⟨1415,1415,4,4,16,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 179
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 13 167 168 [12,14,11,14,15,12,13,15,12,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 168) (u := 14) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 168 149 [13,15,14,15,13,13,11,14,13,16,13,15,13,16,15,15,14,16,13,15,13,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 178
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 13 168 173 [14,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 169) (u := 14) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 169 149 [13,15,15,15,12,11,16,13,11,12,16,13,15,12,14,11,15,13,15,12,12,13,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 178
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 13 169 173 [12,15,15,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 170) (u := 13) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 170 150 [14,13,13,12,12,15,11,14,14,13,12,13,14,11,13,14,11,13,14,13,12,15,12,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 177
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 13 170 174 [13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 171) (u := 13) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 171 150 [13,12,15,13,12,13,15,14,15,14,14,12,15,13,15,11,14,13,15,13,15,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 177
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 13 171 174 [15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 172) (u := 12) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h151 : y < 175
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 13 172 151 [14,12,14,13,15,15,14,14,13,13,16,14,14,14,15,14,14,13,13,16,15,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h175 : y < 176
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 13 172 175 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 173) (u := 11) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h152 : y < 175
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 13 173 152 [11,14,14,13,14,15,14,11,17,13,14,12,14,13,17,12,13,15,14,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 174) (u := 11) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h152 : y < 175
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 13 174 152 [13,14,15,14,13,14,11,13,14,11,13,15,13,12,14,14,11,13,13,13,16,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 175) (u := 9) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h154 : y < 173
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 13 175 154 [13,13,12,14,14,12,11,15,17,15,18,16,12,11,14,13,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 176) (u := 8) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h155 : y < 172
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 13 176 155 [14,13,12,14,14,15,14,12,13,12,13,15,14,14,11,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 177) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 170
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 13 177 157 [14,13,14,13,13,13,13,13,14,14,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 178) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 13 178 159 [14,15,14,15,11,15,13,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 155) (u := 1) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 17 155 162 [11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 17) (x := 155) (y := 163) (n := 15) gsOK [⟨327,1351,-8,0,128,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 165
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 17 155 164 [12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 17) (M := 66) (x := 156) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 17 156 159 [13,12,13,14,13,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45Large.Box
