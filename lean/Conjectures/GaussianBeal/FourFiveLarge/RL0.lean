import Conjectures.GaussianBeal.FourFiveLarge.Gates

namespace G45Large.Box


def rowsL0 : List (Nat × Nat × Nat) := [(11,658,138),(11,658,139),(11,658,140),(11,658,141),(11,658,142),(11,658,143),(11,658,144),(11,658,145),(11,658,146),(11,658,147),(11,658,148),(11,658,149),(11,658,150),(11,658,151),(11,658,152),(11,658,153),(11,658,154),(11,658,155),(11,658,156),(11,658,157),(11,658,158),(11,658,159),(11,658,160),(11,658,161),(11,658,162),(11,658,163),(11,658,164),(11,658,165)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKL0 : ∀ t ∈ rowsL0, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 11) (M := 658) (x := 138) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 169
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 11 138 158 [14,13,14,15,12,15,12,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 139) (u := 9) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h154 : y < 173
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 11 139 154 [13,14,14,14,11,13,13,14,12,17,11,14,14,13,12,14,14,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 140) (u := 11) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h152 : y < 175
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 11 140 152 [14,12,14,11,15,14,14,12,14,13,14,15,14,13,14,11,14,13,16,12,14,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 141) (u := 13) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 141 150 [12,15,14,14,12,13,13,13,11,14,12,14,12,15,11,14,12,13,12,14,14,14,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 177
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 141 174 [13,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 142) (u := 14) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 142 149 [13,11,15,16,12,12,15,14,16,14,12,16,14,15,13,15,13,15,11,13,15,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 178
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 11 142 173 [11,15,16,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 143) (u := 16) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 143 147 [13,16,14,12,13,14,11,13,13,14,13,17,11,15,13,13,13,13,13,15,12,17,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 180
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 11 143 171 [13,14,12,14,14,11,13,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 144) (u := 17) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 144 146 [14,15,13,13,11,13,14,15,13,14,13,15,12,14,17,18,11,17,12,17,17,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 181
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 11 144 170 [14,14,14,15,14,14,12,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 145) (u := 18) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 145 145 [13,15,14,15,12,15,13,14,11,15,12,14,14,14,11,15,14,15,13,15,13,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 182
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 11 145 169 [14,13,11,16,12,14,13,15,11,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 146) (u := 19) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 146 144 [16,11,12,14,14,13,13,14,14,15,15,14,14,13,12,15,13,14,11,18,12,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 183
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 11 146 168 [11,13,13,14,15,15,14,14,14,13,13,14,11,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 147) (u := 20) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h143 : y < 163
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 11 147 143 [14,16,16,13,15,11,12,14,15,14,13,11,12,15,17,12,12,16,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 11) (x := 147) (y := 163) (n := 12) gsOK [⟨839,1351,-16,0,32,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 184
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 11 147 164 [13,15,16,12,12,17,16,11,12,14,14,15,14,11,12,15,13,15,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 148) (u := 20) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 148 143 [14,14,11,12,16,12,14,13,13,13,14,13,15,14,11,17,14,15,14,14,11,14,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 184
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 11 148 167 [13,17,12,13,15,14,14,13,14,14,14,12,15,11,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 149) (u := 21) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 149 142 [14,15,14,14,15,14,11,13,12,14,15,14,11,13,14,15,13,14,12,15,14,15,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 185
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 11 149 166 [11,14,14,15,13,14,11,14,15,14,12,13,12,14,16,14,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 150) (u := 22) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 150 141 [13,13,15,14,12,14,13,13,13,15,12,14,13,13,12,15,11,16,13,13,14,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 186
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 150 165 [14,14,14,15,12,15,12,13,14,13,11,15,14,14,14,14,11,13,16,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 151) (u := 22) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 151 141 [19,12,11,13,13,14,13,13,11,14,13,14,15,12,14,13,14,12,13,12,15,13,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 186
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 151 165 [15,11,14,12,13,13,14,11,15,14,13,14,12,13,14,14,13,14,12,11,19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 152) (u := 23) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 152 140 [11,13,13,13,13,12,14,14,12,12,15,12,11,14,13,14,14,16,11,13,15,15,15,17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 187
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 11 152 164 [15,15,15,13,12,15,14,14,14,13,12,11,15,12,12,14,13,11,14,13,13,13,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 153) (u := 23) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 153 140 [15,13,12,11,13,14,13,14,14,11,14,13,14,12,17,13,15,14,14,12,15,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 187
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 11 153 164 [13,12,15,11,14,14,15,13,17,12,13,14,13,12,14,14,13,14,14,12,11,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 154) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 154 139 [15,15,15,13,14,14,17,13,14,12,14,12,15,11,14,14,14,12,13,11,15,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 154 163 [15,13,14,13,15,12,14,11,14,13,13,12,15,11,14,12,14,13,17,13,13,13,15,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 154 187 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 155) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 155 139 [14,14,12,14,13,11,14,14,12,13,15,16,14,14,13,13,13,14,13,14,12,16,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 155 163 [13,13,12,15,11,14,14,14,13,14,13,14,14,15,16,13,11,14,14,12,14,13,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 155 187 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 156) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 140
    · obtain rfl : y = 139 := by omega
      exact good_of_flags (r := 11) (x := 156) (y := 139) (n := 13) gsOK [⟨1351,1351,-7,-24,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 156 140 [15,14,14,12,14,14,17,11,14,14,12,13,13,11,13,13,12,13,13,15,14,13,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 187
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 11 156 164 [17,13,13,16,14,13,11,14,14,12,14,13,11,14,14,12,18,14,13,12,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · obtain rfl : y = 187 := by omega
      exact good_of_flags (r := 11) (x := 156) (y := 187) (n := 14) gsOK [⟨1351,1351,-7,24,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 157) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 157 139 [13,12,12,13,14,11,14,13,12,13,15,14,13,14,13,14,16,11,14,14,14,13,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 157 163 [19,12,14,13,14,14,14,12,15,13,14,14,13,14,15,14,11,13,13,12,14,14,11,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 157 187 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 158) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 158 138 [12,13,14,15,15,13,15,14,14,11,15,13,16,12,14,11,15,12,13,12,14,14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 158 162 [13,14,14,11,16,13,13,12,13,11,16,12,14,12,15,13,16,12,13,13,15,13,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 189
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 158 186 [13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 159) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 159
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 159 138 [14,11,14,16,14,14,17,14,12,13,12,15,13,14,12,15,17,15,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 11) (x := 159) (y := 159) (n := 14) gsOK [⟨1383,1383,-4,-4,-8,0,1,0⟩,⟨1319,1383,-4,-4,0,-8,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 163
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 159 160 [13,17,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 11) (x := 159) (y := 163) (n := 15) gsOK [⟨1351,1351,-4,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 167
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 159 164 [12,17,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 11) (x := 159) (y := 167) (n := 14) gsOK [⟨1383,1319,-4,4,-8,0,1,0⟩,⟨1319,1319,-4,4,0,8,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 189
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 159 168 [14,13,12,15,17,15,11,14,14,15,12,13,11,14,18,14,13,15,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 160) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 159
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 160 138 [12,13,14,14,11,12,17,14,12,14,11,15,15,13,13,13,14,12,14,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 11) (x := 160) (y := 159) (n := 15) gsOK [⟨1320,1368,-3,-4,1,-7,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 167
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 11 160 160 [17,12,16,13,15,11,18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 11) (x := 160) (y := 167) (n := 16) gsOK [⟨1320,1334,-3,4,1,7,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 189
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 160 168 [16,13,13,11,14,14,13,14,15,15,12,13,12,13,17,11,12,14,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 161) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 161 138 [13,11,14,14,13,13,13,15,12,13,14,14,13,11,12,14,14,13,12,11,14,17,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 161 162 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 11) (x := 161) (y := 163) (n := 21) gsOK [⟨1347,1351,-2,0,2,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 161 164 [13,14,13,18,14,12,12,14,13,14,11,12,14,13,13,14,11,16,14,13,13,14,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 189
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 161 188 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 162) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 162 138 [14,16,14,13,11,12,13,13,14,14,11,14,14,13,12,15,14,15,13,13,14,13,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 162 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 162 164 [13,14,11,14,14,14,13,15,14,15,12,14,14,14,12,14,13,14,14,11,12,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 189
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 162 188 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 163) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 159
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 163 138 [13,15,15,13,16,12,17,14,14,16,14,13,15,11,13,16,14,13,13,11,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 11) (x := 163) (y := 159) (n := 12) gsOK [⟨1335,1335,0,-4,4,-4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 162
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 11 163 160 [14,13] = true by decide +kernel)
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
        (show chkR gs 11 163 165 [14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 11) (x := 163) (y := 167) (n := 12) gsOK [⟨1335,1367,0,4,4,4,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 189
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 163 168 [15,11,13,14,14,16,13,11,15,13,14,15,13,14,17,12,15,14,15,16,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 164) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 164 138 [13,13,14,14,12,11,13,14,14,13,12,15,15,13,12,14,13,15,13,13,14,16,11,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 163
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 164 162 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_lo (by decide)
    by_cases h164 : y < 188
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 164 164 [13,15,11,16,13,14,14,15,14,14,12,13,16,16,11,14,14,14,13,12,11,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 189
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 164 188 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 165) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 165 138 [13,12,15,15,14,13,14,14,11,13,15,15,14,12,11,16,13,15,14,12,15,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 165 162 [14,19,13,14,14,13,15,11,13,15,14,16,12,11,13,16,15,13,12,13,14,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 189
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 165 186 [15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45Large.Box
