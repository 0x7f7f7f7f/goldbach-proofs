import Conjectures.GaussianBeal.FourFiveLarge.Gates

namespace G45Large.Box


def rowsL1 : List (Nat × Nat × Nat) := [(11,658,166),(11,658,167),(11,658,168),(11,658,169),(11,658,170),(11,658,171),(11,658,172),(11,658,173),(11,658,174),(11,658,175),(11,658,176),(11,658,177),(11,658,178),(11,658,179),(11,658,180),(11,658,181),(11,658,182),(11,658,183),(11,658,184),(11,658,185),(11,658,186),(11,658,187),(11,658,188),(13,242,148),(13,242,149),(13,242,150),(13,242,151),(13,242,152)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOKL1 : ∀ t ∈ rowsL1, RowGood t := by
  refine consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| consRow ?_ <| combineRows0
  · refine row_of (r := 11) (M := 658) (x := 166) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 166 138 [13,13,15,14,12,11,14,15,13,14,12,15,14,13,13,13,14,11,15,13,16,13,14,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 166 162 [14,17,14,12,13,13,15,13,15,12,13,13,14,14,13,15,11,13,13,15,13,12,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 189
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 166 186 [15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 167) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 159
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 167 138 [13,12,15,14,13,16,14,15,11,13,12,15,15,13,11,14,15,13,12,13,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h159 : y < 160
    · obtain rfl : y = 159 := by omega
      exact good_of_flags (r := 11) (x := 167) (y := 159) (n := 14) gsOK [⟨1383,1383,4,-4,0,8,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h160 : y < 167
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 11 167 160 [13,14,12,19,11,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 168
    · obtain rfl : y = 167 := by omega
      exact good_of_flags (r := 11) (x := 167) (y := 167) (n := 14) gsOK [⟨1383,1319,4,4,0,-8,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h168 : y < 189
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 167 168 [14,14,11,14,15,14,12,14,15,16,12,13,12,15,14,15,13,13,16,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 168) (u := 25) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h138 : y < 162
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 168 138 [11,16,13,14,13,12,14,12,15,12,13,12,15,13,14,12,13,11,13,13,16,14,15,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h162 : y < 186
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 168 162 [14,13,14,12,15,13,16,14,13,12,14,11,14,14,15,12,13,11,16,12,13,12,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h186 : y < 189
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 168 186 [14,15,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 169) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 169 139 [13,14,11,14,14,12,13,14,11,13,14,15,16,13,13,15,13,12,15,15,13,13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 169 163 [17,11,14,13,14,16,15,11,13,16,14,13,15,15,14,13,12,13,13,11,14,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 169 187 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 170) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 170 139 [13,14,13,14,14,12,18,15,12,14,14,11,13,14,12,13,14,11,13,14,14,14,16,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 170 163 [15,13,15,14,14,14,13,12,13,13,11,14,14,12,14,13,11,15,17,12,13,14,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 170 187 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 171) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 171 139 [14,14,11,14,13,12,13,14,11,13,13,14,14,14,13,14,14,14,13,14,11,14,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 171 163 [17,15,11,14,12,14,13,13,14,13,13,14,13,14,14,13,12,14,14,11,13,13,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 171 187 [13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 172) (u := 24) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h139 : y < 163
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 172 139 [13,15,13,13,15,14,15,14,14,14,15,11,16,12,15,16,15,11,14,12,14,13,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 187
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 172 163 [16,13,15,14,14,11,14,12,15,15,15,11,15,12,15,14,14,13,15,14,15,13,13,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h187 : y < 188
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 11 172 187 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 173) (u := 23) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 173 140 [13,17,11,12,14,15,13,14,14,12,14,12,15,14,14,13,13,13,14,11,13,12,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 187
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 11 173 164 [14,11,14,12,13,13,14,14,13,14,16,12,14,11,14,14,14,15,13,11,12,18,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 174) (u := 23) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h140 : y < 164
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 174 140 [12,14,13,14,16,11,15,14,13,14,13,11,12,15,13,18,12,16,12,13,13,13,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h164 : y < 187
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 11 174 164 [14,14,14,13,11,15,12,17,14,16,11,12,13,14,14,14,15,12,15,13,14,13,11] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 175) (u := 22) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 175 141 [13,11,12,15,15,13,15,14,12,13,16,13,13,11,14,13,14,12,14,11,16,13,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 186
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 175 165 [16,12,13,12,14,14,14,12,14,14,15,13,11,14,15,13,15,15,11,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 176) (u := 22) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h141 : y < 165
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 176 141 [14,14,13,12,11,14,14,13,13,14,11,16,14,14,14,15,12,13,12,14,15,14,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h165 : y < 186
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 11 176 165 [16,14,12,14,11,15,14,13,14,15,12,14,13,14,13,13,12,12,13,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 177) (u := 21) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h142 : y < 166
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 177 142 [16,13,15,14,13,14,12,14,12,15,13,15,11,15,16,16,12,16,11,13,15,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h166 : y < 185
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 11 177 166 [12,15,12,15,15,15,11,15,13,15,12,13,11,14,14,14,16,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 178) (u := 20) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h143 : y < 167
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 178 143 [14,17,12,11,14,13,14,16,15,15,16,14,13,15,12,14,14,14,12,15,11,15,12,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h167 : y < 184
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 11 178 167 [14,14,11,15,13,14,15,16,15,15,13,14,13,12,11,18,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 179) (u := 20) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h143 : y < 163
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 11 179 143 [15,14,13,18,15,12,11,14,14,12,15,12,11,14,14,17,13,14,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h163 : y < 164
    · obtain rfl : y = 163 := by omega
      exact good_of_flags (r := 11) (x := 179) (y := 163) (n := 14) gsOK [⟨1351,1351,16,0,0,0,1,0⟩] (by decide +kernel) (by decide +kernel)
    by_cases h164 : y < 184
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 11 179 164 [14,16,14,14,17,14,13,12,11,15,12,13,14,12,11,15,17,13,14,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 180) (u := 19) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h144 : y < 168
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 180 144 [13,12,11,14,13,12,13,15,13,13,13,15,15,14,11,16,13,16,12,13,11,15,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 183
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 11 180 168 [12,14,16,16,14,14,14,15,13,12,14,14,12,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 181) (u := 18) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h145 : y < 169
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 181 145 [14,14,15,15,11,13,13,14,12,16,11,14,15,14,12,16,17,14,14,14,18,15,11,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h169 : y < 182
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 11 181 169 [15,13,12,15,11,14,13,13,12,15,15,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 182) (u := 17) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h146 : y < 170
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 182 146 [13,13,14,15,12,15,15,14,13,14,13,16,11,13,14,16,12,15,11,15,13,13,12,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h170 : y < 181
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 11 182 170 [13,14,13,13,16,15,11,15,14,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 183) (u := 16) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h147 : y < 171
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 183 147 [15,13,13,11,14,13,12,13,16,14,15,14,12,15,13,14,12,14,14,16,11,14,15,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h171 : y < 180
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 11 183 171 [15,13,11,13,14,12,13,14,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 184) (u := 14) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h149 : y < 173
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 184 149 [14,12,15,16,11,13,14,15,13,13,11,14,13,14,13,14,14,14,12,13,13,16,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h173 : y < 178
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 11 184 173 [12,16,15,11,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 185) (u := 13) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h150 : y < 174
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 11 185 150 [11,14,13,14,13,14,14,15,12,13,14,13,11,13,12,14,14,13,11,15,13,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h174 : y < 177
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 11 185 174 [13,14,12] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 186) (u := 11) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h152 : y < 175
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 11 186 152 [14,11,14,12,15,15,13,11,15,13,15,13,15,14,15,12,13,15,15,11,14,12,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 187) (u := 9) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h154 : y < 173
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 11 187 154 [13,13,13,14,12,16,14,15,11,14,12,15,14,15,11,14,14,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 11) (M := 658) (x := 188) (u := 5) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h158 : y < 169
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 11 188 158 [14,13,18,14,13,17,13,14,17,14,13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 148) (u := 4) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h159 : y < 168
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 13 148 159 [14,16,17,15,11,15,17,15,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 149) (u := 6) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h157 : y < 170
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 13 149 157 [14,14,16,14,14,14,13,14,13,13,15,13,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 150) (u := 8) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h155 : y < 172
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 13 150 155 [15,15,11,15,14,13,15,15,17,15,15,14,14,15,12,16,15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 151) (u := 9) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h154 : y < 173
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 13 151 154 [13,13,11,16,17,11,12,14,17,15,17,13,11,12,18,15,12,14,14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · refine row_of (r := 13) (M := 242) (x := 152) (u := 11) (by decide) (by decide) ?_
    intro y hy hy'
    by_cases h152 : y < 175
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 13 152 152 [15,14,14,14,12,17,11,14,14,12,13,13,14,11,14,13,11,17,12,14,13,13,16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end G45Large.Box
