import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList25 : List (Nat × Nat) := [(29, 5), (31, 1), (31, 2), (31, 3), (31, 4), (37, 1), (37, 2), (37, 3), (41, 1), (41, 2), (41, 3), (43, 1), (43, 2), (43, 3), (47, 1), (47, 2), (53, 1), (53, 2)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK25 : ∀ t ∈ rowList25, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 5 at hy
    change 2 ≤ 5*5+y*y at hL
    change 5*5+y*y ≤ 26 at hU
    change Good 29 5 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 29 gs 5 0 [19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 2 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 21 at hU
    change Good 31 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 31 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 21 at hU
    change Good 31 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 31 gs 2 0 [17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 21 at hU
    change Good 31 3 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 31 gs 3 0 [19, 15, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 21 at hU
    change Good 31 4 y
    by_cases h0 : y < 3
    · exact chkR_good' (L := 3) gsOK
        (show chkR 31 gs 4 0 [15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 3 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 13 at hU
    change Good 37 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 37 gs 1 1 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 13 at hU
    change Good 37 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 37 gs 2 0 [15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1095, 1351, -64, 64), (1351, 1351, 0, 0), (1351, 1607, 64, 64)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 13 at hU
    change Good 37 3 y
    by_cases h0 : y < 3
    · exact chkR_good' (L := 3) gsOK
        (show chkR 37 gs 3 0 [23, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 3 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 10 at hU
    change Good 41 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 41 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 10 at hU
    change Good 41 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 41 gs 2 0 [14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 10 at hU
    change Good 41 3 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 41 gs 3 0 [18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 2 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 9 at hU
    change Good 43 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · obtain rfl : y = 1 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1343, -4, -4), (1343, 1351, -4, 4)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 9 at hU
    change Good 43 2 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1415, 1351, 32, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 2
    · obtain rfl : y = 1 := by omega
      exact good_of_flags (n := 28) gsOK [(1307, 1234, -41, -38)]
        (by decide +kernel) (by decide +kernel)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 9 at hU
    change Good 43 3 y
    by_cases h0 : y < 1
    · exact chkR_good' (L := 1) gsOK
        (show chkR 43 gs 3 0 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 1 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 7 at hU
    change Good 47 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 47 gs 1 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 7 at hU
    change Good 47 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 47 gs 2 0 [17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 2 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 5 at hU
    change Good 53 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 53 gs 1 1 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 5 at hU
    change Good 53 2 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1479, 1223, 64, -64), (1479, 1479, 64, 64)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 53 gs 2 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 2 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
