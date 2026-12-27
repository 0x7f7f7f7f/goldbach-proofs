import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList26 : List (Nat × Nat) := [(59, 1), (59, 2), (61, 1), (61, 2), (67, 1), (67, 2), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK26 : ∀ t ∈ rowList26, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 5 at hU
    change Good 59 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 59 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 5 at hU
    change Good 59 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 59 gs 2 0 [16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 2 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 4 at hU
    change Good 61 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 61 gs 1 1 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 4 at hU
    change Good 61 2 y
    by_cases h0 : y < 1
    · exact chkR_good' (L := 1) gsOK
        (show chkR 61 gs 2 0 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 1 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 4 at hU
    change Good 67 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 67 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 4 at hU
    change Good 67 2 y
    by_cases h0 : y < 1
    · exact chkR_good' (L := 1) gsOK
        (show chkR 67 gs 2 0 [20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 1 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 3 at hU
    change Good 71 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 71 gs 1 1 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 3 at hU
    change Good 73 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 73 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 3 at hU
    change Good 79 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 79 gs 1 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 3 at hU
    change Good 83 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 83 gs 1 1 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 89 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 89 gs 1 1 [23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 97 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 97 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 101 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 101 gs 1 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 103 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 103 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 107 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · obtain rfl : y = 1 := by omega
      exact good_of_flags (n := 28) gsOK [(1223, 1223, -128, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 109 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 109 gs 1 1 [19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 113 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 113 gs 1 1 [20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 127 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · obtain rfl : y = 1 := by omega
      exact good_of_flags (n := 28) gsOK [(1863, 1351, 256, -256), (1351, 1863, 256, 256)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega

end GCL
