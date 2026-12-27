import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList22 : List (Nat × Nat) := [(13, 31), (13, 32), (13, 33), (13, 34), (13, 35), (13, 36), (13, 37), (13, 38), (17, 1), (17, 2), (17, 3)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK22 : ∀ t ∈ rowList22, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 31 at hy
    change 2 ≤ 31*31+y*y at hL
    change 31*31+y*y ≤ 1487 at hU
    change Good 13 31 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 31 0 [17, 15, 16, 15, 17, 17, 15, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 23
    · exact chkR_good' (L := 11) gsOK
        (show chkR 13 gs 31 12 [19, 16, 16, 14, 17, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 23 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 32 at hy
    change 2 ≤ 32*32+y*y at hL
    change 32*32+y*y ≤ 1487 at hU
    change Good 13 32 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 32 0 [19, 19, 16, 15, 16, 16, 19, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 22
    · exact chkR_good' (L := 10) gsOK
        (show chkR 13 gs 32 12 [17, 16, 16, 14, 16, 16, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 22 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 33 at hy
    change 2 ≤ 33*33+y*y at hL
    change 33*33+y*y ≤ 1487 at hU
    change Good 13 33 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 33 0 [15, 15, 16, 15, 17, 15, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 20
    · exact chkR_good' (L := 8) gsOK
        (show chkR 13 gs 33 12 [17, 15, 16, 19, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 20 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 34 at hy
    change 2 ≤ 34*34+y*y at hL
    change 34*34+y*y ≤ 1487 at hU
    change Good 13 34 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 34 0 [17, 17, 16, 17, 17, 16, 16, 16, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 19
    · exact chkR_good' (L := 7) gsOK
        (show chkR 13 gs 34 12 [14, 15, 16, 14, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 19 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 35 at hy
    change 2 ≤ 35*35+y*y at hL
    change 35*35+y*y ≤ 1487 at hU
    change Good 13 35 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 35 0 [18, 15, 15, 15, 15, 16, 16, 18, 17, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 17
    · exact chkR_good' (L := 5) gsOK
        (show chkR 13 gs 35 12 [15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 17 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 36 at hy
    change 2 ≤ 36*36+y*y at hL
    change 36*36+y*y ≤ 1487 at hU
    change Good 13 36 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 13 gs 36 0 [15, 19, 15, 16, 17, 17, 15, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 14
    · exact chkR_good' (L := 2) gsOK
        (show chkR 13 gs 36 12 [16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 14 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 37 at hy
    change 2 ≤ 37*37+y*y at hL
    change 37*37+y*y ≤ 1487 at hU
    change Good 13 37 y
    by_cases h0 : y < 11
    · exact chkR_good' (L := 11) gsOK
        (show chkR 13 gs 37 0 [15, 15, 14, 15, 16, 16, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 11 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 38 at hy
    change 2 ≤ 38*38+y*y at hL
    change 38*38+y*y ≤ 1487 at hU
    change Good 13 38 y
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR 13 gs 38 0 [16, 14, 18, 14, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 7 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 266 at hU
    change Good 17 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 17 gs 1 1 [18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 266 at hU
    change Good 17 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 17 gs 2 0 [17, 16] = true by decide +kernel)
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
    change 3*3+y*y ≤ 266 at hU
    change Good 17 3 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 17 gs 3 0 [15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
