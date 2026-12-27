import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList11 : List (Nat × Nat) := [(11, 52), (11, 53)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK11 : ∀ t ∈ rowList11, RowGood t := by
  refine fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 52 at hy
    change 2 ≤ 52*52+y*y at hL
    change 52*52+y*y ≤ 5612 at hU
    change Good 11 52 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 52 0 [17, 16, 16, 16, 15, 16, 15, 15, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 52 12 [16, 16, 14, 14, 15, 15, 14, 17, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 52 24 [15, 17, 15, 15, 15, 16, 17, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 47
    · exact chkR_good' (L := 11) gsOK
        (show chkR 11 gs 52 36 [17, 15, 15, 16, 15, 17, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h47 : y < 48
    · obtain rfl : y = 47 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h48 : y < 53
    · exact chkR_good' (L := 5) gsOK
        (show chkR 11 gs 52 48 [16, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 53 at hy
    change 2 ≤ 53*53+y*y at hL
    change 53*53+y*y ≤ 5612 at hU
    change Good 11 53 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 53 0 [15, 16, 16, 16, 17, 15, 20, 16, 17, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 53 12 [16, 15, 16, 16, 16, 16, 15, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 53 24 [14, 15, 17, 16, 15, 17, 18, 16, 15, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 53 36 [16, 17, 16, 15, 14, 18, 18, 17, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 53
    · exact chkR_good' (L := 5) gsOK
        (show chkR 11 gs 53 48 [17, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 53 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
