import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList14 : List (Nat × Nat) := [(11, 58), (11, 59), (11, 60)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK14 : ∀ t ∈ rowList14, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 58 at hy
    change 2 ≤ 58*58+y*y at hL
    change 58*58+y*y ≤ 5612 at hU
    change Good 11 58 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 58 0 [19, 15, 15, 16, 16, 15, 15, 15, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 58 12 [16, 17, 17, 16, 16, 15, 15, 15, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 58 24 [17, 14, 17, 15, 15, 16, 16, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 48
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 58 36 [17, 17, 14, 19, 16, 16, 15, 17, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 48 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 59 at hy
    change 2 ≤ 59*59+y*y at hL
    change 59*59+y*y ≤ 5612 at hU
    change Good 11 59 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 59 0 [17, 15, 17, 18, 15, 16, 15, 15, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 59 12 [17, 15, 15, 15, 15, 15, 16, 17, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 59 24 [16, 15, 17, 15, 15, 16, 16, 14, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 47
    · exact chkR_good' (L := 11) gsOK
        (show chkR 11 gs 59 36 [15, 17, 15, 16, 18, 16, 14, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 47 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 60 at hy
    change 2 ≤ 60*60+y*y at hL
    change 60*60+y*y ≤ 5612 at hU
    change Good 11 60 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 60 0 [17, 20, 16, 16, 16, 16, 14, 16, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 60 12 [15, 18, 16, 17, 15, 16, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h24 : y < 36
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 60 24 [16, 16, 15, 17, 17, 15, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h36 : y < 45
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 60 36 [15, 15, 17, 14, 19, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 45 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
