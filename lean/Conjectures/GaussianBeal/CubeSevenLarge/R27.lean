import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList27 : List (Nat × Nat) := [(131, 1)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK27 : ∀ t ∈ rowList27, RowGood t := by
  refine fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 2 at hU
    change Good 131 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 131 gs 1 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
