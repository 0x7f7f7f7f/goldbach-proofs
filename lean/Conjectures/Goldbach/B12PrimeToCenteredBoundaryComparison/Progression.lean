import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.ProgressionEstimate
import Conjectures.Goldbach.GrhProgressionError
import Main

noncomputable section
namespace B12P

theorem v_ap {K : ℝ} (hK : Harm K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n B q X : ℕ, 4 ≤ n → B ≤ n →
      0 < q → q ≤ n → X ≤ n →
      |AP n q X (V n (U n) B)| ≤ C * T n ^ 40 * apCost n B q := by
  obtain ⟨C,hC,hGrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2 * K + 9 * C + 4, by linarith [hK.1], ?_⟩
  intro n B q X hn hB hq hqn hX
  exact VAP.final_bound hK hC hGrh (by omega) hB hq hqn hX

end B12P
