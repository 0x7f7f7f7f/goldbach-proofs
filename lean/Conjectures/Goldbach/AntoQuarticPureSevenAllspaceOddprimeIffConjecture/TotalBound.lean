import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.MainEstimate
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.TestBound
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WindowMass
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.TestProbability
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.EmpiricalPass

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-! The strict upper bound from the triangular detector and the product sample. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic7.Fejer

variable {t : ℝ} {z : Quad}

theorem Root.upper_result (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t) :
    Supply.UpperResult t z := by
  refine Extreme.upper_of_sampling r
    (r.extreme_result hz (fun _ hη => r.primary_signal hη)) ?_
  apply Extreme.sampling_of_layout r hz hs
  · exact fun {_ _} h => Semi.supply r.quart h
  intro a V hl M D Q _ _ hd h hq
  exact LogGrid.profile r.quart hl (by norm_num) le_rfl hd h hq

end Quartic7.Fejer

end
end
