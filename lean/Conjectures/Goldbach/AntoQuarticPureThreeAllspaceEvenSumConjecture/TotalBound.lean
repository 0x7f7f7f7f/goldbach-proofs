import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.MainEstimate
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.TestBound
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowMass
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.TestProbability
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.EmpiricalPass

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.TotalBound, revision 2e79e8c715 (Apache-2.0).

section

/-! The strict upper bound from the triangular detector and the product sample. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic3.Fejer

variable {t : ℝ} {z : Quad}

theorem Root.upper_result (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t) :
    Supply.UpperResult t z := by
  refine Extreme.upper_of_sampling r
    (r.extreme_result hz (fun _ hη => r.primary_signal hη)) ?_
  apply Extreme.sampling_of_layout r hz hs
  · exact fun {_ _} h => Semi.supply r.quart h
  intro a V hl M D Q _ _ hd h hq
  exact LogGrid.profile r.quart hl (by norm_num) le_rfl hd h hq

end Quartic3.Fejer

end
end
