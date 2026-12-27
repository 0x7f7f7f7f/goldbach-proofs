import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MainEstimate
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TestBound
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WindowMassCM
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TestProbability
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.EmpiricalPass
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).

section

/-! The strict upper bound from the triangular detector and the product sample. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Quartic5.Fejer

variable {t : ℝ} {z : Quad}

theorem Root.upper_result (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t) :
    Supply.UpperResult t z := by
  refine Extreme.upper_of_sampling r
    (r.extreme_result hz (fun _ hη => r.primary_signal hη)) ?_
  apply Extreme.sampling_of_layout r hz hs
  · exact fun {_ _} h => Semi.supply r.quart h
  intro a V hl M D Q _ _ hd h hq
  exact LogGrid.profile r.quart hl (by norm_num) le_rfl hd h hq

end Quartic5.Fejer

end
end
