import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.TestBound
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Harvest

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from TotalBound in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-! The strict upper bound from the triangular detector and the product sample. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Qrt2.Fejer

variable {t : ℝ} {z : Triple}

theorem Root.upper_result (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t) :
    Supply.UpperResult t z := by
  refine Extreme.upper_of_sampling r
    (r.extreme_result hz (fun _ hη => r.primary_signal hη)) ?_
  apply Extreme.sampling_of_layout r hz hs
  · exact fun {_ _} h => Semi.supply r h
  intro a V hl M D Q _ _ hd h hq
  exact LogGrid.profile r hl (by norm_num) le_rfl hd h hq

end Qrt2.Fejer

end
end
