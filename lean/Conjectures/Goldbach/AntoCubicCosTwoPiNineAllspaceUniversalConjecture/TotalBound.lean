import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.MainEstimate
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.TestBound
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.WindowMass
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.TestProbability
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.EmpiricalPass

section

/-! The strict upper bound from the triangular detector and the product sample. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace Cubic81.Fejer

variable {t : ℝ} {z : Triple}

theorem Root.upper_result (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t) :
    Supply.UpperResult t z := by
  refine Extreme.upper_of_sampling r
    (r.extreme_result hz (fun _ hη => r.primary_signal hη)) ?_
  apply Extreme.sampling_of_layout r hz hs
  · exact fun {_ _} h => Semi.supply r.cubic h
  intro a V hl M D Q _ _ hd h hq
  exact LogGrid.profile r.cubic hl (by norm_num) le_rfl hd h hq

end Cubic81.Fejer

end
end
