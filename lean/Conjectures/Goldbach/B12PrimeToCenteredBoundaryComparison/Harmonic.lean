import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Defs
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.HarmonicBase
import Main
import Conjectures.NegMoments.MertensLiouvilleRhClosure

namespace B12P
open Hyperbola

theorem harmonic_exists : ∃ K : ℝ, Harm K := by
  obtain ⟨C,K,R,hC,hK,_,h⟩ :=
    Conjectures.NegMoments.MertensLiouvilleRhClosure riemannHypothesis
  obtain ⟨D,hd,hm⟩ := mertens_power (R := R) hC hK (fun x hx => (h x hx).1)
  refine ⟨2 * (2 + 4 * D),propagate (by linarith only [hd]) (ordinary hd hm)⟩

end B12P
