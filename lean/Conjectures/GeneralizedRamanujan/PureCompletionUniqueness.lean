import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.PureZeroOrbitRank

import Conjectures.GeneralizedRamanujan.PureCompletionUniqueness.Action

theorem Conjectures.GeneralizedRamanujan.PureCompletionUniqueness : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), ResearchSupport.Defs.Ramanujan.C3.PureZero P → ResearchSupport.Defs.Ramanujan.C3.PureZero Q → (∃ g : B.G, g.val ∈ B.J ∧ ∀ w, g * P.r w * g⁻¹ = Q.r w) → ResearchSupport.Defs.Ramanujan.C3.Matches P Q) := by
  exact pureCompletionByOrbit PureCompletionOrbit.orbit
