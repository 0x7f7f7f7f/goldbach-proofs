import Mathlib
import Conjectures.Bsd.PortCocycleMap
import Conjectures.Bsd.PortSplittingPullback
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.ArrMetricLabel

theorem Conjectures.Bsd.PortUnitaryReduction : (by
  classical
  exact ∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete], (∀ (A : Type) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A], ∀ (X : C.Ob), 0 < X.rk → ∀ L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End (unitary A), L.IsCocycle → ∃ V : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (unitary A), L.Splits V) → Conjectures.Bsd.RadcomMegaC07C08.RepSplitting C) := by
  -- Adapted from OpenAI math (Apache-2.0), 25d68c071b4859f800ddbe07a3d51f37830104d2
  -- BSD/RADCOM/C08/Split/ReduceBuild.lean. Use the verified label transports.
  classical
  intro C _ _ _ _ _ _ h
  constructor
  intro G _ _ _ _ _ _ _ V _ _ _ ψ hc hinj X hx L hL
  let := TopologicalSpace.metrizableSpaceMetric G
  borelize (V →L[ℝ] V)
  let f : G →* unitary (V →L[ℝ] V) :=
    Unitary.linearIsometryEquiv.symm.toMonoidHom.comp ψ
  have e : MeasurableEmbedding f := by
    refine Continuous.measurableEmbedding ?_
      (Unitary.linearIsometryEquiv.symm.injective.comp hinj)
    exact continuous_induced_rng.mpr (continuous_clm_apply.mpr hc)
  letI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  letI : CompactSpace (unitary (V →L[ℝ] V)) := by
    apply isCompact_iff_compactSpace.mp
    refine (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset isClosed_unitary ?_
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    cases subsingleton_or_nontrivial (V →L[ℝ] V)
    · rw [Subsingleton.elim a 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary (⟨a, ha⟩ : unitary (V →L[ℝ] V))).le
  apply Conjectures.Bsd.PortSplittingPullback C G _ f e X hx L
  exact h (V →L[ℝ] V) X hx _ (Conjectures.Bsd.PortCocycleMap C G _ f e X hx L hL)
