import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.AdelicPeriod

theorem Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere :
  (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [DecidableEq P] (_v : P), ∃ d : F →+* A,
      (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) ∧
      (∀ w : P, Dense {x : A | ∃ b ∈ d.toAddMonoidHom.range,
        ∃ t, x = b + RestrictedProduct.singleAddMonoidHom O w t}) ∧
      ∃ χ : A → ℂˣ, Continuous χ ∧ (∀ x y, χ (x + y) = χ x * χ y) ∧
        (∀ a, χ (d a) = 1) ∧ (∀ x, ‖(χ x : ℂ)‖ = 1) ∧
        ∀ w : P, ∃ t, χ (RestrictedProduct.singleAddMonoidHom O w t) ≠ 1) := by
  classical
  intro k F _ _ _ _ _
  dsimp only
  intro dec v
  letI : DecidableEq (ResearchSupport.Defs.Ramanujan.Place F) := dec
  refine ⟨ResearchSupport.Defs.Ramanujan.globalDiagonal k, fun _ _ => rfl, ?_, ?_⟩
  · intro w
    exact ResearchSupport.Defs.Ramanujan.adelicStrongApproximation w k
  · exact ResearchSupport.Defs.Ramanujan.existsGlobalCharacter k v
