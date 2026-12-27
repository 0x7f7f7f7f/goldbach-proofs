import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.WeierstrassFiniteFieldPointCardBound : ∀ (K : Type) [Field K] [Finite K] (W : WeierstrassCurve.Affine K), Nat.card W.Point ≤ 2 * Nat.card K + 1 := by
  intro K _ _ W
  classical
  haveI : Finite W.Point :=
    Finite.of_injective (β := Option {xy : K × K // W.Nonsingular xy.1 xy.2})
      _ (WeierstrassCurve.Affine.nonsingularPointEquiv W).injective
  let pts := {xy : K × K // W.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (WeierstrassCurve.Affine.nonsingularPointEquiv _)]
  change Nat.card (Option pts) ≤ _
  let y₀ (x : K) := Classical.epsilon (W.Equation x)
  let f : pts → Bool × K := fun ⟨(x, y), _⟩ ↦ (decide (y = y₀ x), x)
  have hy : ∀ x y : K, W.Equation x y → y ≠ y₀ x → y = W.negY x (y₀ x) := by
    intro x y h hne
    by_contra! h'
    exact hne (WeierstrassCurve.Affine.Y_eq_of_Y_ne h (Classical.epsilon_spec ⟨y, h⟩) rfl h')
  have inj : Function.Injective f := by
    rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨he, rfl⟩ := he
    have hyeq : y = y' := by
      by_cases hy' : y' = y₀ x
      · exact (he.mpr hy').trans hy'.symm
      · exact (hy x y h.1 (mt he.mp hy')).trans (hy x y' h'.1 hy').symm
    subst hyeq
    rfl
  letI := Fintype.ofFinite K
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj
