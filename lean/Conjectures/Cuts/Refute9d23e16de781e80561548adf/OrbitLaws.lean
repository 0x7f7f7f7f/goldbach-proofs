import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitBlock
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

namespace P61.Base
noncomputable section

structure WindowLaw (B : Base) (N : ℕ) (η : ℝ) (L : ℤ → ℕ) (Q : ℕ)
    {I : Type} [Fintype I] (u : I → ℕ → Bool) (ρ : I → ℝ → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ ρ i x
  bounded : ∀ i x, ρ i x ≠ 0 → |x| ≤ 7
  integrable : ∀ i, Integrable (ρ i)
  mass : (∑ i, ∫ x, ρ i x) = 1
  small : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ∀ t : ℕ, 0 < t → t + L k ≤ Q →
    ‖∑ i, ∫ x, ρ i x • B.window (u i) x k t (L k)‖ ≤ η

def FiniteLaws (B : Base) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ η : ℝ, 0 < η →
    ∃ (L : ℤ → ℕ) (M : ℕ),
      (∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → L k ≤ M ∧ B.α⁻¹ ^ L k ≤ η) ∧
      ∀ Q : ℕ, M ≤ Q → ∃ (I : Type) (_ : Fintype I) (u : I → ℕ → Bool)
        (ρ : I → ℝ → ℝ), B.WindowLaw N η L Q u ρ

end
end P61.Base
