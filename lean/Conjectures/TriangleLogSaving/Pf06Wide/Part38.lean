import Conjectures.TriangleLogSaving.Pf06Wide.Part37
import Main

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

theorem threshold :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
      (2:ℝ)^k * (L X * F X^2) ≤ b*size X → Full X k :=
  threshold_of_grh LFunction_eq_zero_re

theorem fixed_level :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ k ≤ level b X, Full X k := by
  obtain ⟨b,p,v⟩ := threshold
  refine ⟨b,p,?_⟩
  filter_upwards [v,fits_level p] with X i g
  exact fun k l => i k (g k l)

theorem fixed_lower (p : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k ≤ cols X (-1-ε), Full X k := by
  obtain ⟨b,_,v⟩ := fixed_level
  filter_upwards [v,within_level (b := b) p] with X i g
  exact fun k l => i k (l.trans g)

theorem after_deleting :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ,
      Full X (cols X (1-δ) - shortfall b δ X) := by
  obtain ⟨b,p,v⟩ := fixed_level
  refine ⟨b,p,?_⟩
  filter_upwards [v] with X i
  exact fun δ => i _ (Nat.sub_le_iff_le_add.mpr (level_distance b δ X))

end Broad

end
end GoldbachResearchWide.PF06.Balance
