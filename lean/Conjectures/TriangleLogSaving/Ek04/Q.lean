import Conjectures.TriangleLogSaving.Ek04.QExtract
import Conjectures.TriangleLogSaving.Ek04.QScale

open Finset Filter
namespace EK04

/-- Both signs have many marked divisors. Each mark is isolated from all the
other divisors of its underlying product, including divisors of the other sign. -/
theorem isolated_supply : ∀ᶠ s : ℕ in atTop, let U : ℕ := (2^2000)^s;
    ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∃ D : Finset (ℕ × ℕ), (∀ a ∈ D, Isolated (2^U) (2^(U^1000)) σ a.1 a.2) ∧
        (U:ℝ)^1901 ≤ ∑ a ∈ D, (a.1:ℝ)⁻¹ := by
  filter_upwards [Q.eventually_rich, eventually_ge_atTop 10] with s hr hs
  dsimp only
  rw [← pow_mul]
  intro σ hσ
  have hu : 1 ≤ (2:ℕ)^(2000*s) := Nat.one_le_pow _ _ (by decide)
  have hj : 1 ≤ 999*s-5 := by omega
  have hy := Nat.pow_le_pow_right (by decide : 0 < 2) (Q.final_cut hs)
  obtain ⟨D,hd,hm⟩ := Q.extract hu hj hr hy σ hσ
  exact ⟨D,hd,le_of_mul_le_mul_left ((Q.final_mass hs).trans hm) (by norm_num)⟩

end EK04
