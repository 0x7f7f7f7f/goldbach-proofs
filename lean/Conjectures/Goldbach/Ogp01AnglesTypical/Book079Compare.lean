import Conjectures.Goldbach.Ogp01AnglesTypical.Book077Central
import Conjectures.Goldbach.Ogp01AnglesTypical.Book078Fricke
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Compare.All
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open OGP (Form wt)
variable {ξ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
open GLPrime.Eisen.Quartic
variable {ψ : DirichletCharacter ℂ q} {D : Datum}
open GLPrime GLPrime.Line Law.Trunc HolShift
variable {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
theorem all_four_rms (rh : Higher.TestFormula.RH)
    (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (m : ℕ), Bounded g → 1 ≤ m → m ≤ 4 →
      energy N θ X g m ≤ 400*((m:ℝ)+1)^2*X^3/Real.log X := by
  obtain ⟨D,hD⟩ := Mertens.witness hf hn
  have he : Fourth.Complete D := RankComparison.all_clear D
  filter_upwards [Mixed.rms_three hf hn ht (Higher.Five.cubic hf hn),
    Fourth.rms_fourth rh hf hn ht (m₀:=D) hD he] with X h₃ h₄ g m hg hm hx
  rcases eq_or_lt_of_le hx with rfl|hl
  · norm_num
    exact h₄ g hg
  exact h₃ g m hg hm (by omega)
end GLPrime.Eisen.Coeff
end
end

end Ogp01AnglesTypicalProof
