import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory

theorem auxUniform139 (ξ ω φ Ξ Ω Φ τ γ gap pval mass N : ℝ)
    (hξnn139 : (0 : ℝ) ≤ ξ) (hωnn139 : (0 : ℝ) ≤ ω)
    (hφnn139 : (0 : ℝ) ≤ φ) (hτpos : (0 : ℝ) < τ)
    (hξτge139 : (1 : ℝ) ≤ ξ / τ) (hleXi139 : ξ ≤ Ξ)
    (hleOm139 : ω ≤ Ω) (hlePhi139 : φ ≤ Φ)
    (hmassnn : (0 : ℝ) ≤ mass)
    (hcoeff139 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ)) :
    2 * (1 + Real.exp (-gap)) * Real.sqrt pval * ξ *
          ((ω * ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (φ * ξ) * ξ *
          ((ξ / τ) * (2 * (ξ / τ) - 1)) *
          ((ω * ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) := by
  have hXinn139 : (0 : ℝ) ≤ Ξ := le_trans hξnn139 hleXi139
  have hOmnn139 : (0 : ℝ) ≤ Ω := le_trans hωnn139 hleOm139
  have hPhinn139 : (0 : ℝ) ≤ Φ := le_trans hφnn139 hlePhi139
  have hden139 : (0 : ℝ) < 1 - Real.exp (-τ) := by
    have h1 : Real.exp (-τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
    linarith only [h1]
  have hquot139 : (ω * ξ) / (1 - Real.exp (-τ)) ≤
      (Ω * Ξ) / (1 - Real.exp (-τ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hleOm139 hleXi139 hξnn139 hOmnn139)
      (inv_nonneg.mpr hden139.le)
  have hquotnn139 : (0 : ℝ) ≤ (ω * ξ) / (1 - Real.exp (-τ)) :=
    div_nonneg (mul_nonneg hωnn139 hξnn139) hden139.le
  have hξτle139 : ξ / τ ≤ Ξ / τ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hleXi139
      (inv_nonneg.mpr hτpos.le)
  have hquadnn139 : (0 : ℝ) ≤ (ξ / τ) * (2 * (ξ / τ) - 1) :=
    mul_nonneg (by linarith only [hξτge139])
      (by linarith only [hξτge139])
  have hquad139 : (ξ / τ) * (2 * (ξ / τ) - 1) ≤
      (Ξ / τ) * (2 * (Ξ / τ) - 1) :=
    mul_le_mul hξτle139 (by linarith only [hξτle139])
      (by linarith only [hξτge139])
      (by linarith only [hξτge139, hξτle139])
  have hCnn139 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-gap)) *
      Real.sqrt pval :=
    mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-gap)])) (Real.sqrt_nonneg _)
  have hfactornn139 : (0 : ℝ) ≤ 1 + Real.exp (-gap / 2) := by
    linarith only [Real.exp_pos (-gap / 2)]
  have hfirst139 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * ξ *
        ((ω * ξ) / (1 - Real.exp (-τ))) * mass ≤
      2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hleXi139 hCnn139)
        hquot139 hquotnn139 (mul_nonneg hCnn139 hXinn139))
      hmassnn
  have hpre139 : 24 * (φ * ξ) * ξ ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left
        (mul_le_mul hlePhi139 hleXi139 hξnn139 hPhinn139)
        (by norm_num))
      hleXi139 hξnn139
      (mul_nonneg (by norm_num) (mul_nonneg hPhinn139 hXinn139))
  have hprenn139 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hPhinn139 hXinn139)) hXinn139
  have hsecond139 : (1 + Real.exp (-gap / 2)) *
        (24 * (φ * ξ) * ξ * ((ξ / τ) * (2 * (ξ / τ) - 1)) *
          ((ω * ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul
        (mul_le_mul hpre139 hquad139 hquadnn139 hprenn139)
        hquot139 hquotnn139
        (mul_nonneg hprenn139 (le_trans hquadnn139 hquad139)))
      hfactornn139
  linarith only [hfirst139, hsecond139, hcoeff139]

theorem auxRelative140 (Ξ Ω Φ τ γ gap pval mass N u v y z : ℝ)
    (hΞnn140 : (0 : ℝ) ≤ Ξ) (hΩnn140 : (0 : ℝ) ≤ Ω)
    (hΦnn140 : (0 : ℝ) ≤ Φ) (hτpos : (0 : ℝ) < τ)
    (hγnn140 : (0 : ℝ) ≤ γ) (hΞτge140 : (1 : ℝ) ≤ Ξ / τ)
    (hu140 : u ≤ gap) (hv140 : gap ≤ v)
    (hpvalnn140 : (0 : ℝ) ≤ pval) (hy140 : pval ≤ y)
    (hmassnn : (0 : ℝ) ≤ mass) (hz140 : mass ≤ z)
    (hN140 : (2 : ℝ) ≤ N)
    (hcoeff140 : 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * z +
        (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-v / 2)) * γ) :
    2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) := by
  have hden140 : (0 : ℝ) < 1 - Real.exp (-τ) := by
    have h1 : Real.exp (-τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
    linarith only [h1]
  have hquotnn140 : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-τ)) :=
    div_nonneg (mul_nonneg hΩnn140 hΞnn140) hden140.le
  have hexp140 : Real.exp (-gap) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by linarith only [hu140])
  have hexphalf140 : Real.exp (-gap / 2) ≤ Real.exp (-u / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hu140])
  have hexpv140 : Real.exp (-v / 2) ≤ Real.exp (-gap / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hv140])
  have hsqrt140 : Real.sqrt pval ≤ Real.sqrt y :=
    Real.sqrt_le_sqrt hy140
  have hAnn140 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) :=
    mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-u)])
  have hstep140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y :=
    mul_le_mul (by linarith only [hexp140]) hsqrt140
      (Real.sqrt_nonneg _) hAnn140
  have hstepXi140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ :=
    mul_le_mul_of_nonneg_right hstep140 hΞnn140
  have hstepQ140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_le_mul_of_nonneg_right hstepXi140 hquotnn140
  have hprefixnn140 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) *
      Real.sqrt y * Ξ * ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hAnn140 (Real.sqrt_nonneg _))
      hΞnn140) hquotnn140
  have hfirst140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * z :=
    mul_le_mul hstepQ140 hz140 hmassnn hprefixnn140
  have hquadnn140 : (0 : ℝ) ≤ (Ξ / τ) * (2 * (Ξ / τ) - 1) :=
    mul_nonneg (by linarith only [hΞτge140])
      (by linarith only [hΞτge140])
  have hKnn140 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ *
      ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
      ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hΦnn140 hΞnn140)) hΞnn140) hquadnn140) hquotnn140
  have hsecond140 : (1 + Real.exp (-gap / 2)) *
        (24 * (Φ * Ξ) * Ξ * ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
        ((Ω * Ξ) / (1 - Real.exp (-τ)))) :=
    mul_le_mul_of_nonneg_right (by linarith only [hexphalf140]) hKnn140
  have hNfactor140 : (1 : ℝ) ≤ 2 - 2 / N := by
    have h1 : (2 : ℝ) / N ≤ 1 :=
      (div_le_one (by linarith only [hN140])).mpr hN140
    linarith only [h1]
  have hγle140 : γ ≤ (2 - 2 / N) * γ := by
    have h1 := mul_le_mul_of_nonneg_right hNfactor140 hγnn140
    simpa only [one_mul] using h1
  have hRHS140 : (1 + Real.exp (-v / 2)) * γ ≤
      (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) :=
    le_trans
      (mul_le_mul_of_nonneg_right (by linarith only [hexpv140]) hγnn140)
      (mul_le_mul_of_nonneg_left hγle140
        (by linarith only [Real.exp_pos (-gap / 2)]))
  linarith only [hfirst140, hsecond140, hcoeff140, hRHS140]

theorem auxFloor141 (Ξ Ω Φ τ γ τf γf u v y z : ℝ)
    (hΞnn141 : (0 : ℝ) ≤ Ξ) (hΩnn141 : (0 : ℝ) ≤ Ω)
    (hΦnn141 : (0 : ℝ) ≤ Φ) (hτfpos141 : (0 : ℝ) < τf)
    (hτfle141 : τf ≤ τ) (hγfle141 : γf ≤ γ)
    (hΞτge141 : (1 : ℝ) ≤ Ξ / τ) (hznn141 : (0 : ℝ) ≤ z)
    (hcoeff141 : 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τf))) * z +
        (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τf) * (2 * (Ξ / τf) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τf)))) ≤
        (1 + Real.exp (-v / 2)) * γf) :
    2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * z +
        (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-v / 2)) * γ := by
  have hτpos141 : (0 : ℝ) < τ := lt_of_lt_of_le hτfpos141 hτfle141
  have hdenf141 : (0 : ℝ) < 1 - Real.exp (-τf) := by
    have h1 : Real.exp (-τf) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτfpos141])
    linarith only [h1]
  have hden141 : (0 : ℝ) < 1 - Real.exp (-τ) := by
    have h1 : Real.exp (-τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτpos141])
    linarith only [h1]
  have hexp141 : Real.exp (-τ) ≤ Real.exp (-τf) :=
    Real.exp_le_exp.mpr (by linarith only [hτfle141])
  have hnum141 : (0 : ℝ) ≤ Ω * Ξ := mul_nonneg hΩnn141 hΞnn141
  have hquot141 : (Ω * Ξ) / (1 - Real.exp (-τ)) ≤
      (Ω * Ξ) / (1 - Real.exp (-τf)) := by
    rw [div_le_iff₀ hden141, div_mul_eq_mul_div, le_div_iff₀ hdenf141]
    exact mul_le_mul_of_nonneg_left (by linarith only [hexp141]) hnum141
  have hquotnn141 : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-τ)) :=
    div_nonneg hnum141 hden141.le
  have hΞτle141 : Ξ / τ ≤ Ξ / τf := by
    rw [div_le_iff₀ hτpos141, div_mul_eq_mul_div, le_div_iff₀ hτfpos141]
    exact mul_le_mul_of_nonneg_left hτfle141 hΞnn141
  have hquadnn141 : (0 : ℝ) ≤ (Ξ / τ) * (2 * (Ξ / τ) - 1) :=
    mul_nonneg (by linarith only [hΞτge141])
      (by linarith only [hΞτge141])
  have hquadle141 : (Ξ / τ) * (2 * (Ξ / τ) - 1) ≤
      (Ξ / τf) * (2 * (Ξ / τf) - 1) := by
    have hprod141 : (0 : ℝ) ≤ (Ξ / τf - Ξ / τ) *
        (2 * (Ξ / τ) + 2 * (Ξ / τf) - 1) :=
      mul_nonneg (by linarith only [hΞτle141])
        (by linarith only [hΞτge141, hΞτle141])
    nlinarith only [hprod141]
  have hPnn141 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-u)])) (Real.sqrt_nonneg _)) hΞnn141
  have hfirst141 : 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * z ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τf))) * z :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hquot141 hPnn141) hznn141
  have hprefixnn141 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hΦnn141 hΞnn141)) hΞnn141
  have hK1le141 : 24 * (Φ * Ξ) * Ξ * ((Ξ / τ) * (2 * (Ξ / τ) - 1)) ≤
      24 * (Φ * Ξ) * Ξ * ((Ξ / τf) * (2 * (Ξ / τf) - 1)) :=
    mul_le_mul_of_nonneg_left hquadle141 hprefixnn141
  have hK1fnn141 : (0 : ℝ) ≤
      24 * (Φ * Ξ) * Ξ * ((Ξ / τf) * (2 * (Ξ / τf) - 1)) :=
    mul_nonneg hprefixnn141 (le_trans hquadnn141 hquadle141)
  have hKle141 : 24 * (Φ * Ξ) * Ξ * ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) ≤
      24 * (Φ * Ξ) * Ξ * ((Ξ / τf) * (2 * (Ξ / τf) - 1)) *
        ((Ω * Ξ) / (1 - Real.exp (-τf))) :=
    mul_le_mul hK1le141 hquot141 hquotnn141 hK1fnn141
  have hsecond141 : (1 + Real.exp (-u / 2)) *
        (24 * (Φ * Ξ) * Ξ * ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-u / 2)) *
        (24 * (Φ * Ξ) * Ξ * ((Ξ / τf) * (2 * (Ξ / τf) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τf)))) :=
    mul_le_mul_of_nonneg_left hKle141
      (by linarith only [Real.exp_pos (-u / 2)])
  have hRHS141 : (1 + Real.exp (-v / 2)) * γf ≤
      (1 + Real.exp (-v / 2)) * γ :=
    mul_le_mul_of_nonneg_left hγfle141
      (by linarith only [Real.exp_pos (-v / 2)])
  linarith only [hfirst141, hsecond141, hcoeff141, hRHS141]

theorem Conjectures.Bsd.ClosureHwLegalStepLowSlotFloorCeilingTauGammaFloorCharge : ∀ {I E : Type} [Fintype I] [Fintype E] [Nonempty I] (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (χ : Conjectures.Bsd.SeedTests.Window.Color) (T : Finset Nat.Primes) (μ : ℝ) (ρ : ℝ) (β : ℝ) (Λ : ℝ) (P : ℝ) (ν : ℝ) (κ : ℝ) (δ : ℝ) (ξ : ℝ) (ω : ℝ) (φ : ℝ) (γ : ℝ) (τ : ℝ) (Ξ : ℝ) (Ω : ℝ) (Φ : ℝ) (u : ℝ) (v : ℝ) (y : ℝ) (z : ℝ) (τf : ℝ) (γf : ℝ) {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), L.Legal S → (∀ a, (L.step a).q.1 ∈ T) → L.d.rank = true → |L.reward R χ| ≤ ∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ → 0 < μ → (∀ i, μ ≤ (L.slot (i, false)).ℓ) → 0 ≤ ρ → (∀ i, |(L.slot (i, false)).m| ≤ ρ * |(L.slot (i, false)).b|) → 0 < β → (∀ i, β ≤ |(L.slot (i, false)).b|) → (∀ i, (L.slot (i, false)).ℓ ≤ Λ) → (ρ ≤ P) → (0 < ν) → (ν ≤ μ) → ((∑ i, |(L.slot (i, false)).b|) ≤ κ) → (0 < δ) → (δ ≤ β) → (δ ≤ ν) → (κ ≤ ξ) → (Λ ≤ ω) → (P ≤ φ) → (0 < γ) → (γ ≤ G.g) → (0 < τ) → (τ ≤ δ) → (ξ ≤ Ξ) → (ω ≤ Ω) → (φ ≤ Φ) → (u ≤ L.ret.gap) → (L.ret.gap ≤ v) → ((L.ret.p.val : ℝ) ≤ y) → (L.mass ≤ z) → ((2 : ℝ) ≤ L.d.N) → (0 < τf) → (τf ≤ τ) → (0 < γf) → (γf ≤ γ) → (∀ p ∈ T, ∃ a, (L.step a).q.1 = p ∧ (L.step a).low.2 = false) → (∀ a b, (L.step a).low.2 = false → (L.step b).low.2 = false → (L.step a).low.1 = (L.step b).low.1 → (L.step a).q.1 = (L.step b).q.1) → 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ * ((Ω * Ξ) / (1 - Real.exp (-τf))) * z + (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ * ((Ξ / τf) * (2 * (Ξ / τf) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-τf)))) ≤ (1 + Real.exp (-v / 2)) * γf → ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| / (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤ (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) / (1 - Real.exp (-μ))) ∧ ((∑ i, |(L.slot (i, false)).m|) ≤ ρ * (∑ i, |(L.slot (i, false)).b|)) ∧ ((Fintype.card I : ℝ) ≤ (∑ i, |(L.slot (i, false)).b|) / β) ∧ ((T.card : ℝ) ≤ (∑ i, |(L.slot (i, false)).b|) / β) ∧ (∃ f : Nat.Primes → I, Set.InjOn f ↑T) ∧ (∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ ≤ 24 * (ρ * (∑ i, |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|) * (((∑ i, |(L.slot (i, false)).b|) / β) * (2 * ((∑ i, |(L.slot (i, false)).b|) / β) - 1)) * ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) / (1 - Real.exp (-μ))) * L.mass) ∧ (L.cover + |L.reward R χ| ≤ L.debit G) ∧ (L.reward R χ - L.cover ≤ L.debit G) ∧ 0 ≤ L.cover ∧ ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) ≤ Λ * (∑ i, |(L.slot (i, false)).b|)) ∧ (ρ ≤ P) ∧ (ν ≤ μ) ∧ ((∑ i, |(L.slot (i, false)).b|) ≤ κ) ∧ (δ ≤ β) ∧ (δ ≤ ν) ∧ (κ ≤ ξ) ∧ (Λ ≤ ω) ∧ (P ≤ φ) ∧ (0 < γ) ∧ (γ ≤ G.g) ∧ (0 < τ) ∧ (τ ≤ δ) ∧ (ξ ≤ Ξ) ∧ (ω ≤ Ω) ∧ (φ ≤ Φ) ∧ (u ≤ L.ret.gap) ∧ (L.ret.gap ≤ v) ∧ ((L.ret.p.val : ℝ) ≤ y) ∧ (L.mass ≤ z) ∧ ((2 : ℝ) ≤ L.d.N) ∧ (0 < τf) ∧ (τf ≤ τ) ∧ (0 < γf) ∧ (γf ≤ γ) := by
  have hband : ∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (c : ℝ),
      (∫ t in q.band, c * Real.exp (-t)) =
        c * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ))) := by
    intro q c
    have hderiv : ∀ t ∈ Set.uIcc q.x (q.x + q.ℓ),
        HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := by
      intro t _
      simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, neg_neg]
        using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    have hint : IntervalIntegrable (fun t => Real.exp (-t)) volume q.x (q.x + q.ℓ) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable _ _
    unfold Strip.band
    rw [← intervalIntegral.integral_of_le (by linarith only [q.pos]),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hmassformula : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.mass = q.m * (1 - Real.exp (-q.ℓ)) := by
    intro q
    have hfun : (∫ t in q.band, q.f t) =
        ∫ t in q.band, (q.m * Real.exp q.x) * Real.exp (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      unfold Strip.f
      rw [show q.x - t = q.x + (-t) by ring, Real.exp_add]
      ring
    unfold Strip.mass
    rw [hfun, hband]
    have h1 : Real.exp q.x * Real.exp (-q.x) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp q.x * Real.exp (-(q.x + q.ℓ)) = Real.exp (-q.ℓ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp q.x * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
        = q.m * (Real.exp q.x * Real.exp (-q.x) -
            Real.exp q.x * Real.exp (-(q.x + q.ℓ))) := by ring
      _ = q.m * (1 - Real.exp (-q.ℓ)) := by rw [h1, h2]
  have hmomentplus : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.moment (1 / 2) = q.m * q.b * Real.exp (q.x / 2) * q.ℓ := by
    intro q
    have hfun : (∫ t in q.band, q.f t * q.bankAt t * Real.exp ((1 / 2) * t)) =
        ∫ _t in q.band, q.m * q.b * Real.exp (q.x / 2) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      have hexp : Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
          Real.exp ((1 / 2) * t) = Real.exp (q.x / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold Strip.f Strip.bankAt
      calc q.m * Real.exp (q.x - t) * (q.b * Real.exp ((t - q.x) / 2)) *
            Real.exp ((1 / 2) * t)
          = (q.m * q.b) * (Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
              Real.exp ((1 / 2) * t)) := by ring
        _ = q.m * q.b * Real.exp (q.x / 2) := by rw [hexp]
    unfold Strip.moment
    rw [hfun]
    unfold Strip.band
    rw [← intervalIntegral.integral_of_le (by linarith only [q.pos]),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hmomentminus : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.moment (-1 / 2) =
        q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
    intro q
    have hfun : (∫ t in q.band, q.f t * q.bankAt t * Real.exp ((-1 / 2) * t)) =
        ∫ t in q.band, (q.m * q.b * Real.exp (q.x / 2)) * Real.exp (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      have hexp : Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
          Real.exp ((-1 / 2) * t) = Real.exp (q.x / 2) * Real.exp (-t) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold Strip.f Strip.bankAt
      calc q.m * Real.exp (q.x - t) * (q.b * Real.exp ((t - q.x) / 2)) *
            Real.exp ((-1 / 2) * t)
          = (q.m * q.b) * (Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
              Real.exp ((-1 / 2) * t)) := by ring
        _ = q.m * q.b * Real.exp (q.x / 2) * Real.exp (-t) := by
            rw [hexp]; ring
    unfold Strip.moment
    rw [hfun, hband]
    have h1 : Real.exp (q.x / 2) * Real.exp (-q.x) = Real.exp (-q.x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ)) =
        Real.exp (-q.x / 2) * Real.exp (-q.ℓ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * q.b * Real.exp (q.x / 2) *
          (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
        = q.m * q.b * (Real.exp (q.x / 2) * Real.exp (-q.x) -
            Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ))) := by ring
      _ = q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
          rw [h1, h2]; ring
  intro I E _instI _instE _instNE S θ R L χ T μ ρ β Λ P ν κ δ ξ ω φ γ τ Ξ Ω Φ u v y z τf γf r G hlegal hT hrank hreward hμpos hbound hρnn hratio hβpos hfloor hceil hρP hνpos hνμ hbankcap hδpos hδβ hδν hκξ hΛω hPφ hγpos hγg hτpos hτδ hleXi139 hleOm139 hlePhi139 hu140 hv140 hy140 hz140 hN140 hτfpos141 hτfle141 hγfpos141 hγfle141 hTreal hlowinj hcoeff141
  classical
  have hB : ∀ i, (L.slot (i, false)).b ≤ ∑ i, |(L.slot (i, false)).b| := by
    intro i
    exact (le_abs_self _).trans (Finset.single_le_sum
      (fun j _ => abs_nonneg (L.slot (j, false)).b) (Finset.mem_univ i))
  have hM : ∀ i, (L.slot (i, false)).m ≤ ∑ i, |(L.slot (i, false)).m| := by
    intro i
    exact (le_abs_self _).trans (Finset.single_le_sum
      (fun j _ => abs_nonneg (L.slot (j, false)).m) (Finset.mem_univ i))
  have hK : ∀ i, (L.slot (i, false)).b * (L.slot (i, false)).ℓ ≤
      (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    intro i
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [(L.slot (i, false)).pos])
      linarith only [h1]
    have htermnn : ∀ j : I, (0 : ℝ) ≤
        |(L.slot (j, false)).b * (L.slot (j, false)).ℓ| /
          (1 - Real.exp (-(L.slot (j, false)).ℓ)) := by
      intro j
      apply div_nonneg (abs_nonneg _)
      have h1 : Real.exp (-(L.slot (j, false)).ℓ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [(L.slot (j, false)).pos.le])
      linarith only [h1]
    have hle : |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
        ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
      Finset.single_le_sum (fun j _ => htermnn j) (Finset.mem_univ i)
    calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
        ≤ |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| := le_abs_self _
      _ = (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          (div_mul_cancel₀ _ (ne_of_gt hden)).symm
      _ ≤ (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_right hle hden.le
  have hBnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).b| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).m| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
      (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    apply Finset.sum_nonneg
    intro i _
    apply div_nonneg (abs_nonneg _)
    have h1 : Real.exp (-(L.slot (i, false)).ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [(L.slot (i, false)).pos.le])
    linarith only [h1]
  set B := ∑ i, |(L.slot (i, false)).b| with hBdef
  set K := ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
    (1 - Real.exp (-(L.slot (i, false)).ℓ)) with hKdef
  set M := ∑ i, |(L.slot (i, false)).m| with hMdef
  set W := ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| with hWdef
  have hKle : K ≤ B + W := by
    have hBW : (∑ i, (|(L.slot (i, false)).b| +
        |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|)) = B + W := by
      rw [hBdef, hWdef, Finset.sum_add_distrib]
    rw [hKdef, ← hBW]
    apply Finset.sum_le_sum
    intro i _
    have hb : (0 : ℝ) < (L.slot (i, false)).b := by
      linarith only [(L.slot (i, false)).bank, (L.slot (i, false)).clip]
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hℓpos])
      linarith only [h1]
    have hlog : Real.log (1 + (L.slot (i, false)).ℓ) ≤
        (L.slot (i, false)).ℓ := by
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + (L.slot (i, false)).ℓ by linarith only [hℓpos])
      linarith only [h1]
    have hexple : Real.exp (-(L.slot (i, false)).ℓ) ≤
        (1 + (L.slot (i, false)).ℓ)⁻¹ := by
      calc Real.exp (-(L.slot (i, false)).ℓ)
          ≤ Real.exp (-Real.log (1 + (L.slot (i, false)).ℓ)) :=
            Real.exp_le_exp.mpr (by linarith only [hlog])
        _ = (1 + (L.slot (i, false)).ℓ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith only [hℓpos])]
    have hexpmul : (1 + (L.slot (i, false)).ℓ) *
        Real.exp (-(L.slot (i, false)).ℓ) ≤ 1 := by
      calc (1 + (L.slot (i, false)).ℓ) *
            Real.exp (-(L.slot (i, false)).ℓ)
          ≤ (1 + (L.slot (i, false)).ℓ) *
              (1 + (L.slot (i, false)).ℓ)⁻¹ :=
            mul_le_mul_of_nonneg_left hexple (by linarith only [hℓpos.le])
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (by linarith only [hℓpos] :
            (0 : ℝ) < 1 + (L.slot (i, false)).ℓ))
    have hℓle : (L.slot (i, false)).ℓ ≤
        (1 + (L.slot (i, false)).ℓ) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
      have hexpand : (1 + (L.slot (i, false)).ℓ) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) =
          (1 + (L.slot (i, false)).ℓ) -
            (1 + (L.slot (i, false)).ℓ) *
              Real.exp (-(L.slot (i, false)).ℓ) := by ring
      rw [hexpand]
      linarith only [hexpmul]
    have hnum : |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| ≤
        (|(L.slot (i, false)).b| +
          |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
      rw [abs_mul, abs_of_pos hb, abs_of_pos hℓpos]
      calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
          ≤ (L.slot (i, false)).b *
              ((1 + (L.slot (i, false)).ℓ) *
                (1 - Real.exp (-(L.slot (i, false)).ℓ))) :=
            mul_le_mul_of_nonneg_left hℓle hb.le
        _ = ((L.slot (i, false)).b +
              (L.slot (i, false)).b * (L.slot (i, false)).ℓ) *
              (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by ring
    exact (div_le_iff₀ hden).mpr hnum
  have hcardIpos : 1 ≤ Fintype.card I := Fintype.card_pos
  have hDnn : (0 : ℝ) ≤ (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) := by
    apply mul_nonneg (by exact_mod_cast Nat.zero_le T.card)
    have h1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hcardIpos
    linarith only [h1]
  have hlowne : ∀ a, (L.step a).low ≠ (L.step a).high :=
    fun a => (hlegal.route a a rfl).1
  have hqeq : ∀ a b, (L.step a).q.1 = (L.step b).q.1 →
      (L.step a).low = (L.step b).low → (L.step a).q = (L.step b).q :=
    fun a b hp hl => (hlegal.route a b hp).2 (Or.inl hl)
  have hstepinj : ∀ x y : OAI.NumberTheory.RankCircuits.Assembly.Step (I × Bool),
      x.q = y.q → x.low = y.low → x.high = y.high → x = y := by
    intro x y h1 h2 h3
    cases x with
    | mk qx lx hx =>
      cases y with
      | mk qy ly hy =>
        obtain rfl : qx = qy := h1
        obtain rfl : lx = ly := h2
        obtain rfl : hx = hy := h3
        rfl
  have herasecard : ∀ j : I × Bool,
      ((Finset.univ.erase j).card : ℝ) = 2 * (Fintype.card I : ℝ) - 1 := by
    intro j
    have herase : (Finset.univ.erase j).card = 2 * Fintype.card I - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool]
      omega
    rw [herase, Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card I)]
    push_cast
    ring
  have hmult : ∀ j : I × Bool, ∀ s : Finset E,
      (∀ a ∈ s, (L.step a).low = j) →
      (s.card : ℝ) ≤ (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) := by
    intro j s hs
    have hhighne : ∀ a : E, (L.step a).low = j → (L.step a).high ≠ j := by
      intro a ha hhigh
      exact hlowne a (by rw [ha, hhigh])
    have hle : s.card ≤ (T ×ˢ Finset.univ.erase j).card := by
      apply Finset.card_le_card_of_injOn
        (f := fun a => ((L.step a).q.1, (L.step a).high))
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨hT a, hhighne a (hs a ha)⟩
      · intro a ha b hb hab
        have hab' : ((L.step a).q.1, (L.step a).high) =
            ((L.step b).q.1, (L.step b).high) := hab
        have hprime : (L.step a).q.1 = (L.step b).q.1 :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.1) hab'
        have hhigh : (L.step a).high = (L.step b).high :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.2) hab'
        have hlow : (L.step a).low = (L.step b).low := by
          rw [hs a ha, hs b hb]
        exact hlegal.injective (hstepinj _ _ (hqeq a b hprime hlow) hlow hhigh)
    have hleR : (s.card : ℝ) ≤ ((T ×ˢ Finset.univ.erase j).card : ℝ) := by
      exact_mod_cast hle
    rwa [Finset.card_product, Nat.cast_mul, herasecard j] at hleR
  have hbpos : ∀ r : Strip, 0 < r.b := by
    intro r
    linarith only [r.bank, r.clip]
  have hone : ∀ r : Strip, (0 : ℝ) ≤ 1 - Real.exp (-r.ℓ) := by
    intro r
    have h1 : Real.exp (-r.ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [r.pos])
    linarith only [h1]
  have hminus : ∀ i : I, (L.slot (i, true)).moment (-1 / 2) +
      (L.slot (i, false)).moment (-1 / 2) =
      2 * ((L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    have he1 : Real.exp (-L.ret.gap / 2) * Real.exp (-(q.x - L.ret.gap) / 2) =
        Real.exp (-q.x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmomentminus, hmomentminus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp (-(q.x - L.ret.gap) / 2) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ))
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp (-(q.x - L.ret.gap) / 2)) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by ring
      _ = 2 * (q.m * q.b * Real.exp (-q.x / 2) *
            (1 - Real.exp (-q.ℓ))) := by rw [he1]; ring
  have hplus : ∀ i : I, (L.slot (i, true)).moment (1 / 2) +
      (L.slot (i, false)).moment (1 / 2) =
      (1 + Real.exp (-L.ret.gap)) * ((L.slot (i, false)).m *
        (L.slot (i, false)).b * (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2)) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    have he2 : Real.exp (-L.ret.gap / 2) * Real.exp ((q.x - L.ret.gap) / 2) =
        Real.exp (q.x / 2) * Real.exp (-L.ret.gap) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hmomentplus, hmomentplus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp ((q.x - L.ret.gap) / 2) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp ((q.x - L.ret.gap) / 2)) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ := by ring
      _ = (1 + Real.exp (-L.ret.gap)) *
            (q.m * q.b * q.ℓ * Real.exp (q.x / 2)) := by rw [he2]; ring
  have hmasspair : ∀ i : I, (L.slot (i, false)).mass + (L.slot (i, true)).mass =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((L.slot (i, false)).m * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    rw [hmassformula, hmassformula, hpair.ℓ, hpair.m]
    ring
  have hmomemtsum : ∀ a : ℝ, L.moment a =
      ∑ i, ((L.slot (i, true)).moment a + (L.slot (i, false)).moment a) := by
    intro a
    unfold Layout.moment
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
  have hU : L.moment (-1 / 2) = 2 * ∑ i, (L.slot (i, false)).m *
      (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
      Real.exp (-(L.slot (i, false)).x / 2) := by
    rw [hmomemtsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hminus i]
    ring
  have hV : L.moment (1 / 2) = (1 + Real.exp (-L.ret.gap)) *
      ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2) := by
    rw [hmomemtsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hplus i]
  have hcoverexact : L.cover = 2 * (1 + Real.exp (-L.ret.gap)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) := by
    unfold Layout.cover
    rw [hU, hV]
    ring
  have hmassexact : L.mass = (1 + Real.exp (-L.ret.gap / 2)) *
      ∑ i, (L.slot (i, false)).m * (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    have hsum : L.mass =
        ∑ i, ((L.slot (i, true)).mass + (L.slot (i, false)).mass) := by
      unfold Layout.mass
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpairmass := hmasspair i
    linarith only [hpairmass]
  have hppos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
    exact_mod_cast L.ret.p.property.pos
  have hexpsqrt : Real.exp
      (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) =
      Real.sqrt (L.ret.p.val : ℝ) := by
    have hlogp : Conjectures.Bsd.SeedTests.Window.logp L.ret.p =
        Real.log (L.ret.p.val : ℝ) := rfl
    rw [hlogp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hppos]
    congr 1
    ring
  have hAnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).m *
      (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    intro i
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le
      (hbpos _).le) (hone _)
  have hBnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).m *
      (L.slot (i, false)).b * (L.slot (i, false)).ℓ := by
    intro i
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le
      (hbpos _).le) (L.slot (i, false)).pos.le
  have hterm : ∀ i j : I, ((L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      ((L.slot (j, false)).m * (L.slot (j, false)).b *
        (L.slot (j, false)).ℓ * Real.exp ((L.slot (j, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        (((L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        ((L.slot (j, false)).m * (L.slot (j, false)).b *
          (L.slot (j, false)).ℓ)) := by
    intro i j
    have hspan := hlegal.span j i
    have hℓj := (L.slot (j, false)).pos
    have hexple : Real.exp (((L.slot (j, false)).x -
        (L.slot (i, false)).x) / 2) ≤ Real.sqrt (L.ret.p.val : ℝ) := by
      have h1 : Real.exp (((L.slot (j, false)).x -
          (L.slot (i, false)).x) / 2) ≤
          Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hspan, hℓj])
      rwa [hexpsqrt] at h1
    have hexp : Real.exp (-(L.slot (i, false)).x / 2) *
        Real.exp ((L.slot (j, false)).x / 2) =
        Real.exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hAB : (0 : ℝ) ≤ ((L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        ((L.slot (j, false)).m * (L.slot (j, false)).b *
          (L.slot (j, false)).ℓ) :=
      mul_nonneg (hAnonneg i) (hBnonneg j)
    calc ((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ * Real.exp ((L.slot (j, false)).x / 2))
        = (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          (Real.exp (-(L.slot (i, false)).x / 2) *
            Real.exp ((L.slot (j, false)).x / 2)) := by ring
      _ = (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          Real.exp (((L.slot (j, false)).x -
            (L.slot (i, false)).x) / 2) := by rw [hexp]
      _ ≤ (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          Real.sqrt (L.ret.p.val : ℝ) :=
          mul_le_mul_of_nonneg_left hexple hAB
      _ = Real.sqrt (L.ret.p.val : ℝ) *
          (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) := by ring
  have hcross : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ)) := by
    calc (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2))
        = ∑ i, ∑ j, ((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
            ((L.slot (j, false)).m * (L.slot (j, false)).b *
              (L.slot (j, false)).ℓ *
              Real.exp ((L.slot (j, false)).x / 2)) :=
          Finset.sum_mul_sum _ _ _ _
      _ ≤ ∑ i, ∑ j, Real.sqrt (L.ret.p.val : ℝ) *
            (((L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            ((L.slot (j, false)).m * (L.slot (j, false)).b *
              (L.slot (j, false)).ℓ)) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hterm i j
      _ = Real.sqrt (L.ret.p.val : ℝ) *
            ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
  have hAle : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤
      ∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass) := by
    apply Finset.sum_le_sum
    intro i _
    have hm1e : (0 : ℝ) ≤ (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
      mul_nonneg (L.slot (i, false)).weight.le (hone _)
    have hfactor : (L.slot (i, false)).m *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
        (1 + Real.exp (-L.ret.gap / 2)) *
          ((L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
      have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
        (Real.exp_pos _).le
      nlinarith only [hm1e, hexpnn]
    calc (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))
        = (L.slot (i, false)).b * ((L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by ring
      _ ≤ (L.slot (i, false)).b * ((1 + Real.exp (-L.ret.gap / 2)) *
            ((L.slot (i, false)).m *
              (1 - Real.exp (-(L.slot (i, false)).ℓ)))) :=
          mul_le_mul_of_nonneg_left hfactor (hbpos _).le
      _ = (L.slot (i, false)).b *
            ((L.slot (i, false)).mass + (L.slot (i, true)).mass) := by
          rw [hmasspair i]
  have hBsum : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
      (L.slot (i, false)).b * (L.slot (i, false)).ℓ :=
    Finset.sum_nonneg fun i _ => hBnonneg i
  have hstep : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        ((∑ i, (L.slot (i, false)).b *
          ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ)) :=
    hcross.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAle hBsum) (Real.sqrt_nonneg _))
  have hcoeff : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) := by
    have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap) := (Real.exp_pos _).le
    linarith only [hexpnn]
  have hcoverbound : L.cover ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) *
      (∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) := by
    calc L.cover = (2 * (1 + Real.exp (-L.ret.gap))) *
          ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ *
            Real.exp ((L.slot (i, false)).x / 2))) := by
          rw [hcoverexact]; ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap))) *
          (Real.sqrt (L.ret.p.val : ℝ) *
            ((∑ i, (L.slot (i, false)).b *
              ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ))) :=
          mul_le_mul_of_nonneg_left hstep hcoeff
      _ = 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            (∑ i, (L.slot (i, false)).b *
              ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ) := by ring

  have hpairnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).mass +
      (L.slot (i, true)).mass := by
    intro i
    rw [hmasspair i]
    apply mul_nonneg _ (mul_nonneg (L.slot (i, false)).weight.le (hone _))
    have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
      (Real.exp_pos _).le
    linarith only [hexpnn]
  have hmasssum : L.mass = ∑ i, ((L.slot (i, false)).mass +
      (L.slot (i, true)).mass) := by
    rw [hmassexact, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hmasspair i]
  have hchargeB : (∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) ≤
      B * L.mass := by
    calc (∑ i, (L.slot (i, false)).b *
            ((L.slot (i, false)).mass + (L.slot (i, true)).mass))
        ≤ ∑ i, B * ((L.slot (i, false)).mass +
            (L.slot (i, true)).mass) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hB i) (hpairnonneg i)
      _ = B * L.mass := by rw [← Finset.mul_sum, ← hmasssum]
  have hsumK : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) ≤
      K * ∑ i, (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    calc (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ)
        ≤ ∑ i, (L.slot (i, false)).m *
            (K * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
          apply Finset.sum_le_sum
          intro i _
          have hterm := mul_le_mul_of_nonneg_left (hK i)
            (L.slot (i, false)).weight.le
          calc (L.slot (i, false)).m * (L.slot (i, false)).b *
                (L.slot (i, false)).ℓ
              = (L.slot (i, false)).m *
                ((L.slot (i, false)).b * (L.slot (i, false)).ℓ) := by ring
            _ ≤ (L.slot (i, false)).m *
                (K * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := hterm
      _ = K * ∑ i, (L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
  have hchargeK : (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ) ≤ K * L.mass := by
    have hfactor : (0 : ℝ) ≤ 1 + Real.exp (-L.ret.gap / 2) := by
      have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
        (Real.exp_pos _).le
      linarith only [hexpnn]
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (K * ∑ i, (L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) :=
          mul_le_mul_of_nonneg_left hsumK hfactor
      _ = K * L.mass := by rw [hmassexact]; ring

  have hlogp : 0 < Conjectures.Bsd.SeedTests.Window.logp L.ret.p :=
    Conjectures.Bsd.SeedTests.Window.logp_pos L.ret.p
  have hgapdef : L.ret.gap = 2 * (L.ret.k : ℝ) *
      Conjectures.Bsd.SeedTests.Window.logp L.ret.p := rfl
  have hk1 : (1 : ℝ) ≤ (L.ret.k : ℝ) := by exact_mod_cast L.ret.hk
  have hgappos : 0 < L.ret.gap := by
    rw [hgapdef]
    positivity
  have hexple1 : Real.exp (-L.ret.gap / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hgappos])
  have hallB : ∀ j : I × Bool, (L.slot j).b ≤ B := by
    intro j
    obtain ⟨i, ε⟩ := j
    cases ε with
    | false => exact hB i
    | true =>
        have hpair := hlegal.pairs i
        rw [hpair.b]
        exact hB i
  have hallM : ∀ j : I × Bool, (L.slot j).m ≤ M := by
    intro j
    obtain ⟨i, ε⟩ := j
    cases ε with
    | false => exact hM i
    | true =>
        have hpair := hlegal.pairs i
        rw [hpair.m]
        exact (mul_le_of_le_one_right (L.slot (i, false)).weight.le
          hexple1).trans (hM i)
  have hfnonneg : ∀ j : I × Bool, (0 : ℝ) ≤ (L.slot j).m *
      (L.slot j).b * (L.slot j).ℓ := by
    intro j
    exact mul_nonneg (mul_nonneg (L.slot j).weight.le (hbpos _).le)
      (L.slot j).pos.le
  have hsumj : (∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ) =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpair := hlegal.pairs i
    rw [Fintype.sum_bool, hpair.m, hpair.b, hpair.ℓ]
    ring
  have hsumjle : (∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ) ≤
      K * L.mass := by
    rw [hsumj]
    exact hchargeK
  have hstepcharge : (∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have hmb : (L.slot (L.step a).high).m *
        (L.slot (L.step a).high).b ≤ M * B :=
      mul_le_mul (hallM _) (hallB _) (hbpos _).le hMnn
    have hflow := hfnonneg (L.step a).low
    calc 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).high).b *
            (L.slot (L.step a).low).ℓ
        = 24 * (((L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) *
            ((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).low).ℓ)) := by ring
      _ ≤ 24 * ((M * B) * ((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmb hflow) (by norm_num)
      _ = 24 * M * B * ((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) := by
          ring
  have hcardcharge : (∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) ≤
      ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass) := by
    classical
    calc (∑ a, (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)
        = ∑ j, ∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
            (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).low).ℓ :=
          (Finset.sum_fiberwise_of_maps_to
            (g := fun a => (L.step a).low)
            (fun a _ => Finset.mem_univ ((L.step a).low))
            (fun a => (L.slot (L.step a).low).m *
              (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)).symm
      _ ≤ ∑ j, ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
          apply Finset.sum_le_sum
          intro j _
          have hinner : (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j),
              (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
                (L.slot (L.step a).low).ℓ) =
              ((Finset.univ.filter (fun a => (L.step a).low = j)).card : ℝ) *
                ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
            calc (∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
                  (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
                    (L.slot (L.step a).low).ℓ)
                = ∑ _a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
                    (L.slot j).m * (L.slot j).b * (L.slot j).ℓ :=
                  Finset.sum_congr rfl fun a ha => by
                    rw [(Finset.mem_filter.mp ha).2]
              _ = (Finset.univ.filter
                    (fun a => (L.step a).low = j)).card •
                    ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) :=
                  Finset.sum_const _
              _ = ((Finset.univ.filter
                    (fun a => (L.step a).low = j)).card : ℝ) *
                    ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
                  rw [nsmul_eq_mul]
          rw [hinner]
          exact mul_le_mul_of_nonneg_right
            (hmult j _ (fun a ha => (Finset.mem_filter.mp ha).2))
            (hfnonneg j)
      _ = ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ := by
          rw [Finset.mul_sum]
      _ ≤ ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass) :=
          mul_le_mul_of_nonneg_left hsumjle hDnn
  have haggcharge : (∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := by
    have hcoeffnn : (0 : ℝ) ≤ 24 * M * B := by
      have h1 : (0 : ℝ) ≤ M * B := mul_nonneg hMnn hBnn
      linarith only [h1]
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ∑ a, (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ :=
          hstepcharge
      _ ≤ 24 * M * B * (((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass)) :=
          mul_le_mul_of_nonneg_left hcardcharge hcoeffnn
      _ = 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := by ring

  have hCnonneg : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) :=
    mul_nonneg hcoeff (Real.sqrt_nonneg _)
  have hcoverB : L.cover ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) :=
    hcoverbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hchargeB hCnonneg) hBsum)
  have hmassnn : (0 : ℝ) ≤ L.mass := by
    rw [hmasssum]
    exact Finset.sum_nonneg fun i _ => hpairnonneg i
  have hfactorpos : (0 : ℝ) < 1 + Real.exp (-L.ret.gap / 2) := by
    have hexppos : (0 : ℝ) < Real.exp (-L.ret.gap / 2) := Real.exp_pos _
    linarith only [hexppos]
  have hdenμ : (0 : ℝ) < 1 - Real.exp (-μ) := by
    have h1 : Real.exp (-μ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hμpos])
    linarith only [h1]
  have hKle2 : K ≤ W / (1 - Real.exp (-μ)) := by
    rw [hKdef, hWdef, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hℓpos])
      linarith only [h1]
    have hdenle : 1 - Real.exp (-μ) ≤
        1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) ≤ Real.exp (-μ) :=
        Real.exp_le_exp.mpr (by linarith only [hbound i])
      linarith only [h1]
    rw [div_le_iff₀ hden]
    calc |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|
        = (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-μ))) * (1 - Real.exp (-μ)) :=
          (div_mul_cancel₀ _ (ne_of_gt hdenμ)).symm
      _ ≤ (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-μ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_left hdenle
            (div_nonneg (abs_nonneg _) hdenμ.le)
  have haggcharge2M : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMnn)
        hBnn) hDnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := haggcharge
      _ = (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass) * K := by ring
      _ ≤ (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass) * (W / (1 - Real.exp (-μ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := by ring
  have hWnn : (0 : ℝ) ≤ W := by
    rw [hWdef]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKboundnn : (0 : ℝ) ≤ W / (1 - Real.exp (-μ)) :=
    div_nonneg hWnn hdenμ.le
  have hMle : M ≤ ρ * B := by
    rw [hMdef, hBdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact hratio i
  have hcardle : (Fintype.card I : ℝ) ≤ B / β := by
    rw [le_div_iff₀ hβpos]
    calc (Fintype.card I : ℝ) * β = ∑ i : I, β := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ B := by
          rw [hBdef]
          exact Finset.sum_le_sum fun i _ => hfloor i
  have hDle : (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) ≤
      (T.card : ℝ) * (2 * (B / β) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hcardle])
      (by exact_mod_cast Nat.zero_le T.card)
  have hinj : ∃ f : Nat.Primes → I, Set.InjOn f ↑T := by
    refine ⟨fun p => if h : ∃ a, (L.step a).q.1 = p ∧
        (L.step a).low.2 = false then
        (L.step (Classical.choose h)).low.1
      else Classical.choice inferInstance, ?_⟩
    intro p hp q hq hpq
    have hpa := hTreal p (Finset.mem_coe.mp hp)
    have hqb := hTreal q (Finset.mem_coe.mp hq)
    simp only [] at hpq
    rw [dif_pos hpa, dif_pos hqb] at hpq
    have ha := Classical.choose_spec hpa
    have hb := Classical.choose_spec hqb
    have hprime := hlowinj _ _ ha.2 hb.2 hpq
    rw [ha.1, hb.1] at hprime
    exact hprime
  have hinjkeep := hinj
  obtain ⟨f, hf⟩ := hinj
  have hTcardle : T.card ≤ Fintype.card I := by
    have h := Finset.card_le_card_of_injOn f (fun a _ => Finset.mem_univ (f a)) hf
    rwa [Finset.card_univ] at h
  have hTle : (T.card : ℝ) ≤ B / β :=
    le_trans (by exact_mod_cast hTcardle) hcardle
  have hBβnn : (0 : ℝ) ≤ B / β := div_nonneg hBnn hβpos.le
  have hDle2 : (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) ≤
      (B / β) * (2 * (B / β) - 1) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hcardIpos
    exact mul_le_mul hTle (by linarith only [hcardle]) (by linarith only [h1]) hBβnn
  have haggcharge2D : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * (ρ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBnn) hDnn) hKboundnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := haggcharge2M
      _ = (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass) * M := by ring
      _ ≤ (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass) * (ρ * B) :=
          mul_le_mul_of_nonneg_left hMle hfactornn
      _ = 24 * (ρ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := by ring
  have haggcharge2 : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * (ρ * B) * B * (W / (1 - Real.exp (-μ))) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hρnn hBnn)) hBnn) hKboundnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * (ρ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := haggcharge2D
      _ = (24 * (ρ * B) * B * (W / (1 - Real.exp (-μ))) * L.mass) *
          ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) := by ring
      _ ≤ (24 * (ρ * B) * B * (W / (1 - Real.exp (-μ))) * L.mass) *
          ((B / β) * (2 * (B / β) - 1)) :=
          mul_le_mul_of_nonneg_left hDle2 hfactornn
      _ = 24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) * (W / (1 - Real.exp (-μ))) * L.mass := by ring
  have hterm1 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass ≤
      2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B *
        (W / (1 - Real.exp (-μ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * L.mass :=
      mul_nonneg (mul_nonneg hCnonneg hBnn) hmassnn
    calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
          B * K * L.mass
        = (2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) * K := by ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) * (W / (1 - Real.exp (-μ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = 2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * (W / (1 - Real.exp (-μ))) * L.mass := by ring
  have hterm2 : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) hMnn) hBnn) hDnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) * (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        = ((1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)))) * K := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)))) * (W / (1 - Real.exp (-μ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ)))) := by ring
  have hterm2rho : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (ρ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ)))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) hBnn) hDnn) hKboundnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ)))) := hterm2
      _ = ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))))) * M := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ))))) * (ρ * B) :=
          mul_le_mul_of_nonneg_left hMle hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (ρ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ)))) := by ring
  have hterm2floor : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) * (W / (1 - Real.exp (-μ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (ρ * B) * B * (W / (1 - Real.exp (-μ)))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (mul_nonneg hρnn hBnn)) hBnn) hKboundnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (ρ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-μ)))) := hterm2rho
      _ = ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (ρ * B) * B * (W / (1 - Real.exp (-μ))))) *
          ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (ρ * B) * B * (W / (1 - Real.exp (-μ))))) *
          ((B / β) * (2 * (B / β) - 1)) :=
          mul_le_mul_of_nonneg_left hDle2 hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) * (W / (1 - Real.exp (-μ)))) := by ring
  have hcoeff139 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-τ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / τ) * (2 * (Ξ / τ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * γ) := by
    obtain ⟨i0⟩ := _instNE
    have hΛnn140 : (0 : ℝ) ≤ Λ :=
      le_trans hμpos.le (le_trans (hbound i0) (hceil i0))
    have hκnn140 : (0 : ℝ) ≤ κ := le_trans hBnn hbankcap
    have hξnn140 : (0 : ℝ) ≤ ξ := le_trans hκnn140 hκξ
    have hΞnn140 : (0 : ℝ) ≤ Ξ := le_trans hξnn140 hleXi139
    have hΩnn140 : (0 : ℝ) ≤ Ω := le_trans (le_trans hΛnn140 hΛω) hleOm139
    have hΦnn140 : (0 : ℝ) ≤ Φ :=
      le_trans (le_trans (le_trans hρnn hρP) hPφ) hlePhi139
    have hBβge140 : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB140 : β ≤ B := by
      have h1 : (1 : ℝ) * β ≤ B := (le_div_iff₀ hβpos).mp hBβge140
      linarith only [h1]
    have hτΞ140 : τ ≤ Ξ :=
      le_trans hτδ (le_trans (le_trans (le_trans hδβ hβleB140)
        hbankcap) (le_trans hκξ hleXi139))
    have hΞτge140 : (1 : ℝ) ≤ Ξ / τ := by
      have h1 : (1 : ℝ) * τ ≤ Ξ := by linarith only [hτΞ140]
      exact (le_div_iff₀ hτpos).mpr h1
    have hpvalnn140 : (0 : ℝ) ≤ (L.ret.p.val : ℝ) := by positivity
    exact auxRelative140 Ξ Ω Φ τ γ L.ret.gap (L.ret.p.val : ℝ)
      L.mass L.d.N u v y z hΞnn140 hΩnn140 hΦnn140 hτpos hγpos.le
      hΞτge140 hu140 hv140 hpvalnn140 hy140 hmassnn hz140 hN140
      (auxFloor141 Ξ Ω Φ τ γ τf γf u v y z hΞnn140 hΩnn140 hΦnn140
        hτfpos141 hτfle141 hγfle141 hΞτge140
        (le_trans hmassnn hz140) hcoeff141)
  have hcoeffdelta138 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * ξ * ((ω * ξ) / (1 - Real.exp (-τ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (φ * ξ) * ξ *
        ((ξ / τ) * (2 * (ξ / τ) - 1)) * ((ω * ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * γ) := by
    obtain ⟨i0⟩ := _instNE
    have hΛnn139 : (0 : ℝ) ≤ Λ :=
      le_trans hμpos.le (le_trans (hbound i0) (hceil i0))
    have hκnn139 : (0 : ℝ) ≤ κ := le_trans hBnn hbankcap
    have hξnn139 : (0 : ℝ) ≤ ξ := le_trans hκnn139 hκξ
    have hωnn139 : (0 : ℝ) ≤ ω := le_trans hΛnn139 hΛω
    have hφnn139 : (0 : ℝ) ≤ φ := le_trans (le_trans hρnn hρP) hPφ
    have hBβge139 : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB139 : β ≤ B := by
      have h1 : (1 : ℝ) * β ≤ B := (le_div_iff₀ hβpos).mp hBβge139
      linarith only [h1]
    have hτξ139 : τ ≤ ξ :=
      le_trans hτδ (le_trans (le_trans (le_trans hδβ hβleB139)
        hbankcap) hκξ)
    have hξτge139 : (1 : ℝ) ≤ ξ / τ := by
      have h1 : (1 : ℝ) * τ ≤ ξ := by linarith only [hτξ139]
      exact (le_div_iff₀ hτpos).mpr h1
    exact auxUniform139 ξ ω φ Ξ Ω Φ τ γ L.ret.gap
      (L.ret.p.val : ℝ) L.mass L.d.N hξnn139 hωnn139 hφnn139
      hτpos hξτge139 hleXi139 hleOm139 hlePhi139 hmassnn hcoeff139
  have hcoeffgamma137 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * ξ * ((ω * ξ) / (1 - Real.exp (-δ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (φ * ξ) * ξ *
        ((ξ / δ) * (2 * (ξ / δ) - 1)) * ((ω * ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * γ) := by
    obtain ⟨i0⟩ := _instNE
    have hΛnn138 : (0 : ℝ) ≤ Λ :=
      le_trans hμpos.le (le_trans (hbound i0) (hceil i0))
    have hκnn138 : (0 : ℝ) ≤ κ := le_trans hBnn hbankcap
    have hξnn138 : (0 : ℝ) ≤ ξ := le_trans hκnn138 hκξ
    have hωnn138 : (0 : ℝ) ≤ ω := le_trans hΛnn138 hΛω
    have hφnn138 : (0 : ℝ) ≤ φ := le_trans (le_trans hρnn hρP) hPφ
    have hdenτ138 : (0 : ℝ) < 1 - Real.exp (-τ) := by
      have h1 : Real.exp (-τ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
      linarith only [h1]
    have hdenle138 : 1 - Real.exp (-τ) ≤ 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) ≤ Real.exp (-τ) :=
        Real.exp_le_exp.mpr (by linarith only [hτδ])
      linarith only [h1]
    have hquot138 : (ω * ξ) / (1 - Real.exp (-δ)) ≤
        (ω * ξ) / (1 - Real.exp (-τ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hdenτ138 hdenle138)
        (mul_nonneg hωnn138 hξnn138)
    have hquotnn138 : (0 : ℝ) ≤ (ω * ξ) / (1 - Real.exp (-δ)) :=
      div_nonneg (mul_nonneg hωnn138 hξnn138)
        (hdenτ138.trans_le hdenle138).le
    have hξδτ138 : ξ / δ ≤ ξ / τ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hτpos hτδ) hξnn138
    have hBβge138 : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB138 : β ≤ B := by
      have h1 : (1 : ℝ) * β ≤ B := (le_div_iff₀ hβpos).mp hBβge138
      linarith only [h1]
    have hδξ138 : δ ≤ ξ :=
      le_trans (le_trans (le_trans hδβ hβleB138) hbankcap) hκξ
    have hξδge138 : (1 : ℝ) ≤ ξ / δ := by
      have h1 : (1 : ℝ) * δ ≤ ξ := by linarith only [hδξ138]
      exact (le_div_iff₀ hδpos).mpr h1
    have hquadnn138 : (0 : ℝ) ≤ (ξ / δ) * (2 * (ξ / δ) - 1) :=
      mul_nonneg (by linarith only [hξδge138])
        (by linarith only [hξδge138])
    have hquad138 : (ξ / δ) * (2 * (ξ / δ) - 1) ≤
        (ξ / τ) * (2 * (ξ / τ) - 1) :=
      mul_le_mul hξδτ138 (by linarith only [hξδτ138])
        (by linarith only [hξδge138])
        (by linarith only [hξδge138, hξδτ138])
    have hCξnn138 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * ξ :=
      mul_nonneg hCnonneg hξnn138
    have hfirst138 : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * ξ *
          ((ω * ξ) / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * ξ *
          ((ω * ξ) / (1 - Real.exp (-τ))) * L.mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquot138 hCξnn138) hmassnn
    have hpre138 : (0 : ℝ) ≤ 24 * (φ * ξ) * ξ :=
      mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hφnn138 hξnn138)) hξnn138
    have hsecond138 : (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (φ * ξ) * ξ * ((ξ / δ) * (2 * (ξ / δ) - 1)) *
            ((ω * ξ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (φ * ξ) * ξ *
          ((ξ / τ) * (2 * (ξ / τ) - 1)) *
            ((ω * ξ) / (1 - Real.exp (-τ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul
          (mul_le_mul_of_nonneg_left hquad138 hpre138)
          hquot138 hquotnn138
          (mul_nonneg hpre138 (le_trans hquadnn138 hquad138)))
        hfactorpos.le
    linarith only [hfirst138, hsecond138, hcoeffdelta138]
  have hNnn : (0 : ℝ) ≤ 2 - 2 / (L.d.N : ℝ) := by
    by_cases hN0 : L.d.N = 0
    · rw [hN0]
      norm_num
    · have hN1 : (1 : ℝ) ≤ (L.d.N : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN0
      have h2N : 2 / (L.d.N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [hN1])]
        linarith only [hN1]
      linarith only [h2N]
  have hcoeffceil136 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * ξ * ((ω * ξ) / (1 - Real.exp (-δ))) *
        L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (φ * ξ) * ξ *
        ((ξ / δ) * (2 * (ξ / δ) - 1)) * ((ω * ξ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) :=
    le_trans hcoeffgamma137
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hγg hNnn) hfactorpos.le)
  have hcoefffloor : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * κ * ((Λ * κ) / (1 - Real.exp (-δ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * κ) * κ *
        ((κ / δ) * (2 * (κ / δ) - 1)) * ((Λ * κ) / (1 - Real.exp (-δ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΛnn : (0 : ℝ) ≤ Λ :=
      le_trans hμpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ P := le_trans hρnn hρP
    have hκnn : (0 : ℝ) ≤ κ := le_trans hBnn hbankcap
    have hξnn : (0 : ℝ) ≤ ξ := le_trans hκnn hκξ
    have hωnn : (0 : ℝ) ≤ ω := le_trans hΛnn hΛω
    have hφnn : (0 : ℝ) ≤ φ := le_trans hPnn hPφ
    have hdenδ : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hBβge : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hβleB : β ≤ B := by
      have h1 : (1 : ℝ) * β ≤ B := (le_div_iff₀ hβpos).mp hBβge
      linarith only [h1]
    have hδκ : δ ≤ κ := le_trans (le_trans hδβ hβleB) hbankcap
    have hκδge : (1 : ℝ) ≤ κ / δ := by
      have h1 : (1 : ℝ) * δ ≤ κ := by linarith only [hδκ]
      exact (le_div_iff₀ hδpos).mpr h1
    have hξδ : κ / δ ≤ ξ / δ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hκξ (inv_nonneg.mpr hδpos.le)
    have hquadκnn : (0 : ℝ) ≤ (κ / δ) * (2 * (κ / δ) - 1) :=
      mul_nonneg (by linarith only [hκδge]) (by linarith only [hκδge])
    have hquadξnn : (0 : ℝ) ≤ (ξ / δ) * (2 * (ξ / δ) - 1) :=
      mul_nonneg (by linarith only [hκδge, hξδ])
        (by linarith only [hκδge, hξδ])
    have hquad : (κ / δ) * (2 * (κ / δ) - 1) ≤
        (ξ / δ) * (2 * (ξ / δ) - 1) :=
      mul_le_mul hξδ (by linarith only [hξδ])
        (by linarith only [hκδge]) (by linarith only [hκδge, hξδ])
    have hquot : (Λ * κ) / (1 - Real.exp (-δ)) ≤
        (ω * ξ) / (1 - Real.exp (-δ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hΛω hκξ hκnn hωnn) (inv_nonneg.mpr hdenδ.le)
    have hquotκnn : (0 : ℝ) ≤ (Λ * κ) / (1 - Real.exp (-δ)) :=
      div_nonneg (mul_nonneg hΛnn hκnn) hdenδ.le
    have hCξnn : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * ξ :=
      mul_nonneg hCnonneg hξnn
    have hfirst136 : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * κ *
          ((Λ * κ) / (1 - Real.exp (-δ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * ξ *
          ((ω * ξ) / (1 - Real.exp (-δ))) * L.mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hκξ hCnonneg)
          hquot hquotκnn hCξnn) hmassnn
    have hPκ : P * κ ≤ φ * ξ := mul_le_mul hPφ hκξ hκnn hφnn
    have hpreφnn : (0 : ℝ) ≤ 24 * (φ * ξ) :=
      mul_nonneg (by norm_num) (mul_nonneg hφnn hξnn)
    have hpre : 24 * (P * κ) * κ ≤ 24 * (φ * ξ) * ξ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPκ (by norm_num))
        hκξ hκnn hpreφnn
    have hpreξnn : (0 : ℝ) ≤ 24 * (φ * ξ) * ξ :=
      mul_nonneg hpreφnn hξnn
    have hsecond136 : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * κ) * κ *
          ((κ / δ) * (2 * (κ / δ) - 1)) * ((Λ * κ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (φ * ξ) * ξ *
          ((ξ / δ) * (2 * (ξ / δ) - 1)) * ((ω * ξ) / (1 - Real.exp (-δ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul
          (mul_le_mul hpre hquad hquadκnn hpreξnn)
          hquot hquotκnn (mul_nonneg hpreξnn hquadξnn))
        hfactorpos.le
    linarith only [hfirst136, hsecond136, hcoeffceil136]
  have hcoeffcap : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * κ * ((Λ * κ) / (1 - Real.exp (-ν))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * κ) * κ *
        ((κ / β) * (2 * (κ / β) - 1)) * ((Λ * κ) / (1 - Real.exp (-ν)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΛnn : (0 : ℝ) ≤ Λ :=
      le_trans hμpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ P := le_trans hρnn hρP
    have hκnn : (0 : ℝ) ≤ κ := le_trans hBnn hbankcap
    have hdenδ : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have h1 : Real.exp (-δ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
      linarith only [h1]
    have hdenν : (0 : ℝ) < 1 - Real.exp (-ν) := by
      have h1 : Real.exp (-ν) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hνpos])
      linarith only [h1]
    have hdenle : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-ν) := by
      have h1 : Real.exp (-ν) ≤ Real.exp (-δ) :=
        Real.exp_le_exp.mpr (by linarith only [hδν])
      linarith only [h1]
    have hquotδ : (Λ * κ) / (1 - Real.exp (-ν)) ≤
        (Λ * κ) / (1 - Real.exp (-δ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ hdenδ hdenle) (mul_nonneg hΛnn hκnn)
    have hquotνnn : (0 : ℝ) ≤ (Λ * κ) / (1 - Real.exp (-ν)) :=
      div_nonneg (mul_nonneg hΛnn hκnn) hdenν.le
    have hBβge : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hκβge : (1 : ℝ) ≤ κ / β := by
      have h1 : B / β ≤ κ / β := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hbankcap
          (inv_nonneg.mpr hβpos.le)
      linarith only [hBβge, h1]
    have hκδ : κ / β ≤ κ / δ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ hδpos hδβ) hκnn
    have hquadβnn : (0 : ℝ) ≤ (κ / β) * (2 * (κ / β) - 1) :=
      mul_nonneg (by linarith only [hκβge]) (by linarith only [hκβge])
    have hquadδ : (κ / β) * (2 * (κ / β) - 1) ≤
        (κ / δ) * (2 * (κ / δ) - 1) :=
      mul_le_mul hκδ (by linarith only [hκδ])
        (by linarith only [hκβge]) (by linarith only [hκβge, hκδ])
    have hpreκnn : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * κ :=
      mul_nonneg hCnonneg hκnn
    have hfirstδ : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * κ *
          ((Λ * κ) / (1 - Real.exp (-ν))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * κ *
          ((Λ * κ) / (1 - Real.exp (-δ))) * L.mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquotδ hpreκnn) hmassnn
    have hpre24nn : (0 : ℝ) ≤ 24 * (P * κ) * κ :=
      mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hPnn hκnn)) hκnn
    have hquadδnn : (0 : ℝ) ≤ (κ / δ) * (2 * (κ / δ) - 1) :=
      le_trans hquadβnn hquadδ
    have hsecondδ : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * κ) * κ *
          ((κ / β) * (2 * (κ / β) - 1)) * ((Λ * κ) / (1 - Real.exp (-ν)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * κ) * κ *
          ((κ / δ) * (2 * (κ / δ) - 1)) * ((Λ * κ) / (1 - Real.exp (-δ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul
          (mul_le_mul_of_nonneg_left hquadδ hpre24nn)
          hquotδ hquotνnn (mul_nonneg hpre24nn hquadδnn))
        hfactorpos.le
    linarith only [hfirstδ, hsecondδ, hcoefffloor]
  have hcoeffctrl : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * ((Λ * B) / (1 - Real.exp (-ν))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * B) * B *
        ((B / β) * (2 * (B / β) - 1)) * ((Λ * B) / (1 - Real.exp (-ν)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΛnn : (0 : ℝ) ≤ Λ :=
      le_trans hμpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ P := le_trans hρnn hρP
    have hκnn : (0 : ℝ) ≤ κ := le_trans hBnn hbankcap
    have hdenν : (0 : ℝ) < 1 - Real.exp (-ν) := by
      have h1 : Real.exp (-ν) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hνpos])
      linarith only [h1]
    have hquotκ : (Λ * B) / (1 - Real.exp (-ν)) ≤
        (Λ * κ) / (1 - Real.exp (-ν)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbankcap hΛnn)
        (inv_nonneg.mpr hdenν.le)
    have hquotBnn : (0 : ℝ) ≤ (Λ * B) / (1 - Real.exp (-ν)) :=
      div_nonneg (mul_nonneg hΛnn hBnn) hdenν.le
    have hBβge : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hκβ : B / β ≤ κ / β := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hbankcap
        (inv_nonneg.mpr hβpos.le)
    have hquadBnn : (0 : ℝ) ≤ (B / β) * (2 * (B / β) - 1) :=
      mul_nonneg (by linarith only [hBβge]) (by linarith only [hBβge])
    have hquadκ : (B / β) * (2 * (B / β) - 1) ≤
        (κ / β) * (2 * (κ / β) - 1) :=
      mul_le_mul hκβ (by linarith only [hκβ])
        (by linarith only [hBβge]) (by linarith only [hBβge, hκβ])
    have hfirstκ : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Λ * B) / (1 - Real.exp (-ν))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * κ *
          ((Λ * κ) / (1 - Real.exp (-ν))) * L.mass := by
      calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            B * ((Λ * B) / (1 - Real.exp (-ν))) * L.mass
          = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Λ * B) / (1 - Real.exp (-ν))) := by ring
        _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * κ * L.mass) *
              ((Λ * κ) / (1 - Real.exp (-ν))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbankcap hCnonneg) hmassnn)
              hquotκ hquotBnn
              (mul_nonneg (mul_nonneg hCnonneg hκnn) hmassnn)
        _ = 2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * κ *
              ((Λ * κ) / (1 - Real.exp (-ν))) * L.mass := by ring
    have hstep1 : 24 * (P * B) ≤ 24 * (P * κ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbankcap hPnn) (by norm_num)
    have hstep2 : 24 * (P * B) * B ≤ 24 * (P * κ) * κ :=
      mul_le_mul hstep1 hbankcap hBnn
        (mul_nonneg (by norm_num) (mul_nonneg hPnn hκnn))
    have hstep3 : 24 * (P * B) * B * ((B / β) * (2 * (B / β) - 1)) ≤
        24 * (P * κ) * κ * ((κ / β) * (2 * (κ / β) - 1)) :=
      mul_le_mul hstep2 hquadκ hquadBnn
        (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg hPnn hκnn)) hκnn)
    have hstep4 : 24 * (P * B) * B * ((B / β) * (2 * (B / β) - 1)) *
          ((Λ * B) / (1 - Real.exp (-ν))) ≤
        24 * (P * κ) * κ * ((κ / β) * (2 * (κ / β) - 1)) *
          ((Λ * κ) / (1 - Real.exp (-ν))) :=
      mul_le_mul hstep3 hquotκ hquotBnn
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg hPnn hκnn)) hκnn)
          (mul_nonneg (by linarith only [hBβge, hκβ])
            (by linarith only [hBβge, hκβ])))
    have hsecondκ : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * B) * B *
          ((B / β) * (2 * (B / β) - 1)) * ((Λ * B) / (1 - Real.exp (-ν)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * κ) * κ *
          ((κ / β) * (2 * (κ / β) - 1)) * ((Λ * κ) / (1 - Real.exp (-ν)))) :=
      mul_le_mul_of_nonneg_left hstep4 hfactorpos.le
    linarith only [hfirstκ, hsecondκ, hcoeffcap]
  have hcoeffceil : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * ((Λ * B) / (1 - Real.exp (-μ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (ρ * B) * B *
        ((B / β) * (2 * (B / β) - 1)) * ((Λ * B) / (1 - Real.exp (-μ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    obtain ⟨i0⟩ := _instNE
    have hΛnn : (0 : ℝ) ≤ Λ :=
      le_trans hμpos.le (le_trans (hbound i0) (hceil i0))
    have hPnn : (0 : ℝ) ≤ P := le_trans hρnn hρP
    have hdenν : (0 : ℝ) < 1 - Real.exp (-ν) := by
      have h1 : Real.exp (-ν) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hνpos])
      linarith only [h1]
    have hdenle : 1 - Real.exp (-ν) ≤ 1 - Real.exp (-μ) := by
      have h1 : Real.exp (-μ) ≤ Real.exp (-ν) :=
        Real.exp_le_exp.mpr (by linarith only [hνμ])
      linarith only [h1]
    have hquotν : (Λ * B) / (1 - Real.exp (-μ)) ≤
        (Λ * B) / (1 - Real.exp (-ν)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hdenν hdenle)
        (mul_nonneg hΛnn hBnn)
    have hquotμnn : (0 : ℝ) ≤ (Λ * B) / (1 - Real.exp (-μ)) :=
      div_nonneg (mul_nonneg hΛnn hBnn) hdenμ.le
    have hBβge : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hquadnn : (0 : ℝ) ≤ (B / β) * (2 * (B / β) - 1) :=
      mul_nonneg (by linarith only [hBβge]) (by linarith only [hBβge])
    have hfirstν : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Λ * B) / (1 - Real.exp (-μ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Λ * B) / (1 - Real.exp (-ν))) * L.mass := by
      calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            B * ((Λ * B) / (1 - Real.exp (-μ))) * L.mass
          = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Λ * B) / (1 - Real.exp (-μ))) := by ring
        _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Λ * B) / (1 - Real.exp (-ν))) :=
            mul_le_mul_of_nonneg_left hquotν
              (mul_nonneg (mul_nonneg hCnonneg hBnn) hmassnn)
        _ = 2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B *
              ((Λ * B) / (1 - Real.exp (-ν))) * L.mass := by ring
    have hstep1 : 24 * (ρ * B) ≤ 24 * (P * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hρP hBnn) (by norm_num)
    have hstep2 : 24 * (ρ * B) * B ≤ 24 * (P * B) * B :=
      mul_le_mul_of_nonneg_right hstep1 hBnn
    have hstep3 : 24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) ≤
        24 * (P * B) * B * ((B / β) * (2 * (B / β) - 1)) :=
      mul_le_mul_of_nonneg_right hstep2 hquadnn
    have hstep4 : 24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) *
          ((Λ * B) / (1 - Real.exp (-μ))) ≤
        24 * (P * B) * B * ((B / β) * (2 * (B / β) - 1)) *
          ((Λ * B) / (1 - Real.exp (-ν))) :=
      mul_le_mul hstep3 hquotν hquotμnn
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg hPnn hBnn)) hBnn) hquadnn)
    have hsecondν : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (ρ * B) * B *
          ((B / β) * (2 * (B / β) - 1)) * ((Λ * B) / (1 - Real.exp (-μ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (P * B) * B *
          ((B / β) * (2 * (B / β) - 1)) * ((Λ * B) / (1 - Real.exp (-ν)))) :=
      mul_le_mul_of_nonneg_left hstep4 hfactorpos.le
    linarith only [hfirstν, hsecondν, hcoeffctrl]
  have hWceil : W ≤ Λ * B := by
    rw [hWdef, hBdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hbpos : (0 : ℝ) < (L.slot (i, false)).b := by
      linarith only [(L.slot (i, false)).bank, (L.slot (i, false)).clip]
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    rw [abs_mul, abs_of_pos hbpos, abs_of_pos hℓpos]
    calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
        ≤ (L.slot (i, false)).b * Λ :=
          mul_le_mul_of_nonneg_left (hceil i) hbpos.le
      _ = Λ * (L.slot (i, false)).b := by ring
  have hquotle : W / (1 - Real.exp (-μ)) ≤
      (Λ * B) / (1 - Real.exp (-μ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hWceil (inv_nonneg.mpr hdenμ.le)
  have hcoeffcond : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * (W / (1 - Real.exp (-μ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (ρ * B) * B *
        ((B / β) * (2 * (B / β) - 1)) * (W / (1 - Real.exp (-μ)))) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    have hBβge : (1 : ℝ) ≤ B / β :=
      le_trans (by exact_mod_cast hcardIpos) hcardle
    have hquadnn : (0 : ℝ) ≤ (B / β) * (2 * (B / β) - 1) :=
      mul_nonneg (by linarith only [hBβge]) (by linarith only [hBβge])
    have hfirst : 2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B * (W / (1 - Real.exp (-μ))) * L.mass ≤
        2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B *
          ((Λ * B) / (1 - Real.exp (-μ))) * L.mass := by
      calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            B * (W / (1 - Real.exp (-μ))) * L.mass
          = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              (W / (1 - Real.exp (-μ))) := by ring
        _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) *
              ((Λ * B) / (1 - Real.exp (-μ))) :=
            mul_le_mul_of_nonneg_left hquotle
              (mul_nonneg (mul_nonneg hCnonneg hBnn) hmassnn)
        _ = 2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B *
              ((Λ * B) / (1 - Real.exp (-μ))) * L.mass := by ring
    have hsecond : (1 + Real.exp (-L.ret.gap / 2)) * (24 * (ρ * B) * B *
          ((B / β) * (2 * (B / β) - 1)) * (W / (1 - Real.exp (-μ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * (24 * (ρ * B) * B *
          ((B / β) * (2 * (B / β) - 1)) * ((Λ * B) / (1 - Real.exp (-μ)))) := by
      apply mul_le_mul_of_nonneg_left _ hfactorpos.le
      calc 24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) *
            (W / (1 - Real.exp (-μ)))
          = (24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1))) *
              (W / (1 - Real.exp (-μ))) := by ring
        _ ≤ (24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1))) *
              ((Λ * B) / (1 - Real.exp (-μ))) :=
            mul_le_mul_of_nonneg_left hquotle
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg hρnn hBnn)) hBnn) hquadnn)
        _ = 24 * (ρ * B) * B * ((B / β) * (2 * (B / β) - 1)) *
              ((Λ * B) / (1 - Real.exp (-μ))) := by ring
    linarith only [hfirst, hsecond, hcoeffceil]
  have hcoeffcondK : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    linarith only [hterm1, hterm2floor, hcoeffcond]
  have hcovercharge : (1 + Real.exp (-L.ret.gap / 2)) * L.cover ≤
      2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
        B * K * L.mass * L.mass := by
    calc (1 + Real.exp (-L.ret.gap / 2)) * L.cover
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
            (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass) *
              (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
                (L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_left hcoverB hfactorpos.le
      _ = (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass)) *
            ((1 + Real.exp (-L.ret.gap / 2)) *
              (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
                (L.slot (i, false)).ℓ)) := by ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass)) *
            (K * L.mass) :=
          mul_le_mul_of_nonneg_left hchargeK
            (mul_nonneg hCnonneg (mul_nonneg hBnn hmassnn))
      _ = 2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass := by
          ring
  have hrewardcharge : (1 + Real.exp (-L.ret.gap / 2)) *
        |L.reward R χ| ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) :=
    mul_le_mul_of_nonneg_left hreward hfactorpos.le
  have hdebit : L.debit G = (2 - 2 / L.d.N) * G.g * L.mass := by
    unfold Layout.debit
    rw [hrank]
    simp

  have hnumeric : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((2 - 2 / L.d.N) * G.g * L.mass) := by
    have hcoeffmass := mul_le_mul_of_nonneg_right hcoeffcondK hmassnn
    have haggfactor : (1 + Real.exp (-L.ret.gap / 2)) *
          (∑ a, 24 * (L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
        (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass) :=
      mul_le_mul_of_nonneg_left haggcharge hfactorpos.le
    have heq1 : (2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass +
        (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)) * L.mass =
        2 * (1 + Real.exp (-L.ret.gap)) *
          Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass +
        (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass) := by ring
    have heq2 : ((1 + Real.exp (-L.ret.gap / 2)) *
          ((2 - 2 / L.d.N) * G.g)) * L.mass =
        (1 + Real.exp (-L.ret.gap / 2)) *
          ((2 - 2 / L.d.N) * G.g * L.mass) := by ring
    rw [heq1, heq2] at hcoeffmass
    linarith only [hcoeffmass, haggfactor]

  have hmain : L.cover + |L.reward R χ| ≤ L.debit G := by
    apply le_of_mul_le_mul_left _ hfactorpos
    calc (1 + Real.exp (-L.ret.gap / 2)) *
            (L.cover + |L.reward R χ|)
        = (1 + Real.exp (-L.ret.gap / 2)) * L.cover +
            (1 + Real.exp (-L.ret.gap / 2)) * |L.reward R χ| := by rw [mul_add]
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
              Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass * L.mass) +
            (1 + Real.exp (-L.ret.gap / 2)) *
              (∑ a, 24 * (L.slot (L.step a).low).m *
                (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
                (L.slot (L.step a).high).b *
                (L.slot (L.step a).low).ℓ) :=
          by linarith only [hcovercharge, hrewardcharge]
      _ ≤ (1 + Real.exp (-L.ret.gap / 2)) *
            ((2 - 2 / L.d.N) * G.g * L.mass) := hnumeric
      _ = (1 + Real.exp (-L.ret.gap / 2)) * L.debit G := by rw [hdebit]
  have hcovernn : (0 : ℝ) ≤ L.cover := by
    rw [hcoverexact]
    have hUnn : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hAnonneg i) (Real.exp_pos _).le
    have hVnn : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hBnonneg i) (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg hcoeff hUnn) hVnn
  refine ⟨hKle2, hMle, hcardle, hTle, hinjkeep, haggcharge2, hmain, ?_, hcovernn, hWceil, hρP, hνμ, hbankcap, hδβ, hδν, hκξ, hΛω, hPφ, hγpos, hγg, hτpos, hτδ, hleXi139, hleOm139, hlePhi139, hu140, hv140, hy140, hz140, hN140, hτfpos141, hτfle141, hγfpos141, hγfle141⟩
  have hre : L.reward R χ ≤ |L.reward R χ| := le_abs_self _
  linarith only [hre, hcovernn, hmain]
