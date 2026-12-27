import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WindowTranslate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

/-! Applying the upper sieve to growing regions in dimension four. -/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Sieve
open Quartic7.Field Supply Semi Orders

private lemma lower_log {α β : ℝ} (hα : 0 < α) (hab : α < β) :
    ∀ᶠ Y : ℝ in atTop, α * log Y ≤ log (⌊Y^β⌋₊ : ℕ) := by
  filter_upwards [cost_power hab 2,eventually_ge_atTop (1:ℝ)] with Y hY h₁
  have hpos : 0 < Y := zero_lt_one.trans_le h₁
  have hv : 1 ≤ Y^α := one_le_rpow h₁ hα.le
  rw [← log_rpow hpos]
  apply log_le_log (by positivity)
  linarith only [hv,hY,Nat.lt_floor_add_one (Y^β)]

private lemma index_bound {m Y μ β γ : ℝ} (h : μ + 2*β ≤ 4*γ)
    (hy : 1 ≤ Y) (hm : 0 ≤ m) (hm' : m ≤ Y^μ) :
    m * (⌊Y^β⌋₊:ℝ)^2 ≤ (Y^γ)^4 := by
  have hy' := zero_lt_one.trans_le hy
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b := Y^μ * (Y^β)^2) (by gcongr) ?_
  rw [← rpow_mul_natCast hy'.le,← rpow_mul_natCast hy'.le,← rpow_add hy']
  apply rpow_le_rpow_of_exponent_le hy
  push_cast
  linarith

private lemma limit_cost {A B c Y γ β d V : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hc : 0 < c) (hy : 0 < Y) (hl : c * Y^d ≤ V)
    (he : (200000*A*B/c) * Y^(3+γ+β*0.000003) ≤ Y^d) :
    A*Y^3*Y^γ * (B * (⌊Y^β⌋₊:ℝ)^(0.000003:ℝ)) ≤ 0.000005 * V := by
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b:= A*Y^3*Y^γ * (B * (Y^β)^(0.000003:ℝ))) (by gcongr) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hc,rpow_add hy,rpow_add hy,rpow_mul hy.le β,
    rpow_ofNat] at he
  linarith only [hl,he]

theorem uniform_sieve {α β μ γ d : ℝ} (hα : 0 < α) (hab : α < β)
    (hγ : 0 < γ) (hg : γ < 1) (hi : μ + 2*β ≤ 4*γ)
    (herr : 3 + γ + β*0.000003 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A c : ℝ, 0 < A → 0 < c →
    ∀ᶠ Y : ℝ in atTop, A * Y^γ ≤ Y ∧
    ∀ M : Level, 0 < M → (idx M:ℝ) ≤ Y^μ →
    ∀ (s : Finset Quad) (V : ℝ), c*Y^d ≤ V → Uniform C (Y^γ) s V (A*Y^3*Y^γ) →
    ∀ (r : Residue.Ring M) (P : Finset Quad),
      (∀ x ∈ P, x ∈ s ∧ Residue.res M x = r ∧ good x ∧ Y^β < nval x) →
      (P.card:ℝ) * phiK M * (0.999999 * dedekindZeta_residue K * (α * log Y)) ≤
        1.000005 * V := by
  obtain ⟨C,hC,hw⟩ := to_window
  obtain ⟨B,hB,hb⟩ := window_sieve
  have htend := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (hα.trans hab))
  refine ⟨C,hC,?_⟩
  intro A c hA hc
  filter_upwards [htend.eventually hb,cost_power hg A,
    cost_power herr (200000*A*B/c),lower_log hα hab,eventually_ge_atTop (1:ℝ)]
    with Y hY htranslate he hl h₁
  rw [rpow_one] at htranslate
  refine ⟨htranslate,?_⟩
  intro M hm hm' s V hv hu r P hP
  simp only [Function.comp_apply] at hY
  have hpos := zero_lt_one.trans_le h₁
  have hvol : 0 ≤ V := le_trans (by positivity) hv
  have hw' := hw hm (one_le_rpow h₁ hγ.le) (index_bound hi h₁ (by positivity) hm') hu
  have hcount := hY M hm _ _ _ hvol (by positivity) hw' r P (by
    intro x hx
    obtain ⟨hs,hr,hg,hn⟩ := hP x hx
    exact ⟨hs,hr,hg,Nat.floor_lt (by positivity) |>.mpr hn⟩)
  have hk := dedekindZeta_residue_pos K
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 0.999999 * dedekindZeta_residue K)) (by positivity)) ?_
  refine hcount.trans ?_
  have herr' := limit_cost hA hB hc hpos hv he
  linarith only [herr']

end Quartic7.Sieve
