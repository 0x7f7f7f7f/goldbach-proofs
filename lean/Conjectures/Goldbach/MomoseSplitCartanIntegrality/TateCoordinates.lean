import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.Filter.AtTopBot.Ring
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateParameter
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TateCoordinates in the Goldbach archive (Apache-2.0).

section TateTateCurveParametrization

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/Parametrization.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Tate parametrization: coordinate series `X(u)`, `Y(u)` and their convergence

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), Tate's
analytic parametrization of the curve `E_q` sends a point `u : Kˣ` to the affine point
`(X(u), Y(u))`, where (Silverman, *Advanced Topics*, Ch. V, Thm 3.1)
```
X q u = ∑' n : ℤ, qⁿ u / (1 - qⁿ u)²  - 2 s₁(q),
Y q u = ∑' n : ℤ, (qⁿ u)² / (1 - qⁿ u)³ + s₁(q),
```
with `sₖ(q)` the Eisenstein-type series of `TateCurvesTheta/TateCurve/Weierstrass.lean`.

This file fixes that normalization, defines the general terms `Xterm`, `Yterm` and the
coordinate functions `X`, `Y`, and proves the two defining series are unconditionally
`Summable` over a complete nonarchimedean field. This is the analytic-convergence foundation
for the full parametrization isomorphism `Kˣ/qᶻ ≅ E_q(K)`, whose hard core (the Weierstrass
equation for `(X(u), Y(u))` and the group isomorphism) is developed in a sibling file.

## Convergence

As in the theta-series issue, convergence needs completeness (`[CompleteSpace K]`) and the
ultrametric triangle inequality (`[IsUltrametricDist K]`) on top of the metric datum of a
`TateParameter`; these are added locally with a seam comment. In a complete nonarchimedean
group a family is summable as soon as its terms tend to zero along `cofinite`
(`NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero`), and here the term norm decays on
both ends of `ℤ`: writing `x = qⁿ u` with `‖x‖ = ‖q‖ⁿ ‖u‖`, the ultrametric isosceles law gives
`‖1 - x‖ = max 1 ‖x‖`, so
```
‖Xterm n‖ = ‖x‖ / (max 1 ‖x‖)²  =  ‖x‖       (‖x‖ < 1),   ‖x‖⁻¹  (‖x‖ > 1),
‖Yterm n‖ = ‖x‖² / (max 1 ‖x‖)³ =  ‖x‖²      (‖x‖ < 1),   ‖x‖⁻¹  (‖x‖ > 1).
```
Since `‖x‖ = ‖q‖ⁿ ‖u‖ → 0` as `n → +∞` and `→ +∞` as `n → -∞` (`0 < ‖q‖ < 1`), both term
norms tend to `0` on `atTop` and on `atBot`, i.e. on all of `cofinite = atBot ⊔ atTop`. (The
single index — if any — with `‖x‖ = 1` is irrelevant to a cofinite limit.)

## Main definitions

* `TateCurvesTheta.TateParameter.Xterm`, `TateParameter.Yterm`: the general terms of the
  coordinate series.
* `TateCurvesTheta.TateParameter.X`, `TateParameter.Y`: the Tate coordinate functions.

## Main results

* `TateParameter.norm_one_sub_of_norm_ne_one`: `‖1 - x‖ = max 1 ‖x‖` when `‖x‖ ≠ 1`.
* `TateParameter.one_sub_qzpow_mul_ne_zero`: `1 - qⁿ u ≠ 0` for `u ∉ qᶻ`.
* `TateParameter.Xterm_summable`, `TateParameter.Yterm_summable`: the coordinate series
  converge over a complete nonarchimedean field.
* `TateParameter.X_q_smul`, `TateParameter.Y_q_smul`: `q`-periodicity of the coordinate
  functions, `X(q·u) = X(u)` and `Y(q·u) = Y(u)` — the invariance that makes the Tate
  parametrization descend to the analytic quotient `Kˣ/qᶻ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
-/

open Filter Topology

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K)

/-- The general term `qⁿ u / (1 - qⁿ u)²` of the `X`-coordinate series, indexed by `n : ℤ`. -/
def Xterm (u : Kˣ) (n : ℤ) : K :=
  (t.q : K) ^ n * (u : K) / (1 - (t.q : K) ^ n * (u : K)) ^ 2

/-- The general term `(qⁿ u)² / (1 - qⁿ u)³` of the `Y`-coordinate series, indexed by `n : ℤ`. -/
def Yterm (u : Kˣ) (n : ℤ) : K :=
  ((t.q : K) ^ n * (u : K)) ^ 2 / (1 - (t.q : K) ^ n * (u : K)) ^ 3

@[simp] lemma Xterm_apply (u : Kˣ) (n : ℤ) :
    t.Xterm u n = (t.q : K) ^ n * (u : K) / (1 - (t.q : K) ^ n * (u : K)) ^ 2 := rfl

@[simp] lemma Yterm_apply (u : Kˣ) (n : ℤ) :
    t.Yterm u n = ((t.q : K) ^ n * (u : K)) ^ 2 / (1 - (t.q : K) ^ n * (u : K)) ^ 3 := rfl

/-- The **Tate `X`-coordinate** `X q u = ∑' n, qⁿ u / (1 - qⁿ u)² - 2 s₁(q)`. -/
def X (u : Kˣ) : K := (∑' n : ℤ, t.Xterm u n) - 2 * t.eisenstein 1

/-- The **Tate `Y`-coordinate** `Y q u = ∑' n, (qⁿ u)² / (1 - qⁿ u)³ + s₁(q)`. -/
def Y (u : Kˣ) : K := (∑' n : ℤ, t.Yterm u n) + t.eisenstein 1

lemma X_apply (u : Kˣ) : t.X u = (∑' n : ℤ, t.Xterm u n) - 2 * t.eisenstein 1 := rfl

lemma Y_apply (u : Kˣ) : t.Y u = (∑' n : ℤ, t.Yterm u n) + t.eisenstein 1 := rfl

/-- **`q`-periodicity of the `X`-terms.** Substituting `u ↦ q·u` shifts the index by one:
`Xterm (q·u) n = Xterm u (n + 1)`, because `qⁿ (q u) = qⁿ⁺¹ u`. Unconditional. -/
lemma Xterm_q_smul (u : Kˣ) (n : ℤ) : t.Xterm (t.q * u) n = t.Xterm u (n + 1) := by
  have hq : (t.q : K) ≠ 0 := t.q.ne_zero
  simp only [Xterm_apply, Units.val_mul, zpow_add_one₀ hq]
  ring

/-- **`q`-periodicity of the `Y`-terms.** Substituting `u ↦ q·u` shifts the index by one:
`Yterm (q·u) n = Yterm u (n + 1)`, because `qⁿ (q u) = qⁿ⁺¹ u`. Unconditional. -/
lemma Yterm_q_smul (u : Kˣ) (n : ℤ) : t.Yterm (t.q * u) n = t.Yterm u (n + 1) := by
  have hq : (t.q : K) ≠ 0 := t.q.ne_zero
  simp only [Yterm_apply, Units.val_mul, zpow_add_one₀ hq]
  ring

/-- **`q`-periodicity of the Tate `X`-coordinate.** `X(q·u) = X(u)`: the bi-infinite series is
invariant under the index shift `n ↦ n + 1` induced by `u ↦ q·u` (`Equiv.tsum_eq` with
`Equiv.addRight 1`), while the constant `-2 s₁(q)` is unchanged. This is the analytic fact that
makes the Tate parametrization descend to the analytic quotient `Kˣ/qᶻ`. -/
lemma X_q_smul (u : Kˣ) : t.X (t.q * u) = t.X u := by
  have key : ∑' n : ℤ, t.Xterm (t.q * u) n = ∑' n : ℤ, t.Xterm u n := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (t.Xterm u)]
    exact tsum_congr fun n => t.Xterm_q_smul u n
  rw [X_apply, X_apply, key]

/-- **`q`-periodicity of the Tate `Y`-coordinate.** `Y(q·u) = Y(u)`: as for `X`, the bi-infinite
series is invariant under the index shift `n ↦ n + 1` induced by `u ↦ q·u`, and the constant
`+ s₁(q)` is unchanged. Together with `X_q_smul` this lets `u ↦ (X(u), Y(u))` factor through
`Kˣ/qᶻ`. -/
lemma Y_q_smul (u : Kˣ) : t.Y (t.q * u) = t.Y u := by
  have key : ∑' n : ℤ, t.Yterm (t.q * u) n = ∑' n : ℤ, t.Yterm u n := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (t.Yterm u)]
    exact tsum_congr fun n => t.Yterm_q_smul u n
  rw [Y_apply, Y_apply, key]

/-- For `u ∉ qᶻ` — equivalently `qⁿ u ≠ 1` for all `n : ℤ` — the factor `1 - qⁿ u` occurring in
the denominators of the Tate coordinate series is nonzero. -/
lemma one_sub_qzpow_mul_ne_zero {u : Kˣ} (hu : ∀ n : ℤ, (t.q : K) ^ n * (u : K) ≠ 1) (n : ℤ) :
    (1 : K) - (t.q : K) ^ n * (u : K) ≠ 0 :=
  sub_ne_zero.mpr (hu n).symm

/-- The real-analytic size `‖qⁿ u‖ = ‖q‖ⁿ ‖u‖` of the base point of the `n`-th term, packaged as
a sequence in `n : ℤ`. It tends to `0` on `atTop` and to `+∞` on `atBot`. -/
private def sizeSeq (u : Kˣ) (n : ℤ) : ℝ := ‖(t.q : K)‖ ^ n * ‖(u : K)‖

private lemma norm_qzpow_mul (u : Kˣ) (n : ℤ) :
    ‖(t.q : K) ^ n * (u : K)‖ = t.sizeSeq u n := by
  simp only [sizeSeq, norm_mul, norm_zpow]

private lemma sizeSeq_eq_exp (u : Kˣ) (n : ℤ) :
    t.sizeSeq u n = Real.exp (Real.log ‖(t.q : K)‖ * (n : ℝ) + Real.log ‖(u : K)‖) := by
  have ha : 0 < ‖(t.q : K)‖ := t.norm_q_pos
  have hb : 0 < ‖(u : K)‖ := norm_pos_iff.mpr u.ne_zero
  simp only [sizeSeq]
  rw [← Real.rpow_intCast ‖(t.q : K)‖ n, Real.rpow_def_of_pos ha, Real.exp_add, Real.exp_log hb]

private lemma tendsto_sizeSeq_atTop (u : Kˣ) : Tendsto (t.sizeSeq u) atTop (𝓝 0) := by
  have ha : 0 < ‖(t.q : K)‖ := t.norm_q_pos
  have hlq : Real.log ‖(t.q : K)‖ < 0 := Real.log_neg ha t.norm_lt_one
  have hf : Tendsto
      (fun n : ℤ => Real.log ‖(t.q : K)‖ * (n : ℝ) + Real.log ‖(u : K)‖) atTop atBot :=
    tendsto_atBot_add_const_right atTop (Real.log ‖(u : K)‖)
      (Tendsto.const_mul_atTop_of_neg hlq tendsto_intCast_atTop_atTop)
  have he : Tendsto
      (fun n : ℤ => Real.exp (Real.log ‖(t.q : K)‖ * (n : ℝ) + Real.log ‖(u : K)‖))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hf
  exact he.congr fun n => (t.sizeSeq_eq_exp u n).symm

private lemma tendsto_sizeSeq_atBot (u : Kˣ) : Tendsto (t.sizeSeq u) atBot atTop := by
  have ha : 0 < ‖(t.q : K)‖ := t.norm_q_pos
  have hlq : Real.log ‖(t.q : K)‖ < 0 := Real.log_neg ha t.norm_lt_one
  have hf : Tendsto
      (fun n : ℤ => Real.log ‖(t.q : K)‖ * (n : ℝ) + Real.log ‖(u : K)‖) atBot atTop :=
    tendsto_atTop_add_const_right atBot (Real.log ‖(u : K)‖)
      (Tendsto.const_mul_atBot_of_neg hlq (tendsto_intCast_atBot_iff.2 tendsto_id))
  have he : Tendsto
      (fun n : ℤ => Real.exp (Real.log ‖(t.q : K)‖ * (n : ℝ) + Real.log ‖(u : K)‖))
      atBot atTop := Real.tendsto_exp_atTop.comp hf
  exact he.congr fun n => (t.sizeSeq_eq_exp u n).symm

section Nonarchimedean

variable [IsUltrametricDist K]

/-- In a nonarchimedean field, `‖1 - x‖ = max 1 ‖x‖` whenever `‖x‖ ≠ 1`: the ultrametric
“isosceles” law makes the norm of the difference the larger of the two norms. -/
lemma norm_one_sub_of_norm_ne_one {x : K} (h : ‖x‖ ≠ 1) : ‖(1 : K) - x‖ = max 1 ‖x‖ := by
  have hne : ‖(1 : K)‖ ≠ ‖-x‖ := by rw [norm_one, norm_neg]; exact h.symm
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, norm_neg]

variable [CompleteSpace K]

/-- **Convergence of the Tate `X`-coordinate series.** Over a complete nonarchimedean field the
family `n ↦ qⁿ u / (1 - qⁿ u)²` is unconditionally summable: its term norm equals `‖q‖ⁿ‖u‖` for
`n → +∞` and `(‖q‖ⁿ‖u‖)⁻¹` for `n → -∞`, both of which tend to `0`. -/
theorem Xterm_summable (u : Kˣ) : Summable (t.Xterm u) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · -- `atBot`: eventually `‖qⁿ u‖ > 1`, so `‖Xterm n‖ = (‖q‖ⁿ‖u‖)⁻¹ → 0`.
    have hlim : Tendsto (fun n : ℤ => (t.sizeSeq u n)⁻¹) atBot (𝓝 0) :=
      (t.tendsto_sizeSeq_atBot u).inv_tendsto_atTop
    refine hlim.congr' ?_
    filter_upwards [(t.tendsto_sizeSeq_atBot u).eventually_gt_atTop 1] with n hn
    have hne0 : t.sizeSeq u n ≠ 0 := (lt_trans one_pos hn).ne'
    have hx : ‖(t.q : K) ^ n * (u : K)‖ = t.sizeSeq u n := t.norm_qzpow_mul u n
    have hxne : ‖(t.q : K) ^ n * (u : K)‖ ≠ 1 := by rw [hx]; exact ne_of_gt hn
    rw [Xterm_apply, norm_div, norm_pow, norm_one_sub_of_norm_ne_one hxne, hx, max_eq_right hn.le]
    field_simp
  · -- `atTop`: eventually `‖qⁿ u‖ < 1`, so `‖Xterm n‖ = ‖q‖ⁿ‖u‖ → 0`.
    refine (t.tendsto_sizeSeq_atTop u).congr' ?_
    filter_upwards [(t.tendsto_sizeSeq_atTop u).eventually (eventually_lt_nhds one_pos)] with n hn
    have hx : ‖(t.q : K) ^ n * (u : K)‖ = t.sizeSeq u n := t.norm_qzpow_mul u n
    have hxne : ‖(t.q : K) ^ n * (u : K)‖ ≠ 1 := by rw [hx]; exact ne_of_lt hn
    rw [Xterm_apply, norm_div, norm_pow, norm_one_sub_of_norm_ne_one hxne, hx,
      max_eq_left hn.le, one_pow, div_one]

/-- **Convergence of the Tate `Y`-coordinate series.** Over a complete nonarchimedean field the
family `n ↦ (qⁿ u)² / (1 - qⁿ u)³` is unconditionally summable: its term norm equals `(‖q‖ⁿ‖u‖)²`
for `n → +∞` and `(‖q‖ⁿ‖u‖)⁻¹` for `n → -∞`, both of which tend to `0`. -/
theorem Yterm_summable (u : Kˣ) : Summable (t.Yterm u) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · -- `atBot`: `‖Yterm n‖ = ‖x‖²/‖x‖³ = ‖x‖⁻¹ → 0`.
    have hlim : Tendsto (fun n : ℤ => (t.sizeSeq u n)⁻¹) atBot (𝓝 0) :=
      (t.tendsto_sizeSeq_atBot u).inv_tendsto_atTop
    refine hlim.congr' ?_
    filter_upwards [(t.tendsto_sizeSeq_atBot u).eventually_gt_atTop 1] with n hn
    have hne0 : t.sizeSeq u n ≠ 0 := (lt_trans one_pos hn).ne'
    have hx : ‖(t.q : K) ^ n * (u : K)‖ = t.sizeSeq u n := t.norm_qzpow_mul u n
    have hxne : ‖(t.q : K) ^ n * (u : K)‖ ≠ 1 := by rw [hx]; exact ne_of_gt hn
    rw [Yterm_apply, norm_div, norm_pow, norm_pow, norm_one_sub_of_norm_ne_one hxne, hx,
      max_eq_right hn.le]
    field_simp
  · -- `atTop`: `‖Yterm n‖ = ‖x‖²/1 = ‖x‖² → 0`.
    have hlim : Tendsto (fun n : ℤ => (t.sizeSeq u n) ^ 2) atTop (𝓝 0) := by
      have := (t.tendsto_sizeSeq_atTop u).pow 2
      simpa using this
    refine hlim.congr' ?_
    filter_upwards [(t.tendsto_sizeSeq_atTop u).eventually (eventually_lt_nhds one_pos)] with n hn
    have hx : ‖(t.q : K) ^ n * (u : K)‖ = t.sizeSeq u n := t.norm_qzpow_mul u n
    have hxne : ‖(t.q : K) ^ n * (u : K)‖ ≠ 1 := by rw [hx]; exact ne_of_lt hn
    rw [Yterm_apply, norm_div, norm_pow, norm_pow, norm_one_sub_of_norm_ne_one hxne, hx,
      max_eq_left hn.le, one_pow, div_one]

end Nonarchimedean

end TateParameter

end TateCurvesTheta

end
end TateTateCurveParametrization

section TateTateCurveCoordinateExpansion

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/CoordinateExpansion.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Per-term geometric Laurent expansions of the Tate coordinate terms `Xterm`, `Yterm`

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the Tate
coordinate series (`TateCurve/Parametrization.lean`) are built from the terms
```
Xterm u n = qⁿu / (1 - qⁿu)²,   Yterm u n = (qⁿu)² / (1 - qⁿu)³.
```
Each such term is a rational function of `w := qⁿ u` with its only pole at `w = 1`, and therefore
develops as a convergent **geometric power series** on each side of the unit sphere `‖w‖ = 1`.

This file records those per-term expansions, in `HasSum` form, as reusable infrastructure. It is
step 1 of the pole-cancellation Laurent development of the Weierstrass defect
(`TateParameter.DefectLaurentRepr`, issue #146): the two-sided Laurent series of the defect is
assembled from the geometric expansions of the individual `Xterm`/`Yterm` (which do *not* extend to
global Laurent series — they have genuine poles on `qᶻ`) followed by the Cauchy product and the
`qᶻ`-pole cancellation. Only the elementary per-term expansions live here; the Cauchy product and
pole-cancellation summability remain the analytic crux of #146.

## The two sides

The exponent `‖qⁿ u‖ = ‖q‖ⁿ · ‖u‖` crosses `1` as `n` ranges over `ℤ`, so both developments occur:

* **Inner side `‖qⁿ u‖ < 1`** (large positive `n`). The classical geometric developments
  `w/(1-w)² = ∑ₘ m wᵐ` and `w²/(1-w)³ = ∑ₘ C(m+2,2) w^{m+2}` hold directly
  (`hasSum_coe_mul_geometric_of_norm_lt_one`, `hasSum_choose_mul_geometric_of_norm_lt_one`).
* **Outer side `1 < ‖qⁿ u‖`** (large negative `n`). Writing `v := (qⁿ u)⁻¹` with `‖v‖ < 1`, the
  reflection identities `w/(1-w)² = v/(1-v)²` and `w²/(1-w)³ = -v/(1-v)³` (both from
  `1 - w = -w(1 - v)`) reduce the outer development to the inner one in the variable `v`.

## Main results

* `TateParameter.Xterm_hasSum_of_norm_lt_one` / `TateParameter.Xterm_hasSum_of_one_lt_norm`
* `TateParameter.Yterm_hasSum_of_norm_lt_one` / `TateParameter.Yterm_hasSum_of_one_lt_norm`

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.2.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K) (u : Kˣ) (n : ℤ)

/-- The value `w = qⁿ u` occurring in the `n`-th coordinate term is nonzero (`q` and `u` are
units). -/
private lemma qzpow_mul_ne_zero : (t.q : K) ^ n * (u : K) ≠ 0 :=
  mul_ne_zero (zpow_ne_zero n t.q.ne_zero) u.ne_zero

/-- **Inner geometric expansion of the `X`-term.** For `‖qⁿ u‖ < 1`, the term
`Xterm u n = qⁿu/(1-qⁿu)²` develops as the convergent power series `∑ₘ m·(qⁿu)ᵐ`. -/
theorem Xterm_hasSum_of_norm_lt_one (h : ‖(t.q : K) ^ n * (u : K)‖ < 1) :
    HasSum (fun m : ℕ => (m : K) * ((t.q : K) ^ n * (u : K)) ^ m) (t.Xterm u n) := by
  rw [Xterm_apply]
  exact hasSum_coe_mul_geometric_of_norm_lt_one h

/-- **Inner geometric expansion of the `Y`-term.** For `‖qⁿ u‖ < 1`, the term
`Yterm u n = (qⁿu)²/(1-qⁿu)³` develops as the convergent power series `∑ₘ C(m+2,2)·(qⁿu)^{m+2}`. -/
theorem Yterm_hasSum_of_norm_lt_one (h : ‖(t.q : K) ^ n * (u : K)‖ < 1) :
    HasSum (fun m : ℕ => ((m + 2).choose 2 : K) * ((t.q : K) ^ n * (u : K)) ^ (m + 2))
      (t.Yterm u n) := by
  set w : K := (t.q : K) ^ n * (u : K) with hw
  have hval : t.Yterm u n = w ^ 2 * (1 / (1 - w) ^ 3) := by
    rw [Yterm_apply, ← hw, mul_one_div]
  have hkey : ∀ m : ℕ,
      ((m + 2).choose 2 : K) * w ^ (m + 2) = w ^ 2 * (((m + 2).choose 2 : K) * w ^ m) := by
    intro m; rw [pow_add]; ring
  rw [hval]
  simp_rw [hkey]
  exact (hasSum_choose_mul_geometric_of_norm_lt_one 2 h).mul_left (w ^ 2)

/-- **Outer geometric expansion of the `X`-term.** For `1 < ‖qⁿ u‖`, writing `v = (qⁿu)⁻¹`
(`‖v‖ < 1`), the term `Xterm u n = qⁿu/(1-qⁿu)²` develops as `∑ₘ m·vᵐ`. The reflection identity
`w/(1-w)² = v/(1-v)²` comes from `1 - w = -w(1 - v)`. -/
theorem Xterm_hasSum_of_one_lt_norm (h : 1 < ‖(t.q : K) ^ n * (u : K)‖) :
    HasSum (fun m : ℕ => (m : K) * (((t.q : K) ^ n * (u : K))⁻¹) ^ m) (t.Xterm u n) := by
  set w : K := (t.q : K) ^ n * (u : K) with hw
  have hw0 : w ≠ 0 := t.qzpow_mul_ne_zero u n
  have hv : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have hne1 : w ≠ 1 := by intro hc; rw [hc] at h; simp at h
  have hsub : (1 : K) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
  have hvne1 : w⁻¹ ≠ 1 := by rw [ne_eq, inv_eq_one]; exact hne1
  have hsubv : (1 : K) - w⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hvne1)
  have hrefl : t.Xterm u n = w⁻¹ / (1 - w⁻¹) ^ 2 := by
    rw [Xterm_apply, ← hw]; field_simp; ring
  rw [hrefl]
  exact hasSum_coe_mul_geometric_of_norm_lt_one hv

/-- **Outer geometric expansion of the `Y`-term.** For `1 < ‖qⁿ u‖`, writing `v = (qⁿu)⁻¹`
(`‖v‖ < 1`), the term `Yterm u n = (qⁿu)²/(1-qⁿu)³` develops as `∑ₘ -C(m+2,2)·v^{m+1}`. The
reflection identity `w²/(1-w)³ = -v/(1-v)³` again comes from `1 - w = -w(1 - v)`. -/
theorem Yterm_hasSum_of_one_lt_norm (h : 1 < ‖(t.q : K) ^ n * (u : K)‖) :
    HasSum (fun m : ℕ => -(((m + 2).choose 2 : K) * (((t.q : K) ^ n * (u : K))⁻¹) ^ (m + 1)))
      (t.Yterm u n) := by
  set w : K := (t.q : K) ^ n * (u : K) with hw
  have hw0 : w ≠ 0 := t.qzpow_mul_ne_zero u n
  have hv : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have hne1 : w ≠ 1 := by intro hc; rw [hc] at h; simp at h
  have hsub : (1 : K) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
  have hvne1 : w⁻¹ ≠ 1 := by rw [ne_eq, inv_eq_one]; exact hne1
  have hsubv : (1 : K) - w⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hvne1)
  have hrefl : t.Yterm u n = -(w⁻¹ * (1 / (1 - w⁻¹) ^ 3)) := by
    rw [Yterm_apply, ← hw]; field_simp; ring
  have hkey : ∀ m : ℕ,
      -(((m + 2).choose 2 : K) * (w⁻¹) ^ (m + 1))
        = -(w⁻¹ * (((m + 2).choose 2 : K) * (w⁻¹) ^ m)) := by
    intro m; rw [pow_succ]; ring
  rw [hrefl]
  simp_rw [hkey]
  exact ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hv).mul_left w⁻¹).neg

end TateParameter

end TateCurvesTheta

end
end TateTateCurveCoordinateExpansion

section TateTateCurveCoordinateAnnulusLaurent

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/CoordinateAnnulusLaurent.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Tate coordinate `X` as a two-sided Laurent series on the fundamental annulus

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the Tate
coordinate `X(u) = ∑' n : ℤ, qⁿu/(1 - qⁿu)² - 2 s₁(q)` (`TateCurve/Parametrization.lean`) develops
as an explicit **two-sided Laurent series in `u`** on the fundamental annulus
`1 < ‖u‖ < ‖q‖⁻¹` (equivalently `1 < ‖u‖` and `‖q‖·‖u‖ < 1`). This is step 2 of the
pole-cancellation Laurent development of the Weierstrass defect (issue #146); the per-term
geometric expansions (step 1) live in `TateCurve/CoordinateExpansion.lean`.

## The mechanism

On the annulus the `ℤ`-index of `X = ∑ₙ Xterm` splits by the size of `‖qⁿu‖ = ‖q‖ⁿ‖u‖`:

* `n ≥ 1` (inner side `‖qⁿu‖ ≤ ‖q‖‖u‖ < 1`): the `Xterm` develops as `∑ₘ m·(qⁿu)ᵐ`
  (`Xterm_hasSum_of_norm_lt_one`);
* `n ≤ 0` (outer side `‖qⁿu‖ ≥ ‖u‖ > 1`): the `Xterm` develops as `∑ₘ m·((qⁿu)⁻¹)ᵐ`
  (`Xterm_hasSum_of_one_lt_norm`).

Each half is a joint sum over `ℕ × ℕ` (the `ℤ`-index and the geometric index), unconditionally
summable in the ultrametric setting by a product-geometric norm bound; collapsing the two
coordinates in turn (`HasSum.prod_fiberwise`) — once to recover the analytic terms `Xterm`, once to
sum the geometric series in the `ℤ`-index — yields the closed-form Eisenstein-type coefficients:
```
X u = ∑_{m ≥ 1} [m·qᵐ/(1-qᵐ)]·uᵐ  +  ∑_{m ≥ 1} [m/(1-qᵐ)]·u⁻ᵐ  −  2 s₁(q),
```
a genuine two-sided Laurent series in `u`, packaged by `TateParameter.XLaurentCoeff`.

## Main definitions

* `TateCurvesTheta.TateParameter.XLaurentCoeff`: the closed-form coefficients of the annulus
  Laurent development of `X`.

## Main results

* `TateParameter.X_inner_collapse` / `TateParameter.X_outer_collapse`: each half of the `ℤ`-index
  collapses to a one-sided closed-form power series in `u` resp. `u⁻¹`.
* `TateParameter.X_hasSum_laurent`: on the annulus, `X(u) = ∑' m : ℤ, XLaurentCoeff m · uᵐ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* A. Robert, *A Course in p-adic Analysis*, §6 (convergent Laurent series on annuli).
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K) (u : Kˣ)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The shifted geometric series: for `‖x‖ < 1`, `∑ⱼ x^{j+1} = x/(1-x)`. -/
private lemma hasSum_geom_succ {x : K} (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ => x ^ (j + 1)) (x * (1 - x)⁻¹) := by
  have h := (hasSum_geometric_of_norm_lt_one hx).mul_left x
  simpa only [← pow_succ'] using h

/-- **Coefficients of the annulus Laurent development of `X`.** For `m > 0` the coefficient of `uᵐ`
is `m·qᵐ/(1-qᵐ)`; for `m < 0` the coefficient of `uᵐ` is `(-m)/(1-q^{-m})`; the constant term is
`-2 s₁(q)`. All Eisenstein-type and independent of `u`. -/
def XLaurentCoeff : ℤ → K := fun m =>
  if 0 < m then (m.toNat : K) * (t.q : K) ^ m.toNat / (1 - (t.q : K) ^ m.toNat)
  else if m < 0 then ((-m).toNat : K) / (1 - (t.q : K) ^ (-m).toNat)
  else -2 * t.eisenstein 1

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma XLaurentCoeff_of_pos {m : ℤ} (hm : 0 < m) :
    t.XLaurentCoeff m = (m.toNat : K) * (t.q : K) ^ m.toNat / (1 - (t.q : K) ^ m.toNat) := by
  simp only [XLaurentCoeff, if_pos hm]

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma XLaurentCoeff_of_neg {m : ℤ} (hm : m < 0) :
    t.XLaurentCoeff m = ((-m).toNat : K) / (1 - (t.q : K) ^ (-m).toNat) := by
  simp only [XLaurentCoeff, if_neg (not_lt.mpr hm.le), if_pos hm]

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma XLaurentCoeff_zero : t.XLaurentCoeff 0 = -2 * t.eisenstein 1 := by
  simp only [XLaurentCoeff, lt_self_iff_false, if_false]

/-- The inner joint family over `ℕ × ℕ`: the `(m)`-th geometric coefficient of the `X`-term
`Xterm u (j+1)` on the inner side `‖q^{j+1}u‖ < 1`. -/
private def XinnerFamily (p : ℕ × ℕ) : K :=
  (p.2 : K) * ((t.q : K) ^ ((p.1 : ℤ) + 1) * (u : K)) ^ p.2

/-- The outer joint family over `ℕ × ℕ`: the `(m)`-th geometric coefficient of the `X`-term
`Xterm u (-j)` on the outer side `1 < ‖q^{-j}u‖`. -/
private def XouterFamily (p : ℕ × ℕ) : K :=
  (p.2 : K) * (((t.q : K) ^ (-(p.1 : ℤ)) * (u : K))⁻¹) ^ p.2

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma XinnerFamily_eq (j m : ℕ) :
    t.XinnerFamily u (j, m) = (m : K) * (u : K) ^ m * ((t.q : K) ^ m) ^ (j + 1) := by
  have hz : (t.q : K) ^ ((j : ℤ) + 1) = (t.q : K) ^ (j + 1) := by
    rw [(by push_cast; ring : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ)), zpow_natCast]
  simp only [XinnerFamily, hz, mul_pow]
  ring

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma XouterFamily_eq (j m : ℕ) :
    t.XouterFamily u (j, m) = (m : K) * ((u : K)⁻¹) ^ m * ((t.q : K) ^ m) ^ j := by
  have hz : ((t.q : K) ^ (-(j : ℤ)) * (u : K))⁻¹ = (t.q : K) ^ j * (u : K)⁻¹ := by
    rw [mul_inv, zpow_neg, inv_inv, zpow_natCast]
  simp only [XouterFamily, hz, mul_pow]
  ring

/-- **Inner half-collapse of `X`.** On the inner side `‖q‖·‖u‖ < 1`, the `ℤ`-index sum
`∑_{n ≥ 1} Xterm u n` equals the closed-form one-sided power series
`∑_{m ≥ 1} [m·qᵐ/(1-qᵐ)]·uᵐ` (both summing to the same value `S`). -/
lemma X_inner_collapse (h2 : ‖(t.q : K)‖ * ‖(u : K)‖ < 1) :
    ∃ S : K, HasSum (fun j : ℕ => t.Xterm u ((j : ℤ) + 1)) S ∧
      HasSum (fun m : ℕ =>
        (m : K) * (u : K) ^ m * (t.q : K) ^ m * (1 - (t.q : K) ^ m)⁻¹) S := by
  have hdom : Summable (fun p : ℕ × ℕ =>
      ‖(t.q : K)‖ ^ p.1 * (‖(t.q : K)‖ * ‖(u : K)‖) ^ p.2) :=
    Summable.mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one)
      (summable_geometric_of_lt_one (by positivity) h2)
      (fun _ => by positivity) (fun _ => by positivity)
  have hsum : Summable (t.XinnerFamily u) := by
    refine hdom.of_norm_bounded ?_
    intro p
    obtain ⟨j, m⟩ := p
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [t.XinnerFamily_eq u, Nat.cast_zero, zero_mul, norm_zero]
      positivity
    · have hexp : j + m ≤ m * (j + 1) := by
        have h : j ≤ m * j := Nat.le_mul_of_pos_left j hm
        calc j + m ≤ m * j + m := by omega
          _ = m * (j + 1) := by ring
      rw [t.XinnerFamily_eq u, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      calc ‖(m : K)‖ * ‖(u : K)‖ ^ m * (‖(t.q : K)‖ ^ m) ^ (j + 1)
          ≤ 1 * ‖(u : K)‖ ^ m * (‖(t.q : K)‖ ^ m) ^ (j + 1) := by
            gcongr
            exact IsUltrametricDist.norm_natCast_le_one K m
        _ = ‖(u : K)‖ ^ m * ‖(t.q : K)‖ ^ (m * (j + 1)) := by rw [one_mul, ← pow_mul]
        _ ≤ ‖(u : K)‖ ^ m * ‖(t.q : K)‖ ^ (j + m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le hexp
        _ = ‖(t.q : K)‖ ^ j * (‖(t.q : K)‖ * ‖(u : K)‖) ^ m := by rw [mul_pow, pow_add]; ring
  have hfibj : ∀ j : ℕ,
      HasSum (fun m : ℕ => t.XinnerFamily u (j, m)) (t.Xterm u ((j : ℤ) + 1)) := by
    intro j
    have hnorm : ‖(t.q : K) ^ ((j : ℤ) + 1) * (u : K)‖ < 1 := by
      rw [(by push_cast; ring : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ)), zpow_natCast, norm_mul,
        norm_pow]
      calc ‖(t.q : K)‖ ^ (j + 1) * ‖(u : K)‖
          ≤ ‖(t.q : K)‖ * ‖(u : K)‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            calc ‖(t.q : K)‖ ^ (j + 1) ≤ ‖(t.q : K)‖ ^ 1 :=
                  pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le (by omega)
              _ = ‖(t.q : K)‖ := pow_one _
        _ < 1 := h2
    simpa only [XinnerFamily] using t.Xterm_hasSum_of_norm_lt_one u ((j : ℤ) + 1) hnorm
  have hfibm : ∀ m : ℕ, HasSum (fun j : ℕ => t.XinnerFamily u (j, m))
      ((m : K) * (u : K) ^ m * (t.q : K) ^ m * (1 - (t.q : K) ^ m)⁻¹) := by
    intro m
    simp only [t.XinnerFamily_eq u]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hx : ‖(t.q : K) ^ m‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) t.norm_lt_one hm.ne'
      have hgeom := (hasSum_geom_succ hx).mul_left ((m : K) * (u : K) ^ m)
      have hval : (m : K) * (u : K) ^ m * (t.q : K) ^ m * (1 - (t.q : K) ^ m)⁻¹
          = (m : K) * (u : K) ^ m * ((t.q : K) ^ m * (1 - (t.q : K) ^ m)⁻¹) := by ring
      rw [hval]
      exact hgeom
  refine ⟨∑' p : ℕ × ℕ, t.XinnerFamily u p, hsum.hasSum.prod_fiberwise hfibj, ?_⟩
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsum.hasSum).prod_fiberwise hfibm

/-- **Outer half-collapse of `X`.** On the outer side `1 < ‖u‖`, the `ℤ`-index sum
`∑_{n ≤ 0} Xterm u n` equals the closed-form one-sided power series in `u⁻¹`,
`∑_{m ≥ 1} [m/(1-qᵐ)]·u⁻ᵐ` (both summing to the same value `S`). -/
lemma X_outer_collapse (h1 : 1 < ‖(u : K)‖) :
    ∃ S : K, HasSum (fun j : ℕ => t.Xterm u (-(j : ℤ))) S ∧
      HasSum (fun m : ℕ =>
        (m : K) * ((u : K)⁻¹) ^ m * (1 - (t.q : K) ^ m)⁻¹) S := by
  have hdom : Summable (fun p : ℕ × ℕ =>
      ‖(t.q : K)‖ ^ p.1 * (‖(u : K)‖⁻¹) ^ p.2) :=
    Summable.mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one)
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1))
      (fun _ => by positivity) (fun _ => by positivity)
  have hsum : Summable (t.XouterFamily u) := by
    refine hdom.of_norm_bounded ?_
    intro p
    obtain ⟨j, m⟩ := p
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [t.XouterFamily_eq u, Nat.cast_zero, zero_mul, norm_zero]
      positivity
    · have hexp : j ≤ m * j := Nat.le_mul_of_pos_left j hm
      rw [t.XouterFamily_eq u, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_inv]
      calc ‖(m : K)‖ * (‖(u : K)‖⁻¹) ^ m * (‖(t.q : K)‖ ^ m) ^ j
          ≤ 1 * (‖(u : K)‖⁻¹) ^ m * (‖(t.q : K)‖ ^ m) ^ j := by
            gcongr
            exact IsUltrametricDist.norm_natCast_le_one K m
        _ = (‖(u : K)‖⁻¹) ^ m * ‖(t.q : K)‖ ^ (m * j) := by rw [one_mul, ← pow_mul]
        _ ≤ (‖(u : K)‖⁻¹) ^ m * ‖(t.q : K)‖ ^ j := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le hexp
        _ = ‖(t.q : K)‖ ^ j * (‖(u : K)‖⁻¹) ^ m := by ring
  have hfibj : ∀ j : ℕ,
      HasSum (fun m : ℕ => t.XouterFamily u (j, m)) (t.Xterm u (-(j : ℤ))) := by
    intro j
    have hnorm : 1 < ‖(t.q : K) ^ (-(j : ℤ)) * (u : K)‖ := by
      rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast]
      have hp : (0 : ℝ) < ‖(t.q : K)‖ ^ j := pow_pos t.norm_q_pos j
      have hle : ‖(t.q : K)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) t.norm_lt_one.le
      calc (1 : ℝ) < ‖(u : K)‖ := h1
        _ ≤ (‖(t.q : K)‖ ^ j)⁻¹ * ‖(u : K)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (one_le_inv_iff₀.mpr ⟨hp, hle⟩)
    simpa only [XouterFamily] using t.Xterm_hasSum_of_one_lt_norm u (-(j : ℤ)) hnorm
  have hfibm : ∀ m : ℕ, HasSum (fun j : ℕ => t.XouterFamily u (j, m))
      ((m : K) * ((u : K)⁻¹) ^ m * (1 - (t.q : K) ^ m)⁻¹) := by
    intro m
    simp only [t.XouterFamily_eq u]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hx : ‖(t.q : K) ^ m‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) t.norm_lt_one hm.ne'
      exact (hasSum_geometric_of_norm_lt_one hx).mul_left ((m : K) * (u : K)⁻¹ ^ m)
  refine ⟨∑' p : ℕ × ℕ, t.XouterFamily u p, hsum.hasSum.prod_fiberwise hfibj, ?_⟩
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsum.hasSum).prod_fiberwise hfibm

/-- **The Tate coordinate `X` as a two-sided Laurent series on the fundamental annulus.** For
`1 < ‖u‖` and `‖q‖·‖u‖ < 1` (equivalently `1 < ‖u‖ < ‖q‖⁻¹`),
`X(u) = ∑' m : ℤ, XLaurentCoeff m · uᵐ`, a convergent two-sided Laurent series with Eisenstein-type
coefficients. This is step 2 of the pole-cancellation Laurent development of the Weierstrass
defect (#146). -/
theorem X_hasSum_laurent (h1 : 1 < ‖(u : K)‖) (h2 : ‖(t.q : K)‖ * ‖(u : K)‖ < 1) :
    HasSum (fun m : ℤ => t.XLaurentCoeff m * (u : K) ^ m) (t.X u) := by
  obtain ⟨Sin, hXin, hGin⟩ := t.X_inner_collapse u h2
  obtain ⟨Sout, hXout, hGout⟩ := t.X_outer_collapse u h1
  -- Split the `ℤ`-index sum of `Xterm` into `n ≥ 1` and `n ≤ 0`, identifying `∑' n, Xterm` with
  -- `Sin + Sout`.
  have hXpos : HasSum (fun n : ℤ => if 0 < n then t.Xterm u n else 0) Sin := by
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := by
      intro a b h; simpa using h
    apply (hinj.hasSum_iff ?_).mp
    · have hcomp : (fun n : ℤ => if 0 < n then t.Xterm u n else 0) ∘ (fun k : ℕ => (k : ℤ) + 1)
          = fun k : ℕ => t.Xterm u ((k : ℤ) + 1) := by
        funext k
        simp only [Function.comp_apply]
        rw [if_pos (by positivity)]
      rw [hcomp]; exact hXin
    · intro n hn
      rw [Set.mem_range] at hn
      have hn0 : ¬ (0 < n) := fun hpos => hn ⟨(n - 1).toNat, by omega⟩
      rw [if_neg hn0]
  have hXnp : HasSum (fun n : ℤ => if n ≤ 0 then t.Xterm u n else 0) Sout := by
    have hinj : Function.Injective (fun k : ℕ => -(k : ℤ)) := by
      intro a b h; simpa using h
    apply (hinj.hasSum_iff ?_).mp
    · have hcomp : (fun n : ℤ => if n ≤ 0 then t.Xterm u n else 0) ∘ (fun k : ℕ => -(k : ℤ))
          = fun k : ℕ => t.Xterm u (-(k : ℤ)) := by
        funext k
        simp only [Function.comp_apply]
        rw [if_pos (by omega)]
      rw [hcomp]; exact hXout
    · intro n hn
      rw [Set.mem_range] at hn
      have hn0 : ¬ (n ≤ 0) := fun hnp => hn ⟨(-n).toNat, by omega⟩
      rw [if_neg hn0]
  have hXsum : HasSum
      (fun n : ℤ => (if 0 < n then t.Xterm u n else 0) + (if n ≤ 0 then t.Xterm u n else 0))
      (Sin + Sout) := hXpos.add hXnp
  have hpart : (fun n : ℤ =>
      (if 0 < n then t.Xterm u n else 0) + (if n ≤ 0 then t.Xterm u n else 0)) = t.Xterm u := by
    funext n
    by_cases h : 0 < n
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  rw [hpart] at hXsum
  have htsum : ∑' n : ℤ, t.Xterm u n = Sin + Sout := hXsum.tsum_eq
  -- Assemble the Laurent series from the positive, negative, and constant pieces.
  have hGpos : HasSum (fun m : ℤ => if 0 < m then t.XLaurentCoeff m * (u : K) ^ m else 0) Sin := by
    apply ((Nat.cast_injective (R := ℤ)).hasSum_iff ?_).mp
    · have hcomp :
          (fun m : ℤ => if 0 < m then t.XLaurentCoeff m * (u : K) ^ m else 0) ∘ (Nat.cast : ℕ → ℤ)
          = fun k : ℕ => (k : K) * (u : K) ^ k * (t.q : K) ^ k * (1 - (t.q : K) ^ k)⁻¹ := by
        funext k
        simp only [Function.comp_apply]
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; simp
        · rw [if_pos (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)),
            t.XLaurentCoeff_of_pos (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)),
            Int.toNat_natCast, zpow_natCast, div_eq_mul_inv]
          ring
      rw [hcomp]; exact hGin
    · intro m hm
      rw [Set.mem_range] at hm
      have hm0 : ¬ (0 < m) := fun hpos => hm ⟨m.toNat, by omega⟩
      rw [if_neg hm0]
  have hGout' : HasSum
      (fun k : ℕ => ((k + 1 : ℕ) : K) * ((u : K)⁻¹) ^ (k + 1) * (1 - (t.q : K) ^ (k + 1))⁻¹)
      Sout := by
    have h := (hasSum_nat_add_iff'
      (f := fun m : ℕ => (m : K) * ((u : K)⁻¹) ^ m * (1 - (t.q : K) ^ m)⁻¹) 1).mpr hGout
    simpa using h
  have hGneg : HasSum (fun m : ℤ => if m < 0 then t.XLaurentCoeff m * (u : K) ^ m else 0) Sout := by
    have hinj : Function.Injective (fun k : ℕ => -((k : ℤ) + 1)) := by
      intro a b h; simpa using h
    apply (hinj.hasSum_iff ?_).mp
    · have hcomp :
          (fun m : ℤ => if m < 0 then t.XLaurentCoeff m * (u : K) ^ m else 0)
            ∘ (fun k : ℕ => -((k : ℤ) + 1))
          = fun k : ℕ => ((k + 1 : ℕ) : K) * ((u : K)⁻¹) ^ (k + 1)
              * (1 - (t.q : K) ^ (k + 1))⁻¹ := by
        funext k
        simp only [Function.comp_apply]
        rw [if_pos (by omega : -((k : ℤ) + 1) < 0),
          t.XLaurentCoeff_of_neg (by omega : -((k : ℤ) + 1) < 0)]
        rw [(by omega : (-(-((k : ℤ) + 1))).toNat = k + 1),
          (by push_cast; ring : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ)), zpow_neg, zpow_natCast,
          ← inv_pow, div_eq_mul_inv]
        ring
      rw [hcomp]; exact hGout'
    · intro m hm
      rw [Set.mem_range] at hm
      have hm0 : ¬ (m < 0) := fun hneg => hm ⟨(-m - 1).toNat, by omega⟩
      rw [if_neg hm0]
  have hGzero : HasSum (fun m : ℤ => if m = 0 then t.XLaurentCoeff m * (u : K) ^ m else 0)
      (-2 * t.eisenstein 1) := by
    have hfun : (fun m : ℤ => if m = 0 then t.XLaurentCoeff (0 : ℤ) * (u : K) ^ (0 : ℤ) else 0)
        = fun m : ℤ => if m = 0 then t.XLaurentCoeff m * (u : K) ^ m else 0 := by
      funext m
      by_cases hm : m = 0
      · subst hm; rfl
      · rw [if_neg hm, if_neg hm]
    have h0 : t.XLaurentCoeff (0 : ℤ) * (u : K) ^ (0 : ℤ) = -2 * t.eisenstein 1 := by
      rw [t.XLaurentCoeff_zero, zpow_zero, mul_one]
    have hbase := hasSum_ite_eq (0 : ℤ) (t.XLaurentCoeff (0 : ℤ) * (u : K) ^ (0 : ℤ))
    rw [hfun, h0] at hbase
    exact hbase
  have hG := (hGpos.add hGneg).add hGzero
  have hGfun : (fun m : ℤ =>
        ((if 0 < m then t.XLaurentCoeff m * (u : K) ^ m else 0)
          + (if m < 0 then t.XLaurentCoeff m * (u : K) ^ m else 0))
          + (if m = 0 then t.XLaurentCoeff m * (u : K) ^ m else 0))
      = fun m : ℤ => t.XLaurentCoeff m * (u : K) ^ m := by
    funext m
    rcases lt_trichotomy m 0 with h | h | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega)]; ring
    · subst h; simp
    · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; ring
  rw [hGfun] at hG
  have hval : Sin + Sout + (-2 * t.eisenstein 1) = t.X u := by
    rw [X_apply, htsum]; ring
  rwa [hval] at hG

end TateParameter

end TateCurvesTheta

end
end TateTateCurveCoordinateAnnulusLaurent

section TateTateCurveCoordinateAnnulusLaurentY

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/CoordinateAnnulusLaurentY.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Tate coordinate `Y` as a two-sided Laurent series on the fundamental annulus

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the Tate
coordinate `Y(u) = ∑' n : ℤ, (qⁿu)²/(1 - qⁿu)³ + s₁(q)` (`TateCurve/Parametrization.lean`) develops
as an explicit **two-sided Laurent series in `u`** on the fundamental annulus
`1 < ‖u‖ < ‖q‖⁻¹` (equivalently `1 < ‖u‖` and `‖q‖·‖u‖ < 1`). This is the `Y`-coordinate companion
of `TateCurve/CoordinateAnnulusLaurent.lean` (which handles `X`); both are steps of the
pole-cancellation Laurent development of the Weierstrass defect (issue #146). The per-term geometric
expansions (step 1) live in `TateCurve/CoordinateExpansion.lean`.

## The mechanism

On the annulus the `ℤ`-index of `Y = ∑ₙ Yterm` splits by the size of `‖qⁿu‖ = ‖q‖ⁿ‖u‖`:

* `n ≥ 1` (inner side `‖qⁿu‖ ≤ ‖q‖‖u‖ < 1`): the `Yterm` develops as `∑ₘ C(m+2,2)·(qⁿu)^{m+2}`
  (`Yterm_hasSum_of_norm_lt_one`);
* `n ≤ 0` (outer side `‖qⁿu‖ ≥ ‖u‖ > 1`): the `Yterm` develops as `∑ₘ -C(m+2,2)·((qⁿu)⁻¹)^{m+1}`
  (`Yterm_hasSum_of_one_lt_norm`).

Each half is a joint sum over `ℕ × ℕ` (the `ℤ`-index and the geometric index), unconditionally
summable in the ultrametric setting by a product-geometric norm bound; collapsing the two
coordinates in turn (`HasSum.prod_fiberwise`) — once to recover the analytic terms `Yterm`, once to
sum the geometric series in the `ℤ`-index — yields the closed-form binomial coefficients:
```
Y u = ∑_{m ≥ 2} [C(m,2)·qᵐ/(1-qᵐ)]·uᵐ  −  ∑_{m ≥ 1} [C(m+1,2)/(1-qᵐ)]·u⁻ᵐ  +  s₁(q),
```
a genuine two-sided Laurent series in `u` (the `u¹`-coefficient vanishes since `C(1,2) = 0`),
packaged by `TateParameter.YLaurentCoeff`.

## Main definitions

* `TateCurvesTheta.TateParameter.YLaurentCoeff`: the closed-form coefficients of the annulus
  Laurent development of `Y`.

## Main results

* `TateParameter.Y_inner_collapse` / `TateParameter.Y_outer_collapse`: each half of the `ℤ`-index
  collapses to a one-sided closed-form power series in `u` resp. `u⁻¹`.
* `TateParameter.Y_hasSum_laurent`: on the annulus, `Y(u) = ∑' m : ℤ, YLaurentCoeff m · uᵐ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* A. Robert, *A Course in p-adic Analysis*, §6 (convergent Laurent series on annuli).
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K) (u : Kˣ)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The shifted geometric series: for `‖x‖ < 1`, `∑ⱼ x^{j+1} = x/(1-x)`. -/
private lemma hasSum_geom_succ' {x : K} (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ => x ^ (j + 1)) (x * (1 - x)⁻¹) := by
  have h := (hasSum_geometric_of_norm_lt_one hx).mul_left x
  simpa only [← pow_succ'] using h

/-- **Coefficients of the annulus Laurent development of `Y`.** For `m > 0` the coefficient of `uᵐ`
is `C(m,2)·qᵐ/(1-qᵐ)` (which vanishes for `m = 1` as `C(1,2) = 0`); for `m < 0` the coefficient of
`uᵐ` is `-C(-m+1,2)/(1-q^{-m})`; the constant term is `s₁(q)`. All binomial-Eisenstein-type and
independent of `u`. -/
def YLaurentCoeff : ℤ → K := fun m =>
  if 0 < m then (m.toNat.choose 2 : K) * (t.q : K) ^ m.toNat / (1 - (t.q : K) ^ m.toNat)
  else if m < 0 then -(((-m).toNat + 1).choose 2 : K) / (1 - (t.q : K) ^ (-m).toNat)
  else t.eisenstein 1

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma YLaurentCoeff_of_pos {m : ℤ} (hm : 0 < m) :
    t.YLaurentCoeff m
      = (m.toNat.choose 2 : K) * (t.q : K) ^ m.toNat / (1 - (t.q : K) ^ m.toNat) := by
  simp only [YLaurentCoeff, if_pos hm]

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma YLaurentCoeff_of_neg {m : ℤ} (hm : m < 0) :
    t.YLaurentCoeff m = -(((-m).toNat + 1).choose 2 : K) / (1 - (t.q : K) ^ (-m).toNat) := by
  simp only [YLaurentCoeff, if_neg (not_lt.mpr hm.le), if_pos hm]

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma YLaurentCoeff_zero : t.YLaurentCoeff 0 = t.eisenstein 1 := by
  simp only [YLaurentCoeff, lt_self_iff_false, if_false]

/-- The inner joint family over `ℕ × ℕ`: the `(m)`-th geometric coefficient of the `Y`-term
`Yterm u (j+1)` on the inner side `‖q^{j+1}u‖ < 1`. -/
private def YinnerFamily (p : ℕ × ℕ) : K :=
  ((p.2 + 2).choose 2 : K) * ((t.q : K) ^ ((p.1 : ℤ) + 1) * (u : K)) ^ (p.2 + 2)

/-- The outer joint family over `ℕ × ℕ`: the `(m)`-th geometric coefficient of the `Y`-term
`Yterm u (-j)` on the outer side `1 < ‖q^{-j}u‖`. -/
private def YouterFamily (p : ℕ × ℕ) : K :=
  -(((p.2 + 2).choose 2 : K) * (((t.q : K) ^ (-(p.1 : ℤ)) * (u : K))⁻¹) ^ (p.2 + 1))

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma YinnerFamily_eq (j m : ℕ) :
    t.YinnerFamily u (j, m)
      = ((m + 2).choose 2 : K) * (u : K) ^ (m + 2) * ((t.q : K) ^ (m + 2)) ^ (j + 1) := by
  have hz : (t.q : K) ^ ((j : ℤ) + 1) = (t.q : K) ^ (j + 1) := by
    rw [(by push_cast; ring : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ)), zpow_natCast]
  simp only [YinnerFamily, hz, mul_pow]
  ring

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma YouterFamily_eq (j m : ℕ) :
    t.YouterFamily u (j, m)
      = -(((m + 2).choose 2 : K) * ((u : K)⁻¹) ^ (m + 1) * ((t.q : K) ^ (m + 1)) ^ j) := by
  have hz : ((t.q : K) ^ (-(j : ℤ)) * (u : K))⁻¹ = (t.q : K) ^ j * (u : K)⁻¹ := by
    rw [mul_inv, zpow_neg, inv_inv, zpow_natCast]
  simp only [YouterFamily, hz, mul_pow]
  ring

/-- **Inner half-collapse of `Y`.** On the inner side `‖q‖·‖u‖ < 1`, the `ℤ`-index sum
`∑_{n ≥ 1} Yterm u n` equals the closed-form one-sided power series
`∑_{m ≥ 0} [C(m+2,2)·q^{m+2}/(1-q^{m+2})]·u^{m+2}` (both summing to the same value `S`). -/
lemma Y_inner_collapse (h2 : ‖(t.q : K)‖ * ‖(u : K)‖ < 1) :
    ∃ S : K, HasSum (fun j : ℕ => t.Yterm u ((j : ℤ) + 1)) S ∧
      HasSum (fun m : ℕ =>
        ((m + 2).choose 2 : K) * (u : K) ^ (m + 2) * (t.q : K) ^ (m + 2)
          * (1 - (t.q : K) ^ (m + 2))⁻¹) S := by
  have hdom : Summable (fun p : ℕ × ℕ =>
      ‖(t.q : K)‖ ^ p.1 * (‖(t.q : K)‖ * ‖(u : K)‖) ^ p.2) :=
    Summable.mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one)
      (summable_geometric_of_lt_one (by positivity) h2)
      (fun _ => by positivity) (fun _ => by positivity)
  have hsum : Summable (t.YinnerFamily u) := by
    refine hdom.of_norm_bounded ?_
    intro p
    obtain ⟨j, m⟩ := p
    have hz : (t.q : K) ^ ((j : ℤ) + 1) = (t.q : K) ^ (j + 1) := by
      rw [(by push_cast; ring : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ)), zpow_natCast]
    have hb : ‖(t.q : K)‖ ^ (j + 1) * ‖(u : K)‖
        = ‖(t.q : K)‖ ^ j * (‖(t.q : K)‖ * ‖(u : K)‖) := by rw [pow_succ]; ring
    rw [YinnerFamily, hz, norm_mul, norm_pow, norm_mul, norm_pow]
    calc ‖((m + 2).choose 2 : K)‖ * (‖(t.q : K)‖ ^ (j + 1) * ‖(u : K)‖) ^ (m + 2)
        ≤ 1 * (‖(t.q : K)‖ ^ (j + 1) * ‖(u : K)‖) ^ (m + 2) := by
          apply mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K _)
          positivity
      _ = ‖(t.q : K)‖ ^ (j * (m + 2)) * (‖(t.q : K)‖ * ‖(u : K)‖) ^ (m + 2) := by
          rw [one_mul, hb, mul_pow, ← pow_mul]
      _ ≤ ‖(t.q : K)‖ ^ j * (‖(t.q : K)‖ * ‖(u : K)‖) ^ (m + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le
            (Nat.le_mul_of_pos_right j (by omega))
      _ ≤ ‖(t.q : K)‖ ^ j * (‖(t.q : K)‖ * ‖(u : K)‖) ^ m := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one (by positivity) h2.le (by omega)
  have hfibj : ∀ j : ℕ,
      HasSum (fun m : ℕ => t.YinnerFamily u (j, m)) (t.Yterm u ((j : ℤ) + 1)) := by
    intro j
    have hnorm : ‖(t.q : K) ^ ((j : ℤ) + 1) * (u : K)‖ < 1 := by
      rw [(by push_cast; ring : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ)), zpow_natCast, norm_mul,
        norm_pow]
      calc ‖(t.q : K)‖ ^ (j + 1) * ‖(u : K)‖
          ≤ ‖(t.q : K)‖ * ‖(u : K)‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            calc ‖(t.q : K)‖ ^ (j + 1) ≤ ‖(t.q : K)‖ ^ 1 :=
                  pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le (by omega)
              _ = ‖(t.q : K)‖ := pow_one _
        _ < 1 := h2
    simpa only [YinnerFamily] using t.Yterm_hasSum_of_norm_lt_one u ((j : ℤ) + 1) hnorm
  have hfibm : ∀ m : ℕ, HasSum (fun j : ℕ => t.YinnerFamily u (j, m))
      (((m + 2).choose 2 : K) * (u : K) ^ (m + 2) * (t.q : K) ^ (m + 2)
        * (1 - (t.q : K) ^ (m + 2))⁻¹) := by
    intro m
    simp only [t.YinnerFamily_eq u]
    have hx : ‖(t.q : K) ^ (m + 2)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) t.norm_lt_one (by omega)
    have hgeom := (hasSum_geom_succ' hx).mul_left (((m + 2).choose 2 : K) * (u : K) ^ (m + 2))
    have hval : ((m + 2).choose 2 : K) * (u : K) ^ (m + 2) * (t.q : K) ^ (m + 2)
        * (1 - (t.q : K) ^ (m + 2))⁻¹
        = ((m + 2).choose 2 : K) * (u : K) ^ (m + 2)
            * ((t.q : K) ^ (m + 2) * (1 - (t.q : K) ^ (m + 2))⁻¹) := by ring
    rw [hval]
    exact hgeom
  refine ⟨∑' p : ℕ × ℕ, t.YinnerFamily u p, hsum.hasSum.prod_fiberwise hfibj, ?_⟩
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsum.hasSum).prod_fiberwise hfibm

/-- **Outer half-collapse of `Y`.** On the outer side `1 < ‖u‖`, the `ℤ`-index sum
`∑_{n ≤ 0} Yterm u n` equals the closed-form one-sided power series in `u⁻¹`,
`∑_{m ≥ 0} -[C(m+2,2)/(1-q^{m+1})]·(u⁻¹)^{m+1}` (both summing to the same value `S`). -/
lemma Y_outer_collapse (h1 : 1 < ‖(u : K)‖) :
    ∃ S : K, HasSum (fun j : ℕ => t.Yterm u (-(j : ℤ))) S ∧
      HasSum (fun m : ℕ =>
        -(((m + 2).choose 2 : K) * ((u : K)⁻¹) ^ (m + 1) * (1 - (t.q : K) ^ (m + 1))⁻¹)) S := by
  have hdom : Summable (fun p : ℕ × ℕ =>
      ‖(t.q : K)‖ ^ p.1 * (‖(u : K)‖⁻¹) ^ p.2) :=
    Summable.mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one)
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1))
      (fun _ => by positivity) (fun _ => by positivity)
  have hinvlt : ‖(u : K)‖⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ h1).le
  have hsum : Summable (t.YouterFamily u) := by
    refine hdom.of_norm_bounded ?_
    intro p
    obtain ⟨j, m⟩ := p
    have hz : ((t.q : K) ^ (-(j : ℤ)) * (u : K))⁻¹ = (t.q : K) ^ j * (u : K)⁻¹ := by
      rw [mul_inv, zpow_neg, inv_inv, zpow_natCast]
    rw [YouterFamily, norm_neg, hz, norm_mul, norm_pow, norm_mul, norm_pow, norm_inv]
    calc ‖((m + 2).choose 2 : K)‖ * (‖(t.q : K)‖ ^ j * ‖(u : K)‖⁻¹) ^ (m + 1)
        ≤ 1 * (‖(t.q : K)‖ ^ j * ‖(u : K)‖⁻¹) ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K _)
          positivity
      _ = ‖(t.q : K)‖ ^ (j * (m + 1)) * (‖(u : K)‖⁻¹) ^ (m + 1) := by
          rw [one_mul, mul_pow, ← pow_mul]
      _ ≤ ‖(t.q : K)‖ ^ j * (‖(u : K)‖⁻¹) ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le
            (Nat.le_mul_of_pos_right j (by omega))
      _ ≤ ‖(t.q : K)‖ ^ j * (‖(u : K)‖⁻¹) ^ m := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one (by positivity) hinvlt (by omega)
  have hfibj : ∀ j : ℕ,
      HasSum (fun m : ℕ => t.YouterFamily u (j, m)) (t.Yterm u (-(j : ℤ))) := by
    intro j
    have hnorm : 1 < ‖(t.q : K) ^ (-(j : ℤ)) * (u : K)‖ := by
      rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast]
      have hp : (0 : ℝ) < ‖(t.q : K)‖ ^ j := pow_pos t.norm_q_pos j
      have hle : ‖(t.q : K)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) t.norm_lt_one.le
      calc (1 : ℝ) < ‖(u : K)‖ := h1
        _ ≤ (‖(t.q : K)‖ ^ j)⁻¹ * ‖(u : K)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (one_le_inv_iff₀.mpr ⟨hp, hle⟩)
    simpa only [YouterFamily] using t.Yterm_hasSum_of_one_lt_norm u (-(j : ℤ)) hnorm
  have hfibm : ∀ m : ℕ, HasSum (fun j : ℕ => t.YouterFamily u (j, m))
      (-(((m + 2).choose 2 : K) * ((u : K)⁻¹) ^ (m + 1) * (1 - (t.q : K) ^ (m + 1))⁻¹)) := by
    intro m
    simp only [t.YouterFamily_eq u]
    have hx : ‖(t.q : K) ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) t.norm_lt_one (by omega)
    exact ((hasSum_geometric_of_norm_lt_one hx).mul_left
      (((m + 2).choose 2 : K) * ((u : K)⁻¹) ^ (m + 1))).neg
  refine ⟨∑' p : ℕ × ℕ, t.YouterFamily u p, hsum.hasSum.prod_fiberwise hfibj, ?_⟩
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsum.hasSum).prod_fiberwise hfibm

/-- **The Tate coordinate `Y` as a two-sided Laurent series on the fundamental annulus.** For
`1 < ‖u‖` and `‖q‖·‖u‖ < 1` (equivalently `1 < ‖u‖ < ‖q‖⁻¹`),
`Y(u) = ∑' m : ℤ, YLaurentCoeff m · uᵐ`, a convergent two-sided Laurent series with
binomial-Eisenstein-type coefficients. This is the `Y`-coordinate companion of `X_hasSum_laurent`,
feeding the pole-cancellation Laurent development of the Weierstrass defect (#146). -/
theorem Y_hasSum_laurent (h1 : 1 < ‖(u : K)‖) (h2 : ‖(t.q : K)‖ * ‖(u : K)‖ < 1) :
    HasSum (fun m : ℤ => t.YLaurentCoeff m * (u : K) ^ m) (t.Y u) := by
  obtain ⟨Sin, hYin, hGin⟩ := t.Y_inner_collapse u h2
  obtain ⟨Sout, hYout, hGout⟩ := t.Y_outer_collapse u h1
  -- Split the `ℤ`-index sum of `Yterm` into `n ≥ 1` and `n ≤ 0`, identifying `∑' n, Yterm` with
  -- `Sin + Sout`.
  have hYpos : HasSum (fun n : ℤ => if 0 < n then t.Yterm u n else 0) Sin := by
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := by
      intro a b h; simpa using h
    apply (hinj.hasSum_iff ?_).mp
    · have hcomp : (fun n : ℤ => if 0 < n then t.Yterm u n else 0) ∘ (fun k : ℕ => (k : ℤ) + 1)
          = fun k : ℕ => t.Yterm u ((k : ℤ) + 1) := by
        funext k
        simp only [Function.comp_apply]
        rw [if_pos (by positivity)]
      rw [hcomp]; exact hYin
    · intro n hn
      rw [Set.mem_range] at hn
      have hn0 : ¬ (0 < n) := fun hpos => hn ⟨(n - 1).toNat, by omega⟩
      rw [if_neg hn0]
  have hYnp : HasSum (fun n : ℤ => if n ≤ 0 then t.Yterm u n else 0) Sout := by
    have hinj : Function.Injective (fun k : ℕ => -(k : ℤ)) := by
      intro a b h; simpa using h
    apply (hinj.hasSum_iff ?_).mp
    · have hcomp : (fun n : ℤ => if n ≤ 0 then t.Yterm u n else 0) ∘ (fun k : ℕ => -(k : ℤ))
          = fun k : ℕ => t.Yterm u (-(k : ℤ)) := by
        funext k
        simp only [Function.comp_apply]
        rw [if_pos (by omega)]
      rw [hcomp]; exact hYout
    · intro n hn
      rw [Set.mem_range] at hn
      have hn0 : ¬ (n ≤ 0) := fun hnp => hn ⟨(-n).toNat, by omega⟩
      rw [if_neg hn0]
  have hYsum : HasSum
      (fun n : ℤ => (if 0 < n then t.Yterm u n else 0) + (if n ≤ 0 then t.Yterm u n else 0))
      (Sin + Sout) := hYpos.add hYnp
  have hpart : (fun n : ℤ =>
      (if 0 < n then t.Yterm u n else 0) + (if n ≤ 0 then t.Yterm u n else 0)) = t.Yterm u := by
    funext n
    by_cases h : 0 < n
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  rw [hpart] at hYsum
  have htsum : ∑' n : ℤ, t.Yterm u n = Sin + Sout := hYsum.tsum_eq
  -- Assemble the Laurent series from the positive (`m ≥ 2`), negative (`m ≤ -1`), and constant
  -- pieces. The `m = 1` coefficient vanishes since `C(1,2) = 0`.
  have hGpos : HasSum (fun m : ℤ => if 0 < m then t.YLaurentCoeff m * (u : K) ^ m else 0) Sin := by
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 2) := by
      intro a b h; simpa using h
    apply (hinj.hasSum_iff ?_).mp
    · have hcomp :
          (fun m : ℤ => if 0 < m then t.YLaurentCoeff m * (u : K) ^ m else 0)
            ∘ (fun k : ℕ => (k : ℤ) + 2)
          = fun k : ℕ => ((k + 2).choose 2 : K) * (u : K) ^ (k + 2) * (t.q : K) ^ (k + 2)
              * (1 - (t.q : K) ^ (k + 2))⁻¹ := by
        funext k
        simp only [Function.comp_apply]
        rw [if_pos (by positivity : (0 : ℤ) < (k : ℤ) + 2),
          t.YLaurentCoeff_of_pos (by positivity : (0 : ℤ) < (k : ℤ) + 2)]
        rw [(by omega : ((k : ℤ) + 2).toNat = k + 2),
          (by push_cast; ring : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ)), zpow_natCast, div_eq_mul_inv]
        ring
      rw [hcomp]; exact hGin
    · intro m hm
      rw [Set.mem_range] at hm
      have hm1 : m ≤ 1 := by by_contra hlt; exact hm ⟨(m - 2).toNat, by omega⟩
      by_cases h0 : 0 < m
      · have hme : m = 1 := by omega
        subst hme
        have hc : (1 : ℤ).toNat.choose 2 = 0 := by decide
        rw [if_pos h0, t.YLaurentCoeff_of_pos h0, hc]
        simp
      · rw [if_neg h0]
  have hGneg : HasSum (fun m : ℤ => if m < 0 then t.YLaurentCoeff m * (u : K) ^ m else 0) Sout := by
    have hinj : Function.Injective (fun k : ℕ => -((k : ℤ) + 1)) := by
      intro a b h; simpa using h
    apply (hinj.hasSum_iff ?_).mp
    · have hcomp :
          (fun m : ℤ => if m < 0 then t.YLaurentCoeff m * (u : K) ^ m else 0)
            ∘ (fun k : ℕ => -((k : ℤ) + 1))
          = fun k : ℕ =>
              -(((k + 2).choose 2 : K) * ((u : K)⁻¹) ^ (k + 1) * (1 - (t.q : K) ^ (k + 1))⁻¹) := by
        funext k
        simp only [Function.comp_apply]
        rw [if_pos (by omega : -((k : ℤ) + 1) < 0),
          t.YLaurentCoeff_of_neg (by omega : -((k : ℤ) + 1) < 0)]
        rw [(by omega : (-(-((k : ℤ) + 1))).toNat + 1 = k + 2),
          (by omega : (-(-((k : ℤ) + 1))).toNat = k + 1),
          (by push_cast; ring : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ)), zpow_neg, zpow_natCast,
          ← inv_pow, div_eq_mul_inv]
        ring
      rw [hcomp]; exact hGout
    · intro m hm
      rw [Set.mem_range] at hm
      have hm0 : ¬ (m < 0) := fun hneg => hm ⟨(-m - 1).toNat, by omega⟩
      rw [if_neg hm0]
  have hGzero : HasSum (fun m : ℤ => if m = 0 then t.YLaurentCoeff m * (u : K) ^ m else 0)
      (t.eisenstein 1) := by
    have hfun : (fun m : ℤ => if m = 0 then t.YLaurentCoeff (0 : ℤ) * (u : K) ^ (0 : ℤ) else 0)
        = fun m : ℤ => if m = 0 then t.YLaurentCoeff m * (u : K) ^ m else 0 := by
      funext m
      by_cases hm : m = 0
      · subst hm; rfl
      · rw [if_neg hm, if_neg hm]
    have h0 : t.YLaurentCoeff (0 : ℤ) * (u : K) ^ (0 : ℤ) = t.eisenstein 1 := by
      rw [t.YLaurentCoeff_zero, zpow_zero, mul_one]
    have hbase := hasSum_ite_eq (0 : ℤ) (t.YLaurentCoeff (0 : ℤ) * (u : K) ^ (0 : ℤ))
    rw [hfun, h0] at hbase
    exact hbase
  have hG := (hGpos.add hGneg).add hGzero
  have hGfun : (fun m : ℤ =>
        ((if 0 < m then t.YLaurentCoeff m * (u : K) ^ m else 0)
          + (if m < 0 then t.YLaurentCoeff m * (u : K) ^ m else 0))
          + (if m = 0 then t.YLaurentCoeff m * (u : K) ^ m else 0))
      = fun m : ℤ => t.YLaurentCoeff m * (u : K) ^ m := by
    funext m
    rcases lt_trichotomy m 0 with h | h | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega)]; ring
    · subst h; simp
    · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; ring
  rw [hGfun] at hG
  have hval : Sin + Sout + t.eisenstein 1 = t.Y u := by
    rw [Y_apply, htsum]
  rwa [hval] at hG

end TateParameter

end TateCurvesTheta

end
end TateTateCurveCoordinateAnnulusLaurentY

section TateTateCurveWeierstrassIdentity

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/WeierstrassIdentity.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Tate parametrization Weierstrass identity: reduction to a `q`-periodic defect

For a Tate parameter `q` over a complete nonarchimedean field `K` and a point `u : Kˣ`
avoiding the `q`-orbit, Tate's analytic parametrization sends `u` to the affine point
`(X(u), Y(u))` on the Tate curve `E_q` (Silverman, *Advanced Topics*, Ch. V, Thm 3.1). The
statement that this point lies on `E_q` is the **Weierstrass identity**
```
Y(u)² + X(u)·Y(u) = X(u)³ + a₄(q)·X(u) + a₆(q).
```

This file develops the purely algebraic reduction of that membership statement. The full
identity itself is *not* proved here: its standard proofs either transport the `℘`-function
`q`-expansion identity from `ℂ` (a formal-power-series identity over `ℤ` verified analytically,
requiring the complex Weierstrass `℘`-theory that is not yet in the tree), or invoke a
nonarchimedean uniqueness principle for `q`-periodic functions with a prescribed divisor
(also not yet in the tree). What *is* established here is a clean, unconditional reduction that
isolates exactly the analytic content still to be supplied.

## Main definitions

* `TateCurvesTheta.TateParameter.tateDefect`: the **Weierstrass defect**
  `Y(u)² + X(u)·Y(u) - (X(u)³ + a₄·X(u) + a₆)`, whose vanishing is the Weierstrass identity.

## Main results

* `TateParameter.tateCurve_equation_iff`: the abstract predicate `E_q.Equation x y` unfolds to
  the concrete Weierstrass equation `y² + x·y = x³ + a₄·x + a₆` of the Tate curve.
* `TateParameter.tatePoint_equation_iff`: the Tate point `(X(u), Y(u))` lies on `E_q` **iff**
  the Weierstrass defect `tateDefect u` vanishes.
* `TateParameter.tateDefect_q_smul`: the Weierstrass defect is `q`-periodic,
  `tateDefect (q·u) = tateDefect u`, a direct consequence of the `q`-periodicity `X_q_smul`,
  `Y_q_smul` of the coordinate functions. This is the invariance underlying the
  elliptic-function-uniqueness route to the full identity: the defect descends to a function on
  the analytic quotient `Kˣ/qᶻ`, and the outstanding task is to show that function is
  identically zero.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K)

/-- **Concrete Weierstrass equation of the Tate curve.** The abstract predicate
`E_q.Equation x y` (vanishing of the Weierstrass polynomial) unfolds, using the Tate
`a`-invariants `a₁ = 1`, `a₂ = a₃ = 0`, `a₄`, `a₆`, to the classical equation
`y² + x·y = x³ + a₄·x + a₆`. Purely algebraic; needs no analytic hypotheses. -/
lemma tateCurve_equation_iff (x y : K) :
    t.tateCurve.toAffine.Equation x y ↔ y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆ := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [tateCurve_a₁, tateCurve_a₂, tateCurve_a₃, tateCurve_a₄, tateCurve_a₆]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- The **Weierstrass defect** of the Tate point `(X(u), Y(u))`:
`Y(u)² + X(u)·Y(u) - (X(u)³ + a₄·X(u) + a₆)`. The Weierstrass identity of Silverman's
Thm 3.1 is exactly the statement that this defect vanishes for every `u` off the `q`-orbit. -/
def tateDefect (u : Kˣ) : K :=
  t.Y u ^ 2 + t.X u * t.Y u - (t.X u ^ 3 + t.a₄ * t.X u + t.a₆)

lemma tateDefect_apply (u : Kˣ) :
    t.tateDefect u = t.Y u ^ 2 + t.X u * t.Y u - (t.X u ^ 3 + t.a₄ * t.X u + t.a₆) := rfl

/-- **Reduction of the Weierstrass identity to the vanishing of the defect.** The Tate point
`(X(u), Y(u))` lies on the Tate curve `E_q` if and only if `tateDefect u = 0`. This converts the
membership goal `tatePoint_mem` into the analytic identity `tateDefect u = 0`. -/
lemma tatePoint_equation_iff (u : Kˣ) :
    t.tateCurve.toAffine.Equation (t.X u) (t.Y u) ↔ t.tateDefect u = 0 := by
  rw [tateCurve_equation_iff, tateDefect_apply, sub_eq_zero]

/-- **`q`-periodicity of the Weierstrass defect.** Because both coordinate functions are
`q`-periodic (`X_q_smul`, `Y_q_smul`) and the coefficients `a₄`, `a₆` are constants, the defect
satisfies `tateDefect (q·u) = tateDefect u`. Hence it descends to a well-defined function on the
analytic quotient `Kˣ/qᶻ`; proving that this descended function is identically zero (via
nonarchimedean elliptic-function uniqueness, or the `℘`-expansion transport) is exactly the
outstanding analytic input to the full identity. Unconditional. -/
lemma tateDefect_q_smul (u : Kˣ) : t.tateDefect (t.q * u) = t.tateDefect u := by
  simp only [tateDefect_apply, t.X_q_smul, t.Y_q_smul]

end TateParameter

end TateCurvesTheta

end
end TateTateCurveWeierstrassIdentity
