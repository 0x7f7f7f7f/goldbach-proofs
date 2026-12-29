import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateDiscriminant
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateCoordinates
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateGroupLaw

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TateUniformization in the Goldbach archive (Apache-2.0).

section TateTateCurveSphereBounds

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/SphereBounds.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Leading-term bounds for the Tate coordinates on the unit sphere and the middle annulus

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the Tate
coordinate series `X(u) = ∑' n, qⁿu/(1-qⁿu)² - 2s₁(q)` and
`Y(u) = ∑' n, (qⁿu)²/(1-qⁿu)³ + s₁(q)` are dominated by finitely many leading terms on each
norm regime of the fundamental annulus `‖q‖ < ‖u‖ ≤ 1`:

* on the **unit sphere** `‖u‖ = 1` the `n = 0` term dominates, and
  `X(u) = u/(1-u)² + O(q)`, `Y(u) = u²/(1-u)³ + O(q)`;
* on the **middle annulus** `‖q‖ < ‖u‖ < 1` the two terms `n = 0` and `n = -1` dominate, and
  `X(u) = Xterm₀ + Xterm₋₁ + O(q)`, `Y(u) = Yterm₀ + Yterm₋₁ + O(q)`.

This is the estimate layer for the surjectivity of the Tate parametrization: matching an
affine point `(x, y)` of `E_q` against these expansions pins the candidate parameter `u` down
to a leading term plus an `O(q)`-perturbation. The file also records the exact norms of the
leading terms (via the ultrametric isosceles law `‖1 - w‖ = max 1 ‖w‖`) and the curve-side
norm classification: any affine point with `‖x‖ ≤ 1` has `‖y‖ ≤ 1`, and in the deep zone
`‖x‖² ≤ ‖q‖` the Weierstrass equation forces `‖y‖² = ‖q‖` with `‖x‖ ≤ ‖y‖`.

## Main results

* `TateParameter.norm_X_sub_node_le`, `TateParameter.norm_Y_sub_node_le`: on `‖u‖ = 1`,
  `‖X(u) - u/(1-u)²‖ ≤ ‖q‖` and `‖Y(u) - u²/(1-u)³‖ ≤ ‖q‖`.
* `TateParameter.norm_X_sub_annulus_le`, `TateParameter.norm_Y_sub_annulus_le`: on
  `‖q‖ < ‖u‖ < 1`, the sum minus its `n = 0` and `n = -1` terms has norm `≤ ‖q‖`.
* `TateParameter.norm_Xterm_zero`, `norm_Xterm_neg_one`, `norm_Yterm_zero`,
  `norm_Yterm_neg_one`: the exact leading-term norms `‖u‖`, `‖q‖/‖u‖`, `‖u‖²`, `‖q‖/‖u‖`.
* `TateParameter.norm_y_le_one_of_norm_x_le_one`: curve-side integrality — `‖x‖ ≤ 1` forces
  `‖y‖ ≤ 1` on `E_q`.
* `TateParameter.norm_y_sq_eq_of_node`: curve-side deep-zone classification — `‖x‖² ≤ ‖q‖`
  and `‖x‖ < 1` force `‖y‖² = ‖q‖` and `‖x‖ ≤ ‖y‖` on `E_q`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* P. Roquette, *Analytic theory of elliptic functions over local fields*.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K)

/-! ### Closed forms of the leading terms -/

/-- The `n = 0` term of the `X`-coordinate series is `u/(1-u)²`. -/
lemma Xterm_zero_apply (u : Kˣ) : t.Xterm u 0 = (u : K) / (1 - (u : K)) ^ 2 := by
  rw [Xterm_apply, zpow_zero, one_mul]

/-- The `n = 0` term of the `Y`-coordinate series is `u²/(1-u)³`. -/
lemma Yterm_zero_apply (u : Kˣ) : t.Yterm u 0 = (u : K) ^ 2 / (1 - (u : K)) ^ 3 := by
  rw [Yterm_apply, zpow_zero, one_mul]

section Nonarchimedean

variable [IsUltrametricDist K]

/-! ### Exact norms of a single coordinate term

Writing `w = qⁿu`, the isosceles law `‖1 - w‖ = max 1 ‖w‖` gives `‖Xterm‖ = ‖w‖` and
`‖Yterm‖ = ‖w‖²` for `‖w‖ < 1`, and `‖Xterm‖ = ‖Yterm‖ = ‖w‖⁻¹` for `‖w‖ > 1`. -/

/-- For `‖qⁿu‖ < 1` the `X`-term has norm exactly `‖qⁿu‖`. -/
lemma norm_Xterm_of_norm_lt_one {u : Kˣ} {n : ℤ} (h : ‖(t.q : K) ^ n * (u : K)‖ < 1) :
    ‖t.Xterm u n‖ = ‖(t.q : K) ^ n * (u : K)‖ := by
  rw [Xterm_apply, norm_div, norm_pow, norm_one_sub_of_norm_ne_one h.ne,
    max_eq_left h.le, one_pow, div_one]

/-- For `‖qⁿu‖ > 1` the `X`-term has norm exactly `‖qⁿu‖⁻¹`. -/
lemma norm_Xterm_of_one_lt_norm {u : Kˣ} {n : ℤ} (h : 1 < ‖(t.q : K) ^ n * (u : K)‖) :
    ‖t.Xterm u n‖ = ‖(t.q : K) ^ n * (u : K)‖⁻¹ := by
  have h0 : ‖(t.q : K) ^ n * (u : K)‖ ≠ 0 := (lt_trans one_pos h).ne'
  rw [Xterm_apply, norm_div, norm_pow, norm_one_sub_of_norm_ne_one h.ne',
    max_eq_right h.le, pow_two, div_mul_cancel_left₀ h0]

/-- For `‖qⁿu‖ < 1` the `Y`-term has norm exactly `‖qⁿu‖²`. -/
lemma norm_Yterm_of_norm_lt_one {u : Kˣ} {n : ℤ} (h : ‖(t.q : K) ^ n * (u : K)‖ < 1) :
    ‖t.Yterm u n‖ = ‖(t.q : K) ^ n * (u : K)‖ ^ 2 := by
  rw [Yterm_apply, norm_div, norm_pow, norm_pow, norm_one_sub_of_norm_ne_one h.ne,
    max_eq_left h.le, one_pow, div_one]

/-- For `‖qⁿu‖ > 1` the `Y`-term has norm exactly `‖qⁿu‖⁻¹`. -/
lemma norm_Yterm_of_one_lt_norm {u : Kˣ} {n : ℤ} (h : 1 < ‖(t.q : K) ^ n * (u : K)‖) :
    ‖t.Yterm u n‖ = ‖(t.q : K) ^ n * (u : K)‖⁻¹ := by
  have h0 : ‖(t.q : K) ^ n * (u : K)‖ ≠ 0 := (lt_trans one_pos h).ne'
  rw [Yterm_apply, norm_div, norm_pow, norm_pow, norm_one_sub_of_norm_ne_one h.ne',
    max_eq_right h.le,
    show ‖(t.q : K) ^ n * (u : K)‖ ^ 3
      = ‖(t.q : K) ^ n * (u : K)‖ ^ 2 * ‖(t.q : K) ^ n * (u : K)‖ from by ring,
    div_mul_cancel_left₀ (pow_ne_zero 2 h0)]

/-! ### Exact norms of the leading terms on the middle annulus -/

/-- On `‖u‖ < 1` the leading `X`-term has norm `‖u‖`. -/
lemma norm_Xterm_zero {u : Kˣ} (hhi : ‖(u : K)‖ < 1) : ‖t.Xterm u 0‖ = ‖(u : K)‖ := by
  have h : ‖(t.q : K) ^ (0 : ℤ) * (u : K)‖ < 1 := by rwa [zpow_zero, one_mul]
  have := t.norm_Xterm_of_norm_lt_one h
  rwa [zpow_zero, one_mul] at this

/-- On `‖u‖ < 1` the leading `Y`-term has norm `‖u‖²`. -/
lemma norm_Yterm_zero {u : Kˣ} (hhi : ‖(u : K)‖ < 1) : ‖t.Yterm u 0‖ = ‖(u : K)‖ ^ 2 := by
  have h : ‖(t.q : K) ^ (0 : ℤ) * (u : K)‖ < 1 := by rwa [zpow_zero, one_mul]
  have := t.norm_Yterm_of_norm_lt_one h
  rwa [zpow_zero, one_mul] at this

omit [IsUltrametricDist K] in
/-- The norm `‖u/q‖ = ‖u‖/‖q‖` of the base point of the `n = -1` term. -/
private lemma norm_qzpow_neg_one_mul (u : Kˣ) :
    ‖(t.q : K) ^ (-1 : ℤ) * (u : K)‖ = ‖(u : K)‖ / ‖(t.q : K)‖ := by
  rw [norm_mul, norm_zpow, zpow_neg_one, inv_mul_eq_div]

/-- On `‖q‖ < ‖u‖` the subleading `X`-term (`n = -1`) has norm `‖q‖/‖u‖`. -/
lemma norm_Xterm_neg_one {u : Kˣ} (hlo : ‖(t.q : K)‖ < ‖(u : K)‖) :
    ‖t.Xterm u (-1)‖ = ‖(t.q : K)‖ / ‖(u : K)‖ := by
  have h1 : 1 < ‖(t.q : K) ^ (-1 : ℤ) * (u : K)‖ := by
    rw [t.norm_qzpow_neg_one_mul u]
    exact (one_lt_div t.norm_q_pos).mpr hlo
  rw [t.norm_Xterm_of_one_lt_norm h1, t.norm_qzpow_neg_one_mul u, inv_div]

/-- On `‖q‖ < ‖u‖` the subleading `Y`-term (`n = -1`) has norm `‖q‖/‖u‖`.

Note the exact norm is `‖q‖/‖u‖` and **not** `(‖q‖/‖u‖)²`: for `‖w‖ > 1` the `Y`-term
`w²/(1-w)³` has norm `‖w‖²/‖w‖³ = ‖w‖⁻¹`, here with `w = u/q`. -/
lemma norm_Yterm_neg_one {u : Kˣ} (hlo : ‖(t.q : K)‖ < ‖(u : K)‖) :
    ‖t.Yterm u (-1)‖ = ‖(t.q : K)‖ / ‖(u : K)‖ := by
  have h1 : 1 < ‖(t.q : K) ^ (-1 : ℤ) * (u : K)‖ := by
    rw [t.norm_qzpow_neg_one_mul u]
    exact (one_lt_div t.norm_q_pos).mpr hlo
  rw [t.norm_Yterm_of_one_lt_norm h1, t.norm_qzpow_neg_one_mul u, inv_div]

/-! ### Uniform `O(q)`-bounds on the non-leading terms -/

/-- If the base point is small, `‖qⁿu‖ ≤ ‖q‖`, then both coordinate terms are `O(q)`. -/
private lemma norm_term_le_of_norm_le {u : Kˣ} {n : ℤ}
    (h : ‖(t.q : K) ^ n * (u : K)‖ ≤ ‖(t.q : K)‖) :
    ‖t.Xterm u n‖ ≤ ‖(t.q : K)‖ ∧ ‖t.Yterm u n‖ ≤ ‖(t.q : K)‖ := by
  have h1 : ‖(t.q : K) ^ n * (u : K)‖ < 1 := lt_of_le_of_lt h t.norm_lt_one
  refine ⟨by rw [t.norm_Xterm_of_norm_lt_one h1]; exact h, ?_⟩
  rw [t.norm_Yterm_of_norm_lt_one h1]
  calc ‖(t.q : K) ^ n * (u : K)‖ ^ 2
      = ‖(t.q : K) ^ n * (u : K)‖ * ‖(t.q : K) ^ n * (u : K)‖ := pow_two _
    _ ≤ ‖(t.q : K)‖ * 1 := mul_le_mul h h1.le (norm_nonneg _) t.norm_q_pos.le
    _ = ‖(t.q : K)‖ := mul_one _

/-- If the base point is large, `‖q‖⁻¹ ≤ ‖qⁿu‖`, then both coordinate terms are `O(q)`. -/
private lemma norm_term_le_of_inv_norm_le {u : Kˣ} {n : ℤ}
    (h : ‖(t.q : K)‖⁻¹ ≤ ‖(t.q : K) ^ n * (u : K)‖) :
    ‖t.Xterm u n‖ ≤ ‖(t.q : K)‖ ∧ ‖t.Yterm u n‖ ≤ ‖(t.q : K)‖ := by
  have h1 : 1 < ‖(t.q : K) ^ n * (u : K)‖ :=
    lt_of_lt_of_le ((one_lt_inv₀ t.norm_q_pos).mpr t.norm_lt_one) h
  have hbound : ‖(t.q : K) ^ n * (u : K)‖⁻¹ ≤ ‖(t.q : K)‖ := by
    calc ‖(t.q : K) ^ n * (u : K)‖⁻¹
        ≤ (‖(t.q : K)‖⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr t.norm_q_pos) h
      _ = ‖(t.q : K)‖ := inv_inv _
  exact ⟨by rw [t.norm_Xterm_of_one_lt_norm h1]; exact hbound,
    by rw [t.norm_Yterm_of_one_lt_norm h1]; exact hbound⟩

/-- **Unit-sphere tail bound.** For `‖u‖ = 1` and `n ≠ 0`, both coordinate terms are
`O(q)`: the base point `qⁿu` has norm `‖q‖ⁿ ≤ ‖q‖` for `n ≥ 1` and `‖q‖ⁿ ≥ ‖q‖⁻¹` for
`n ≤ -1`. -/
private lemma norm_term_le_sphere {u : Kˣ} (hu : ‖(u : K)‖ = 1) {n : ℤ} (hn : n ≠ 0) :
    ‖t.Xterm u n‖ ≤ ‖(t.q : K)‖ ∧ ‖t.Yterm u n‖ ≤ ‖(t.q : K)‖ := by
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := t.norm_q_pos
  have hbase : ‖(t.q : K) ^ n * (u : K)‖ = ‖(t.q : K)‖ ^ n := by
    rw [norm_mul, norm_zpow, hu, mul_one]
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine t.norm_term_le_of_inv_norm_le ?_
    rw [hbase]
    calc ‖(t.q : K)‖⁻¹ = ‖(t.q : K)‖ ^ (-1 : ℤ) := (zpow_neg_one _).symm
      _ ≤ ‖(t.q : K)‖ ^ n :=
          zpow_le_zpow_right_of_le_one₀ hq0 t.norm_lt_one.le (by omega)
  · refine t.norm_term_le_of_norm_le ?_
    rw [hbase]
    calc ‖(t.q : K)‖ ^ n ≤ ‖(t.q : K)‖ ^ (1 : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ hq0 t.norm_lt_one.le (by omega)
      _ = ‖(t.q : K)‖ := zpow_one _

/-- **Middle-annulus tail bound.** For `‖q‖ < ‖u‖ < 1` and `n ∉ {0, -1}`, both coordinate
terms are `O(q)`: the base point has norm `‖q‖ⁿ‖u‖ ≤ ‖q‖‖u‖ ≤ ‖q‖` for `n ≥ 1` and
`‖q‖ⁿ‖u‖ ≥ ‖q‖⁻²‖u‖ > ‖q‖⁻¹` for `n ≤ -2`. -/
private lemma norm_term_le_annulus {u : Kˣ} (hlo : ‖(t.q : K)‖ < ‖(u : K)‖)
    (hhi : ‖(u : K)‖ < 1) {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    ‖t.Xterm u n‖ ≤ ‖(t.q : K)‖ ∧ ‖t.Yterm u n‖ ≤ ‖(t.q : K)‖ := by
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := t.norm_q_pos
  have hbase : ‖(t.q : K) ^ n * (u : K)‖ = ‖(t.q : K)‖ ^ n * ‖(u : K)‖ := by
    rw [norm_mul, norm_zpow]
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · -- `n ≤ -2`
    refine t.norm_term_le_of_inv_norm_le ?_
    rw [hbase]
    have hpow : ‖(t.q : K)‖ ^ (-2 : ℤ) * ‖(t.q : K)‖ = ‖(t.q : K)‖⁻¹ := by
      rw [show (-2 : ℤ) = -1 + -1 from by norm_num, zpow_add₀ hq0.ne', zpow_neg_one]
      exact inv_mul_cancel_right₀ hq0.ne' _
    calc ‖(t.q : K)‖⁻¹ = ‖(t.q : K)‖ ^ (-2 : ℤ) * ‖(t.q : K)‖ := hpow.symm
      _ ≤ ‖(t.q : K)‖ ^ (-2 : ℤ) * ‖(u : K)‖ :=
          mul_le_mul_of_nonneg_left hlo.le (zpow_pos hq0 _).le
      _ ≤ ‖(t.q : K)‖ ^ n * ‖(u : K)‖ :=
          mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right_of_le_one₀ hq0 t.norm_lt_one.le (by omega)) (norm_nonneg _)
  · -- `n ≥ 1`
    refine t.norm_term_le_of_norm_le ?_
    rw [hbase]
    have hq_le : ‖(t.q : K)‖ ^ n ≤ ‖(t.q : K)‖ := by
      calc ‖(t.q : K)‖ ^ n ≤ ‖(t.q : K)‖ ^ (1 : ℤ) :=
            zpow_le_zpow_right_of_le_one₀ hq0 t.norm_lt_one.le (by omega)
        _ = ‖(t.q : K)‖ := zpow_one _
    calc ‖(t.q : K)‖ ^ n * ‖(u : K)‖
        ≤ ‖(t.q : K)‖ * ‖(u : K)‖ := mul_le_mul_of_nonneg_right hq_le (norm_nonneg _)
      _ ≤ ‖(t.q : K)‖ * 1 := mul_le_mul_of_nonneg_left hhi.le hq0.le
      _ = ‖(t.q : K)‖ := mul_one _

variable [CompleteSpace K]

/-- The Eisenstein constant of the `X`-series is `O(q)`: `‖2 s₁(q)‖ ≤ ‖q‖`. -/
private lemma norm_two_mul_eisenstein_le : ‖2 * t.eisenstein 1‖ ≤ ‖(t.q : K)‖ := by
  rw [norm_mul]
  calc ‖(2 : K)‖ * ‖t.eisenstein 1‖
      ≤ 1 * ‖(t.q : K)‖ := by
        gcongr
        · simpa using IsUltrametricDist.norm_natCast_le_one K 2
        · exact t.norm_eisenstein_le 1
    _ = ‖(t.q : K)‖ := one_mul _

/-! ### Leading-term approximation on the unit sphere -/

/-- **Unit-sphere approximation of `X`.** For `‖u‖ = 1` the Tate `X`-coordinate is the
node coordinate `u/(1-u)²` up to an error of norm `≤ ‖q‖`: every series term with `n ≠ 0`
and the Eisenstein constant are `O(q)`. -/
theorem norm_X_sub_node_le {u : Kˣ} (hu : ‖(u : K)‖ = 1) :
    ‖t.X u - (u : K) / (1 - (u : K)) ^ 2‖ ≤ ‖(t.q : K)‖ := by
  have hkey : t.X u - (u : K) / (1 - (u : K)) ^ 2
      = (∑' n : ℤ, if n = 0 then 0 else t.Xterm u n) - 2 * t.eisenstein 1 := by
    rw [X_apply, (t.Xterm_summable u).tsum_eq_add_tsum_ite 0, t.Xterm_zero_apply u]
    ring
  rw [hkey, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · rw [if_pos hn, norm_zero]; exact norm_nonneg _
    · rw [if_neg hn]
      exact (t.norm_term_le_sphere hu hn).1
  · rw [norm_neg]
    exact t.norm_two_mul_eisenstein_le

/-- **Unit-sphere approximation of `Y`.** For `‖u‖ = 1` the Tate `Y`-coordinate is the
node coordinate `u²/(1-u)³` up to an error of norm `≤ ‖q‖`. -/
theorem norm_Y_sub_node_le {u : Kˣ} (hu : ‖(u : K)‖ = 1) :
    ‖t.Y u - (u : K) ^ 2 / (1 - (u : K)) ^ 3‖ ≤ ‖(t.q : K)‖ := by
  have hkey : t.Y u - (u : K) ^ 2 / (1 - (u : K)) ^ 3
      = (∑' n : ℤ, if n = 0 then 0 else t.Yterm u n) + t.eisenstein 1 := by
    rw [Y_apply, (t.Yterm_summable u).tsum_eq_add_tsum_ite 0, t.Yterm_zero_apply u]
    ring
  rw [hkey]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · rw [if_pos hn, norm_zero]; exact norm_nonneg _
    · rw [if_neg hn]
      exact (t.norm_term_le_sphere hu hn).2
  · exact t.norm_eisenstein_le 1

/-! ### Leading-term approximation on the middle annulus -/

/-- **Middle-annulus approximation of `X`.** For `‖q‖ < ‖u‖ < 1` the Tate `X`-coordinate
is the sum of its `n = 0` and `n = -1` terms up to an error of norm `≤ ‖q‖`. -/
theorem norm_X_sub_annulus_le {u : Kˣ} (hlo : ‖(t.q : K)‖ < ‖(u : K)‖)
    (hhi : ‖(u : K)‖ < 1) :
    ‖t.X u - t.Xterm u 0 - t.Xterm u (-1)‖ ≤ ‖(t.q : K)‖ := by
  classical
  have hg : Summable (fun n : ℤ => if n = 0 then 0 else t.Xterm u n) := by
    have heq : (fun n : ℤ => if n = 0 then 0 else t.Xterm u n)
        = Function.update (t.Xterm u) 0 0 := by
      funext n
      rw [Function.update_apply]
    rw [heq]
    exact (t.Xterm_summable u).update 0 0
  have hkey : t.X u - t.Xterm u 0 - t.Xterm u (-1)
      = (∑' n : ℤ, if n = -1 then 0 else if n = 0 then 0 else t.Xterm u n)
        - 2 * t.eisenstein 1 := by
    rw [X_apply, (t.Xterm_summable u).tsum_eq_add_tsum_ite 0, hg.tsum_eq_add_tsum_ite (-1)]
    rw [if_neg (by norm_num : ¬ ((-1 : ℤ) = 0))]
    ring
  rw [hkey, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
    by_cases hn1 : n = -1
    · rw [if_pos hn1, norm_zero]; exact norm_nonneg _
    · rw [if_neg hn1]
      by_cases hn0 : n = 0
      · rw [if_pos hn0, norm_zero]; exact norm_nonneg _
      · rw [if_neg hn0]
        exact (t.norm_term_le_annulus hlo hhi hn0 hn1).1
  · rw [norm_neg]
    exact t.norm_two_mul_eisenstein_le

/-- **Middle-annulus approximation of `Y`.** For `‖q‖ < ‖u‖ < 1` the Tate `Y`-coordinate
is the sum of its `n = 0` and `n = -1` terms up to an error of norm `≤ ‖q‖`. -/
theorem norm_Y_sub_annulus_le {u : Kˣ} (hlo : ‖(t.q : K)‖ < ‖(u : K)‖)
    (hhi : ‖(u : K)‖ < 1) :
    ‖t.Y u - t.Yterm u 0 - t.Yterm u (-1)‖ ≤ ‖(t.q : K)‖ := by
  classical
  have hg : Summable (fun n : ℤ => if n = 0 then 0 else t.Yterm u n) := by
    have heq : (fun n : ℤ => if n = 0 then 0 else t.Yterm u n)
        = Function.update (t.Yterm u) 0 0 := by
      funext n
      rw [Function.update_apply]
    rw [heq]
    exact (t.Yterm_summable u).update 0 0
  have hkey : t.Y u - t.Yterm u 0 - t.Yterm u (-1)
      = (∑' n : ℤ, if n = -1 then 0 else if n = 0 then 0 else t.Yterm u n)
        + t.eisenstein 1 := by
    rw [Y_apply, (t.Yterm_summable u).tsum_eq_add_tsum_ite 0, hg.tsum_eq_add_tsum_ite (-1)]
    rw [if_neg (by norm_num : ¬ ((-1 : ℤ) = 0))]
    ring
  rw [hkey]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
    by_cases hn1 : n = -1
    · rw [if_pos hn1, norm_zero]; exact norm_nonneg _
    · rw [if_neg hn1]
      by_cases hn0 : n = 0
      · rw [if_pos hn0, norm_zero]; exact norm_nonneg _
      · rw [if_neg hn0]
        exact (t.norm_term_le_annulus hlo hhi hn0 hn1).2
  · exact t.norm_eisenstein_le 1

/-! ### Curve-side norm classification -/

/-- **Integral points stay integral.** On the Tate curve `y² + xy = x³ + a₄x + a₆`
(`TameResidueChar K`; only `12 ≠ 0` is used), an affine point with `‖x‖ ≤ 1` has `‖y‖ ≤ 1`:
otherwise `‖y² + xy‖ = ‖y‖² > 1` would exceed the norm of the right-hand side, which is `≤ 1` by the
integrality `‖a₄‖, ‖a₆‖ ≤ ‖q‖ < 1`. -/
theorem norm_y_le_one_of_norm_x_le_one (h12 : TameResidueChar K) {x y : K}
    (hxy : y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  have hy0 : (0 : ℝ) < ‖y‖ := lt_trans one_pos hcon
  have hxy_lt : ‖x‖ * ‖y‖ < ‖y‖ * ‖y‖ :=
    mul_lt_mul_of_pos_right (lt_of_le_of_lt hx hcon) hy0
  have hne : ‖y ^ 2‖ ≠ ‖x * y‖ := by
    rw [norm_pow, norm_mul, pow_two]
    exact hxy_lt.ne'
  have hL : ‖y ^ 2 + x * y‖ = ‖y‖ ^ 2 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_pow, norm_mul]
    exact max_eq_left (by rw [pow_two]; exact hxy_lt.le)
  have hR : ‖x ^ 3 + t.a₄ * x + t.a₆‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hx
      · rw [norm_mul]
        exact mul_le_one₀ (t.norm_a₄_le.trans t.norm_lt_one.le) (norm_nonneg _) hx
    · exact (t.norm_a₆_le h12.2).trans t.norm_lt_one.le
  have hcontra : ‖y‖ ^ 2 ≤ 1 := by
    rw [← hL, hxy]
    exact hR
  nlinarith

/-- **Deep-zone norm classification on the Tate curve.** For an affine point of `E_q` with
`‖x‖² ≤ ‖q‖` and `‖x‖ < 1` (`TameResidueChar K`; only `12 ≠ 0` is used), the right-hand side
`x³ + a₄x + a₆` of the Weierstrass equation has norm exactly `‖q‖` — its leading term is
`a₆ = -q + O(q²)` — and the ultrametric analysis of `‖y‖·‖y + x‖ = ‖q‖` forces
`‖y‖² = ‖q‖` together with `‖x‖ ≤ ‖y‖`.

The a-priori disjunction (either `‖y‖² = ‖q‖`, or the boundary case `‖x‖² = ‖q‖` with
`‖y‖ ≤ ‖x‖`) collapses: `‖y‖ < ‖x‖` would give `‖q‖ = ‖y‖·‖x‖ < ‖x‖² ≤ ‖q‖`, and
`‖y‖ = ‖x‖` forces `‖x‖² = ‖q‖ = ‖y‖²`, so the first branch always holds. -/
theorem norm_y_sq_eq_of_node (h12 : TameResidueChar K) {x y : K}
    (hxy : y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆)
    (hx : ‖x‖ ^ 2 ≤ ‖(t.q : K)‖) (hx1 : ‖x‖ < 1) :
    ‖y‖ ^ 2 = ‖(t.q : K)‖ ∧ ‖x‖ ≤ ‖y‖ := by
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := t.norm_q_pos
  -- the non-`q` part of the right-hand side is strictly smaller than `‖q‖`
  have hsmall : ‖x ^ 3 + t.a₄ * x + (t.a₆ + (t.q : K))‖ < ‖(t.q : K)‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_pow]
        nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_left hx (norm_nonneg x),
          mul_lt_mul_of_pos_right hx1 hq0]
      · rw [norm_mul]
        nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_right t.norm_a₄_le (norm_nonneg x),
          mul_lt_mul_of_pos_left hx1 hq0]
    · exact lt_of_le_of_lt (t.norm_a₆_add_q_le h12.2) t.norm_q_sq_lt
  -- hence the right-hand side has norm exactly `‖q‖`
  have hRHS : ‖x ^ 3 + t.a₄ * x + t.a₆‖ = ‖(t.q : K)‖ := by
    have hrw : x ^ 3 + t.a₄ * x + t.a₆
        = (x ^ 3 + t.a₄ * x + (t.a₆ + (t.q : K))) + -(t.q : K) := by ring
    rw [hrw, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg]; exact hsmall.ne), norm_neg, max_eq_right hsmall.le]
  have hL : ‖y‖ * ‖y + x‖ = ‖(t.q : K)‖ := by
    rw [← norm_mul, show y * (y + x) = y ^ 2 + x * y from by ring, hxy]
    exact hRHS
  rcases lt_trichotomy ‖y‖ ‖x‖ with hlt | heq | hgt
  · -- `‖y‖ < ‖x‖` is impossible: `‖q‖ = ‖y‖·‖x‖ < ‖x‖² ≤ ‖q‖`
    exfalso
    have hx0 : (0 : ℝ) < ‖x‖ := lt_of_le_of_lt (norm_nonneg y) hlt
    have hyx : ‖y + x‖ = ‖x‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
    rw [hyx] at hL
    nlinarith [mul_lt_mul_of_pos_right hlt hx0]
  · -- `‖y‖ = ‖x‖` forces the boundary `‖x‖² = ‖q‖ = ‖y‖²`
    have hyx_le : ‖y + x‖ ≤ ‖y‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      exact le_of_eq (by rw [← heq, max_self])
    have hQle : ‖(t.q : K)‖ ≤ ‖y‖ ^ 2 := by
      calc ‖(t.q : K)‖ = ‖y‖ * ‖y + x‖ := hL.symm
        _ ≤ ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_left hyx_le (norm_nonneg y)
        _ = ‖y‖ ^ 2 := (pow_two _).symm
    have hyQ : ‖y‖ ^ 2 ≤ ‖(t.q : K)‖ := by
      rw [heq]
      exact hx
    exact ⟨le_antisymm hyQ hQle, le_of_eq heq.symm⟩
  · -- `‖x‖ < ‖y‖`: the generic branch `‖y‖² = ‖q‖`
    have hyx : ‖y + x‖ = ‖y‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hgt.ne', max_eq_left hgt.le]
    rw [hyx] at hL
    exact ⟨by rw [pow_two]; exact hL, hgt.le⟩

end Nonarchimedean

end TateParameter

end TateCurvesTheta

end
end TateTateCurveSphereBounds

section TateTateCurveSurjectivityAnnulus

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/SurjectivityAnnulus.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Surjectivity of the Tate parametrization on the open unit polydisc

Every affine point `(x, y)` of the Tate curve `E_q` with `‖x‖ < 1` and `‖y‖ < 1` lies in the
range of the Tate point map `u ↦ (X(u), Y(u))`. Together with the large-point surjectivity
`exists_tatePoint_eq_some` (`TateCurve/GroupLaw.lean`), this is the last analytic zone of the
surjectivity of the Tate uniformization `Kˣ/qᶻ → E_q(K)`.

The method is **translation to the large region** — no Newton iteration. Given a small point
`P = (x, y)`, we add an explicit Tate point `P(s)` with `s` in the middle annulus
`‖q‖ < ‖s‖ < 1`, chosen from the coordinates of `P` so that the secant slope `λ` through `P`
and `P(s)` has `‖λ‖ > 1`. The ultrametric dominance `‖λ² + λ - x - X(s)‖ = ‖λ‖² > 1` then
places the sum `P + P(s)` in the solved region `1 < ‖x'‖`, and subtracting `P(s)` via the
group homomorphism (`tatePoint_mul`, `tatePoint_inv`) recovers `P` as a Tate point. The two
zones are:

* **middle zone** `‖q‖ < ‖x‖²`: translate by `s = q/x`. The exact value
  `Xterm s (-1) = x/(1-x)²` makes `s` a near-hit, `‖x - X(s)‖ ≤ max ‖x‖² (‖q‖/‖x‖)`, while
  the curve equation forces `‖2y + x‖ = ‖x‖`; since the two secant slopes of the branches
  `P`, `-P` differ by `(2y + x)/(x - X(s))`, one branch has `‖λ‖ > 1` (**branch pair**).
* **edge zone** `‖x‖² ≤ ‖q‖`: here `‖y‖² = ‖q‖` and `‖x‖ ≤ ‖y‖`
  (`norm_y_sq_eq_of_node`); translate by `s = -y`. The chord–slope identity
  `(y - Y(s))·(y + Y(s) + x) = (x - X(s))·(x² + xX(s) + X(s)² + a₄ - Y(s))`, valid for any
  two curve points, expresses `λ` as a quotient whose numerator has norm exactly
  `‖Y(s)‖ = ‖y‖` and whose denominator is `O(q)` by the key identity
  `y·(x + y + q/y) = x³ + a₄x + (a₆ + q)`; hence `‖λ‖ ≥ ‖y‖⁻¹ > 1` — an automatic
  near-hit with no sub-cases, valid up to and including the `2`-torsion vicinity.

If the chosen translate happens to satisfy `X(s) = x` exactly, the two curve equations factor
as `(y - Y(s))·(y + Y(s) + x) = 0`, so `P = P(s)` or `P = -P(s) = P(s⁻¹)` (**exact-hit
short-circuit**).

## Main results

* `TateCurvesTheta.TateParameter.notMem_qpowers_of_norm_lt`: units of the open middle annulus
  avoid `qᶻ`.
* `TateCurvesTheta.TateParameter.Xterm_neg_one_eq`, `Yterm_neg_one_eq`: closed forms
  `Xterm u (-1) = c/(1-c)²`, `Yterm u (-1) = -c/(1-c)³` for `c = q/u`.
* `TateCurvesTheta.TateParameter.mem_range_tatePoint_of_X_eq`: the exact-hit short-circuit.
* `TateCurvesTheta.TateParameter.mem_range_tatePoint_of_one_lt_slope`: the translation
  engine — a translate with secant slope of norm `> 1` puts the point in the range.
* `TateCurvesTheta.TateParameter.mem_range_tatePoint_of_annulus`: surjectivity onto all
  affine points with `‖x‖ < 1` and `‖y‖ < 1`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, §4.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* P. Roquette, *Analytic theory of elliptic functions over local fields*.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)

/-! ### Norm and value preliminaries -/

omit [CompleteSpace K] in
/-- The ultrametric triangle inequality for differences. -/
private lemma norm_sub_le_max (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (le_of_eq (by rw [norm_neg]))

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- A unit whose norm lies strictly between `‖q‖` and `1` avoids the orbit subgroup `qᶻ`:
the norms `‖q‖ⁿ` are `≥ 1` for `n ≤ 0` and `≤ ‖q‖` for `n ≥ 1`. -/
lemma notMem_qpowers_of_norm_lt {s : Kˣ} (hlo : ‖(t.q : K)‖ < ‖(s : K)‖)
    (hhi : ‖(s : K)‖ < 1) : s ∉ t.qpowers := by
  intro hmem'
  obtain ⟨n, hn⟩ := t.mem_qpowers_iff_val_eq.mp hmem'
  have hnorm : ‖(s : K)‖ = ‖(t.q : K)‖ ^ n := by rw [hn, norm_zpow]
  rcases le_or_gt n 0 with hn0 | hn0
  · have hge : (1 : ℝ) ≤ ‖(t.q : K)‖ ^ n := by
      calc (1 : ℝ) = ‖(t.q : K)‖ ^ (0 : ℤ) := (zpow_zero _).symm
        _ ≤ ‖(t.q : K)‖ ^ n :=
            zpow_le_zpow_right_of_le_one₀ t.norm_q_pos t.norm_lt_one.le hn0
    rw [hnorm] at hhi
    linarith
  · have hle : ‖(t.q : K)‖ ^ n ≤ ‖(t.q : K)‖ := by
      calc ‖(t.q : K)‖ ^ n ≤ ‖(t.q : K)‖ ^ (1 : ℤ) :=
            zpow_le_zpow_right_of_le_one₀ t.norm_q_pos t.norm_lt_one.le (by omega)
        _ = ‖(t.q : K)‖ := zpow_one _
    rw [hnorm] at hlo
    linarith

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **Closed form of the subleading `X`-term.** For a unit `u` and `c` with `u·c = q`
(that is, `c = q/u`), the `n = -1` term of the `X`-series is exactly `c/(1-c)²`. -/
lemma Xterm_neg_one_eq {u : Kˣ} {c : K} (huc : (u : K) * c = (t.q : K)) (hc1 : c ≠ 1) :
    t.Xterm u (-1) = c / (1 - c) ^ 2 := by
  have hu0 : (u : K) ≠ 0 := Units.ne_zero u
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at huc
    exact t.q.ne_zero huc.symm
  have harg : (t.q : K) ^ (-1 : ℤ) * (u : K) = c⁻¹ := by
    rw [zpow_neg_one, ← huc, mul_inv, mul_comm ((u : K)⁻¹) c⁻¹, mul_assoc,
      inv_mul_cancel₀ hu0, mul_one]
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have h1ci : (1 : K) - c⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hc1 (inv_eq_one.mp h.symm)
  rw [Xterm_apply, harg, div_eq_div_iff (pow_ne_zero 2 h1ci) (pow_ne_zero 2 h1c)]
  field_simp
  ring

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **Closed form of the subleading `Y`-term.** For a unit `u` and `c` with `u·c = q`,
the `n = -1` term of the `Y`-series is exactly `-c/(1-c)³` (note the sign: the value of
`w²/(1-w)³` at `w = c⁻¹` is `c/(c-1)³`). -/
lemma Yterm_neg_one_eq {u : Kˣ} {c : K} (huc : (u : K) * c = (t.q : K)) (hc1 : c ≠ 1) :
    t.Yterm u (-1) = -(c / (1 - c) ^ 3) := by
  have hu0 : (u : K) ≠ 0 := Units.ne_zero u
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at huc
    exact t.q.ne_zero huc.symm
  have harg : (t.q : K) ^ (-1 : ℤ) * (u : K) = c⁻¹ := by
    rw [zpow_neg_one, ← huc, mul_inv, mul_comm ((u : K)⁻¹) c⁻¹, mul_assoc,
      inv_mul_cancel₀ hu0, mul_one]
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have h1ci : (1 : K) - c⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hc1 (inv_eq_one.mp h.symm)
  rw [Yterm_apply, harg, ← neg_div, div_eq_div_iff (pow_ne_zero 3 h1ci) (pow_ne_zero 3 h1c)]
  field_simp
  ring

/-! ### The translation engine -/

variable (hmem : ∀ u : Kˣ, (∀ n : ℤ, (t.q : K) ^ n * (u : K) ≠ 1) →
    t.tateCurve.toAffine.Equation (t.X u) (t.Y u)) (h12 : TameResidueChar K)

/-- **Exact-hit short-circuit.** If a translate `s` off the orbit satisfies `X(s) = x`, then
the two curve equations factor as `(y - Y(s))·(y + Y(s) + x) = 0`, so the point `(x, y)` is
`P(s)` or `-P(s) = P(s⁻¹)`; either way it lies in the range of the Tate point map. -/
lemma mem_range_tatePoint_of_X_eq {x y : K}
    (hns : t.tateCurve.toAffine.Nonsingular x y) {s : Kˣ} (hs : s ∉ t.qpowers)
    (hXeq : t.X s = x) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u = .some x y hns := by
  have hxy : y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆ :=
    (t.tateCurve_equation_iff x y).mp hns.1
  have hcs : t.Y s ^ 2 + t.X s * t.Y s = t.X s ^ 3 + t.a₄ * t.X s + t.a₆ :=
    (t.tateCurve_equation_iff _ _).mp (hmem s (t.qzpow_mul_ne_one_of_notMem hs))
  rw [hXeq] at hcs
  have hfac : (y - t.Y s) * (y + t.Y s + x) = 0 := by linear_combination hxy - hcs
  rcases mul_eq_zero.mp hfac with h0 | h0
  · -- `y = Y(s)`: the point is the Tate point of `s`
    refine ⟨s, ?_⟩
    rw [t.tatePoint_of_notMem hmem h12 hs]
    exact point_some_congr hXeq (sub_eq_zero.mp h0).symm
  · -- `y = -Y(s) - x`: the point is the negation, the Tate point of `s⁻¹`
    refine ⟨s⁻¹, ?_⟩
    rw [t.tatePoint_inv hmem h12, t.tatePoint_of_notMem hmem h12 hs,
      WeierstrassCurve.Affine.Point.neg_some]
    refine point_some_congr hXeq ?_
    rw [WeierstrassCurve.Affine.negY, tateCurve_a₁, tateCurve_a₃]
    linear_combination -h0 - hXeq

/-- **The translation engine.** If a translate `s` off the orbit has `X(s) ≠ x`, both
abscissae have norm `< 1`, and the secant slope through `(x, y)` and `(X(s), Y(s))` has norm
`> 1`, then the sum `P + P(s)` lands in the large region `1 < ‖x'‖` — solved by
`exists_tatePoint_eq_some` — and subtracting `P(s)` recovers `P` as a Tate point. -/
lemma mem_range_tatePoint_of_one_lt_slope {x y : K}
    (hns : t.tateCurve.toAffine.Nonsingular x y) {s : Kˣ} (hs : s ∉ t.qpowers)
    (hXne : t.X s ≠ x) (hx1 : ‖x‖ < 1) (hXs1 : ‖t.X s‖ < 1)
    (hlam : 1 < ‖(y - t.Y s) / (x - t.X s)‖) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u = .some x y hns := by
  classical
  haveI := t.tateCurve_isElliptic h12.2
  have hxne : x ≠ t.X s := hXne.symm
  have hns_s : t.tateCurve.toAffine.Nonsingular (t.X s) (t.Y s) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      (hmem s (t.qzpow_mul_ne_one_of_notMem hs))
  -- the secant slope has norm `> 1`
  have hslope : t.tateCurve.toAffine.slope x (t.X s) y (t.Y s)
      = (y - t.Y s) / (x - t.X s) := WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hl1 : 1 < ‖t.tateCurve.toAffine.slope x (t.X s) y (t.Y s)‖ := by
    rw [hslope]; exact hlam
  -- hence the `X`-coordinate of the sum has norm `‖λ‖² > 1`
  have hlarge : 1 <
      ‖t.tateCurve.toAffine.addX x (t.X s) (t.tateCurve.toAffine.slope x (t.X s) y (t.Y s))‖ := by
    set l : K := t.tateCurve.toAffine.slope x (t.X s) y (t.Y s) with hl_def
    have haddX : t.tateCurve.toAffine.addX x (t.X s) l = l ^ 2 + (l - x - t.X s) := by
      rw [WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂]
      ring
    have hrest : ‖l - x - t.X s‖ < ‖l ^ 2‖ := by
      rw [norm_pow]
      have h1 : ‖l - x - t.X s‖ ≤ ‖l‖ :=
        (norm_sub_le_max _ _).trans (max_le ((norm_sub_le_max _ _).trans
          (max_le le_rfl (hx1.le.trans hl1.le))) (hXs1.le.trans hl1.le))
      nlinarith [norm_nonneg l]
    rw [haddX, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne',
      max_eq_left hrest.le, norm_pow]
    nlinarith [norm_nonneg l]
  -- the sum is a Tate point of some unit `v`
  have hQns := WeierstrassCurve.Affine.nonsingular_negAdd hns hns_s fun hxy => hxne hxy.left
  obtain ⟨v, hv⟩ := t.exists_tatePoint_eq_some hmem h12 hQns hlarge
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne' (h₁ := hns) (h₂ := hns_s) hxne
  have hPs : t.tatePoint hmem h12 s = .some (t.X s) (t.Y s) hns_s :=
    t.tatePoint_of_notMem hmem h12 hs
  have hsum : WeierstrassCurve.Affine.Point.some x y hns + t.tatePoint hmem h12 s
      = -t.tatePoint hmem h12 v := by
    rw [hPs, hv]
    exact hadd
  refine ⟨v⁻¹ * s⁻¹, ?_⟩
  rw [t.tatePoint_mul hmem h12, t.tatePoint_inv hmem h12, t.tatePoint_inv hmem h12, ← hsum]
  abel

/-! ### The middle zone `‖q‖ < ‖x‖²`: translate by `q/x`, branch pair -/

/-- **Middle-zone surjectivity.** An affine point with `‖q‖ < ‖x‖²` and `‖x‖ < 1` is a Tate
point. The translate `s = q/x` is a near-hit: by the exact value `Xterm s (-1) = x/(1-x)²`,
`‖x - X(s)‖ ≤ max ‖x‖² (‖q‖/‖x‖) < ‖x‖`, while the curve equation forces `‖2y + x‖ = ‖x‖`.
Since the secant slopes of the two branches `P`, `-P` differ by `(2y + x)/(x - X(s))`, of
norm `> 1`, one branch feeds the translation engine. -/
lemma mem_range_tatePoint_of_middle_zone {x y : K}
    (hns : t.tateCurve.toAffine.Nonsingular x y) (hx1 : ‖x‖ < 1)
    (hq_lt : ‖(t.q : K)‖ < ‖x‖ ^ 2) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u = .some x y hns := by
  classical
  have hxy : y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆ :=
    (t.tateCurve_equation_iff x y).mp hns.1
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := t.norm_q_pos
  have hx0' : (0 : ℝ) < ‖x‖ := by nlinarith [norm_nonneg x]
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx0'
  -- the translate `s = q/x` lies in the open middle annulus
  have ht0 : (t.q : K) / x ≠ 0 := div_ne_zero t.q.ne_zero hx0
  set s : Kˣ := Units.mk0 _ ht0 with hs_def
  have hsval : (s : K) = (t.q : K) / x := rfl
  have hsnorm : ‖(s : K)‖ = ‖(t.q : K)‖ / ‖x‖ := by rw [hsval, norm_div]
  have hlo : ‖(t.q : K)‖ < ‖(s : K)‖ := by
    rw [hsnorm, lt_div_iff₀ hx0']
    nlinarith
  have hhi : ‖(s : K)‖ < 1 := by
    rw [hsnorm, div_lt_one hx0']
    nlinarith
  have hs : s ∉ t.qpowers := t.notMem_qpowers_of_norm_lt hlo hhi
  by_cases hXeq : t.X s = x
  · exact t.mem_range_tatePoint_of_X_eq hmem h12 hns hs hXeq
  -- curve-side norms: `‖y‖ ≤ ‖x‖`, hence `‖2y + x‖ = ‖x‖`
  have hRHS : ‖x ^ 3 + t.a₄ * x + t.a₆‖ < ‖x‖ ^ 2 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · rw [norm_pow]
      nlinarith
    · rw [norm_mul]
      nlinarith [t.norm_a₄_le, norm_nonneg t.a₄, norm_nonneg x]
    · exact (t.norm_a₆_le h12.2).trans_lt hq_lt
  have hprod : ‖y‖ * ‖y + x‖ = ‖x ^ 3 + t.a₄ * x + t.a₆‖ := by
    rw [← norm_mul, show y * (y + x) = y ^ 2 + x * y from by ring, hxy]
  have hyx : ‖y‖ ≤ ‖x‖ := by
    by_contra hcon
    rw [not_le] at hcon
    have hplus : ‖y + x‖ = ‖y‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hcon.ne', max_eq_left hcon.le]
    rw [hplus] at hprod
    nlinarith
  have h2yx : ‖2 * y + x‖ = ‖x‖ := by
    rcases lt_or_eq_of_le hyx with hlt | heq
    · have h2y : ‖2 * y‖ < ‖x‖ := by
        rw [norm_mul]
        calc ‖(2 : K)‖ * ‖y‖ ≤ 1 * ‖y‖ := by
              gcongr
              simpa using IsUltrametricDist.norm_natCast_le_one K 2
          _ = ‖y‖ := one_mul _
          _ < ‖x‖ := hlt
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2y.ne, max_eq_right h2y.le]
    · have hyx_lt : ‖y + x‖ < ‖y‖ := by nlinarith [norm_nonneg (y + x)]
      rw [show 2 * y + x = y + (y + x) from by ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hyx_lt.ne', max_eq_left hyx_lt.le,
        heq]
  -- the near-hit bound `δ = ‖x - X(s)‖ ≤ max ‖x‖² (‖q‖/‖x‖)`
  have hx_ne_one : x ≠ 1 := by
    intro h
    rw [h, norm_one] at hx1
    exact lt_irrefl _ hx1
  have hXm1 : t.Xterm s (-1) = x / (1 - x) ^ 2 :=
    t.Xterm_neg_one_eq (by rw [hsval]; exact div_mul_cancel₀ _ hx0) hx_ne_one
  have hnorm1x : ‖(1 : K) - x‖ = 1 := by
    rw [norm_one_sub_of_norm_ne_one hx1.ne, max_eq_left hx1.le]
  have hlead : ‖x - t.Xterm s (-1)‖ ≤ ‖x‖ ^ 2 := by
    have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_ne_one)
    have hval : x - t.Xterm s (-1) = x ^ 2 * (x - 2) / (1 - x) ^ 2 := by
      rw [hXm1]
      field_simp
      ring
    rw [hval, norm_div, norm_pow, hnorm1x, one_pow, div_one, norm_mul, norm_pow]
    have h2 : ‖x - (2 : K)‖ ≤ 1 := by
      refine (norm_sub_le_max _ _).trans (max_le hx1.le ?_)
      simpa using IsUltrametricDist.norm_natCast_le_one K 2
    exact mul_le_of_le_one_right (by positivity) h2
  have hE : ‖t.X s - t.Xterm s 0 - t.Xterm s (-1)‖ ≤ ‖(t.q : K)‖ :=
    t.norm_X_sub_annulus_le hlo hhi
  have hXt0 : ‖t.Xterm s 0‖ = ‖(t.q : K)‖ / ‖x‖ := by rw [t.norm_Xterm_zero hhi, hsnorm]
  have hdelta : ‖x - t.X s‖ ≤ max (‖x‖ ^ 2) (‖(t.q : K)‖ / ‖x‖) := by
    rw [show x - t.X s = (x - t.Xterm s (-1)) - t.Xterm s 0
        - (t.X s - t.Xterm s 0 - t.Xterm s (-1)) from by ring]
    refine (norm_sub_le_max _ _).trans (max_le ((norm_sub_le_max _ _).trans
      (max_le (le_max_of_le_left hlead) ?_)) ?_)
    · rw [hXt0]
      exact le_max_right _ _
    · refine le_max_of_le_right (hE.trans ?_)
      rw [le_div_iff₀ hx0']
      nlinarith
  have hM : max (‖x‖ ^ 2) (‖(t.q : K)‖ / ‖x‖) < ‖x‖ := by
    refine max_lt (by nlinarith) ?_
    rw [div_lt_iff₀ hx0']
    nlinarith
  -- `‖X(s)‖ < 1`, for the engine
  have hXs1 : ‖t.X s‖ < 1 := by
    rw [show t.X s = t.Xterm s 0 + t.Xterm s (-1)
        + (t.X s - t.Xterm s 0 - t.Xterm s (-1)) from by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · rw [t.norm_Xterm_zero hhi]
      exact hhi
    · rw [hXm1, norm_div, norm_pow, hnorm1x, one_pow, div_one]
      exact hx1
    · exact hE.trans_lt t.norm_lt_one
  -- branch pair: one of the two secant slopes has norm `> 1`
  have hdx : x - t.X s ≠ 0 := sub_ne_zero.mpr fun h => hXeq h.symm
  have hdx' : (0 : ℝ) < ‖x - t.X s‖ := norm_pos_iff.mpr hdx
  have hbig : 1 < ‖(2 * y + x) / (x - t.X s)‖ := by
    rw [norm_div, h2yx, one_lt_div hdx']
    exact lt_of_le_of_lt hdelta hM
  have hone : 1 < ‖(y - t.Y s) / (x - t.X s)‖ ∨
      1 < ‖(-y - x - t.Y s) / (x - t.X s)‖ := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have hdiff : (y - t.Y s) / (x - t.X s) - (-y - x - t.Y s) / (x - t.X s)
        = (2 * y + x) / (x - t.X s) := by
      rw [div_sub_div_same]
      congr 1
      ring
    have hle := (norm_sub_le_max ((y - t.Y s) / (x - t.X s))
      ((-y - x - t.Y s) / (x - t.X s))).trans (max_le hcon.1 hcon.2)
    rw [hdiff] at hle
    exact absurd hbig (not_lt.mpr hle)
  rcases hone with h1 | h2
  · exact t.mem_range_tatePoint_of_one_lt_slope hmem h12 hns hs hXeq hx1 hXs1 h1
  · -- the branch `-P` wins: conclude for `-P`, then negate
    haveI := t.tateCurve_isElliptic h12.2
    have hnegY : t.tateCurve.toAffine.negY x y = -y - x := by
      rw [WeierstrassCurve.Affine.negY, tateCurve_a₁, tateCurve_a₃]
      ring
    have hnsneg : t.tateCurve.toAffine.Nonsingular x (t.tateCurve.toAffine.negY x y) :=
      (t.tateCurve.toAffine.nonsingular_neg x y).mpr hns
    obtain ⟨v, hv⟩ := t.mem_range_tatePoint_of_one_lt_slope hmem h12 hnsneg hs hXeq hx1 hXs1
      (by rw [hnegY]; exact h2)
    refine ⟨v⁻¹, ?_⟩
    rw [t.tatePoint_inv hmem h12, hv, WeierstrassCurve.Affine.Point.neg_some]
    exact point_some_congr rfl (t.tateCurve.toAffine.negY_negY x y)

/-! ### The edge zone `‖x‖² ≤ ‖q‖`: translate by `-y`, automatic near-hit -/

/-- **Edge-zone surjectivity.** An affine point with `‖x‖² ≤ ‖q‖` and `‖x‖ < 1` — so
`‖y‖² = ‖q‖` and `‖x‖ ≤ ‖y‖` by `norm_y_sq_eq_of_node` — is a Tate point. The translate
`s = -y` is an automatic near-hit: by the chord–slope identity the secant slope is
`(x² + xX(s) + X(s)² + a₄ - Y(s)) / (y + Y(s) + x)`, whose numerator has norm exactly
`‖Y(s)‖ = ‖y‖` while the denominator is `≤ ‖q‖` by the key identity
`y·(x + y - q/s) = x³ + a₄x + (a₆ + q)`; hence `‖λ‖ ≥ ‖y‖⁻¹ > 1`, with no sub-cases —
the estimate holds up to and including the `2`-torsion vicinity. -/
lemma mem_range_tatePoint_of_edge_zone {x y : K}
    (hns : t.tateCurve.toAffine.Nonsingular x y) (hx1 : ‖x‖ < 1) (hy1 : ‖y‖ < 1)
    (hq_ge : ‖x‖ ^ 2 ≤ ‖(t.q : K)‖) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u = .some x y hns := by
  classical
  have hxy : y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆ :=
    (t.tateCurve_equation_iff x y).mp hns.1
  obtain ⟨hy2, hxy_le⟩ := t.norm_y_sq_eq_of_node h12 hxy hq_ge hx1
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := t.norm_q_pos
  have hy0' : (0 : ℝ) < ‖y‖ := by nlinarith [norm_nonneg y]
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy0'
  have hq_le_y : ‖(t.q : K)‖ ≤ ‖y‖ := by
    rw [← hy2]
    nlinarith
  -- the translate `s = -y` lies in the open middle annulus
  have hty : -y ≠ 0 := neg_ne_zero.mpr hy0
  set s : Kˣ := Units.mk0 _ hty with hs_def
  have hsval : (s : K) = -y := rfl
  have hsnorm : ‖(s : K)‖ = ‖y‖ := by rw [hsval, norm_neg]
  have hlo : ‖(t.q : K)‖ < ‖(s : K)‖ := by
    rw [hsnorm, ← hy2]
    nlinarith
  have hhi : ‖(s : K)‖ < 1 := by
    rw [hsnorm]
    exact hy1
  have hs : s ∉ t.qpowers := t.notMem_qpowers_of_norm_lt hlo hhi
  by_cases hXeq : t.X s = x
  · exact t.mem_range_tatePoint_of_X_eq hmem h12 hns hs hXeq
  -- the value `c = q/s = -q/y`
  set c : K := -((t.q : K) / y) with hc_def
  have hcnorm : ‖c‖ = ‖y‖ := by
    rw [hc_def, norm_neg, norm_div, ← hy2, pow_two, mul_div_assoc, div_self hy0'.ne',
      mul_one]
  have hc1 : c ≠ 1 := by
    intro h
    rw [h, norm_one] at hcnorm
    exact hy1.ne hcnorm.symm
  have huc : (s : K) * c = (t.q : K) := by
    rw [hsval, hc_def, neg_mul_neg, mul_comm]
    exact div_mul_cancel₀ _ hy0
  have hyc : y * c = -(t.q : K) := by
    rw [hc_def, mul_neg, mul_comm y ((t.q : K) / y), div_mul_cancel₀ _ hy0]
  -- `‖Y(s)‖ = ‖y‖`: the `n = -1` term dominates
  have hEY : ‖t.Y s - t.Yterm s 0 - t.Yterm s (-1)‖ ≤ ‖(t.q : K)‖ :=
    t.norm_Y_sub_annulus_le hlo hhi
  have hYm1_norm : ‖t.Yterm s (-1)‖ = ‖y‖ := by
    rw [t.norm_Yterm_neg_one hlo, hsnorm, ← hy2, pow_two, mul_div_assoc,
      div_self hy0'.ne', mul_one]
  have hYs : ‖t.Y s‖ = ‖y‖ := by
    have hsmall : ‖t.Yterm s 0 + (t.Y s - t.Yterm s 0 - t.Yterm s (-1))‖ < ‖y‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [t.norm_Yterm_zero hhi, hsnorm]
        nlinarith
      · refine hEY.trans_lt ?_
        rw [← hy2]
        nlinarith
    rw [show t.Y s = t.Yterm s (-1) + (t.Yterm s 0
        + (t.Y s - t.Yterm s 0 - t.Yterm s (-1))) from by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [hYm1_norm]; exact hsmall.ne'), hYm1_norm]
    exact max_eq_left hsmall.le
  -- `‖X(s)‖ ≤ ‖y‖`
  have hEX : ‖t.X s - t.Xterm s 0 - t.Xterm s (-1)‖ ≤ ‖(t.q : K)‖ :=
    t.norm_X_sub_annulus_le hlo hhi
  have hXs_le : ‖t.X s‖ ≤ ‖y‖ := by
    rw [show t.X s = t.Xterm s 0 + t.Xterm s (-1)
        + (t.X s - t.Xterm s 0 - t.Xterm s (-1)) from by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) (hEX.trans hq_le_y))
    · exact le_of_eq (by rw [t.norm_Xterm_zero hhi, hsnorm])
    · exact le_of_eq (by rw [t.norm_Xterm_neg_one hlo, hsnorm, ← hy2, pow_two,
        mul_div_assoc, div_self hy0'.ne', mul_one])
  -- the numerator of the slope has norm exactly `‖y‖`
  have hyy : ‖y‖ ^ 2 < ‖y‖ := by nlinarith
  have hN : ‖x ^ 2 + x * t.X s + t.X s ^ 2 + t.a₄ - t.Y s‖ = ‖y‖ := by
    have hquad : ‖x ^ 2 + x * t.X s + t.X s ^ 2 + t.a₄‖ < ‖y‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
          ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)) ?_)) ?_)
      · rw [norm_pow]
        nlinarith [norm_nonneg x]
      · rw [norm_mul]
        nlinarith [norm_nonneg x, norm_nonneg (t.X s)]
      · rw [norm_pow]
        nlinarith [norm_nonneg (t.X s)]
      · calc ‖t.a₄‖ ≤ ‖(t.q : K)‖ := t.norm_a₄_le
          _ = ‖y‖ ^ 2 := hy2.symm
          _ < ‖y‖ := hyy
    rw [show x ^ 2 + x * t.X s + t.X s ^ 2 + t.a₄ - t.Y s
        = (x ^ 2 + x * t.X s + t.X s ^ 2 + t.a₄) + -t.Y s from by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg, hYs]; exact hquad.ne),
      norm_neg, hYs, max_eq_right hquad.le]
  -- the denominator of the slope is `O(q)`, by the key curve identity
  have hkey : y * (x + y - c) = x ^ 3 + t.a₄ * x + (t.a₆ + (t.q : K)) := by
    linear_combination hxy - hyc
  have hkey_norm : ‖x + y - c‖ ≤ ‖(t.q : K)‖ := by
    have hRHS_le : ‖x ^ 3 + t.a₄ * x + (t.a₆ + (t.q : K))‖ ≤ ‖(t.q : K)‖ * ‖y‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
      · rw [norm_pow]
        calc ‖x‖ ^ 3 ≤ ‖y‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg x) hxy_le 3
          _ = ‖(t.q : K)‖ * ‖y‖ := by rw [← hy2]; ring
      · rw [norm_mul]
        exact mul_le_mul t.norm_a₄_le hxy_le (norm_nonneg x) hq0.le
      · refine (t.norm_a₆_add_q_le h12.2).trans ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hq_le_y hq0.le
    have hcancel : ‖y‖ * ‖x + y - c‖ ≤ ‖y‖ * ‖(t.q : K)‖ := by
      rw [← norm_mul, hkey]
      exact hRHS_le.trans (le_of_eq (mul_comm _ _))
    exact le_of_mul_le_mul_left hcancel hy0'
  have hnorm1c : ‖(1 : K) - c‖ = 1 := by
    rw [norm_one_sub_of_norm_ne_one (by rw [hcnorm]; exact hy1.ne),
      max_eq_left (by rw [hcnorm]; exact hy1.le)]
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hcube : ‖c - c / (1 - c) ^ 3‖ ≤ ‖(t.q : K)‖ := by
    have hval : c - c / (1 - c) ^ 3 = -(c ^ 2 * (3 - 3 * c + c ^ 2)) / (1 - c) ^ 3 := by
      field_simp
      ring
    rw [hval, norm_div, norm_neg, norm_mul, norm_pow, norm_pow, hnorm1c, one_pow, div_one]
    have h3le : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
    have h3 : ‖(3 : K) - 3 * c + c ^ 2‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((norm_sub_le_max _ _).trans (max_le h3le ?_)) ?_)
      · rw [norm_mul]
        nlinarith [norm_nonneg c, norm_nonneg (3 : K)]
      · rw [norm_pow]
        nlinarith [norm_nonneg c]
    calc ‖c‖ ^ 2 * ‖(3 : K) - 3 * c + c ^ 2‖ ≤ ‖c‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ‖(t.q : K)‖ := by rw [mul_one, hcnorm, hy2]
  have hD : ‖y + t.Y s + x‖ ≤ ‖(t.q : K)‖ := by
    have hYm1 : t.Yterm s (-1) = -(c / (1 - c) ^ 3) := t.Yterm_neg_one_eq huc hc1
    rw [show y + t.Y s + x = (x + y - c) + ((c - c / (1 - c) ^ 3)
        + (t.Yterm s 0 + (t.Y s - t.Yterm s 0 - t.Yterm s (-1)))) from by rw [hYm1]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hkey_norm
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hcube
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hEY)))))
    exact le_of_eq (by rw [t.norm_Yterm_zero hhi, hsnorm, hy2])
  -- the chord–slope identity forces `‖λ‖ ≥ ‖y‖⁻¹ > 1`
  have hcurve_s : t.Y s ^ 2 + t.X s * t.Y s = t.X s ^ 3 + t.a₄ * t.X s + t.a₆ :=
    (t.tateCurve_equation_iff _ _).mp (hmem s (t.qzpow_mul_ne_one_of_notMem hs))
  have hchord : (y - t.Y s) * (y + t.Y s + x)
      = (x - t.X s) * (x ^ 2 + x * t.X s + t.X s ^ 2 + t.a₄ - t.Y s) := by
    linear_combination hxy - hcurve_s
  have hdx : x - t.X s ≠ 0 := sub_ne_zero.mpr fun h => hXeq h.symm
  have hN0 : x ^ 2 + x * t.X s + t.X s ^ 2 + t.a₄ - t.Y s ≠ 0 := by
    intro h
    rw [h, norm_zero] at hN
    exact hy0'.ne hN
  have hD0 : y + t.Y s + x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hchord
    exact hN0 ((mul_eq_zero.mp hchord.symm).resolve_left hdx)
  have hlam : 1 < ‖(y - t.Y s) / (x - t.X s)‖ := by
    have hlam_eq : (y - t.Y s) / (x - t.X s)
        = (x ^ 2 + x * t.X s + t.X s ^ 2 + t.a₄ - t.Y s) / (y + t.Y s + x) := by
      rw [div_eq_div_iff hdx hD0]
      linear_combination hchord
    rw [hlam_eq, norm_div, hN, one_lt_div (norm_pos_iff.mpr hD0)]
    calc ‖y + t.Y s + x‖ ≤ ‖(t.q : K)‖ := hD
      _ = ‖y‖ ^ 2 := hy2.symm
      _ < ‖y‖ := hyy
  exact t.mem_range_tatePoint_of_one_lt_slope hmem h12 hns hs hXeq hx1
    (hXs_le.trans_lt hy1) hlam

/-! ### Assembly -/

/-- **Surjectivity of the Tate parametrization on the open unit polydisc.** Every affine
point of the Tate curve with `‖x‖ < 1` and `‖y‖ < 1` lies in the range of the Tate point
map `u ↦ (X(u), Y(u))`. Together with `exists_tatePoint_eq_some` this covers all affine
points with `‖x‖ ≠ 1`. -/
theorem mem_range_tatePoint_of_annulus {x y : K}
    (hns : t.tateCurve.toAffine.Nonsingular x y) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u = WeierstrassCurve.Affine.Point.some x y hns := by
  rcases le_or_gt (‖x‖ ^ 2) ‖(t.q : K)‖ with h | h
  · exact t.mem_range_tatePoint_of_edge_zone hmem h12 hns hx hy h
  · exact t.mem_range_tatePoint_of_middle_zone hmem h12 hns hx h

end TateParameter

end TateCurvesTheta

end
end TateTateCurveSurjectivityAnnulus

section TateTateCurveSurjectivitySphere

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/SurjectivitySphere.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Surjectivity of the Tate parametrization: unit-sphere points

Every affine point of the Tate curve with `‖x‖ = 1` (equivalently, reducing to the
*smooth locus* of the nodal special fibre) lies in the range of the Tate point map. The
proof is **Newton-free**: the explicit unit `u₀ := y/(x+y)` satisfies the exact curve
identities

* `p(u₀) - x = (a₄x + a₆)/x²`,  `y_k(u₀) - y = y(a₄x + a₆)/x³`

(`p(v) = v/(1-v)²`, `y_k(v) = v²/(1-v)³` the nodal kernels), so `X(u₀)`, `Y(u₀)` agree
with `x`, `y` to order `‖q‖` — the nodal `Gₘ`-parametrization lifts on the nose. Then
the secant from `(x, y)` to the *inverse* Tate point `P(u₀⁻¹)` (or, at the ramification
locus `2y + x ≡ 0`, to `P(-1)`) has slope of norm `> 1`, so the sum lands in the region
`1 < ‖x'‖` already covered by the large-point parametrization
(`exists_tatePoint_eq_some`); subtracting through the group homomorphism finishes.

## Main results

* `TateCurvesTheta.TateParameter.mem_range_of_X_eq`: the exact-hit branch selector.
* `TateCurvesTheta.TateParameter.mem_range_of_slope_norm_gt`: the translation engine —
  a secant of slope-norm `> 1` to an off-orbit Tate point pushes an affine point into
  the solved large region.
* `TateCurvesTheta.TateParameter.mem_range_tatePoint_of_unit_sphere`: every affine
  point with `‖x‖ = 1`, `‖y‖ ≤ 1` is a Tate point.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, §4.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* P. Roquette, *Analytic theory of elliptic functions over local fields*.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)
variable (hmem : ∀ u : Kˣ, (∀ n : ℤ, (t.q : K) ^ n * (u : K) ≠ 1) →
    t.tateCurve.toAffine.Equation (t.X u) (t.Y u)) (h12 : TameResidueChar K)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The ultrametric domination law: `‖b‖ < ‖a‖` forces `‖a + b‖ = ‖a‖`. -/
lemma norm_add_eq_left_of_norm_lt [IsUltrametricDist K] {a b : K} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans
    (max_le le_rfl h.le)) ?_
  by_contra hcon
  rw [not_le] at hcon
  have hle := IsUltrametricDist.norm_add_le_max (a + b) (-b)
  rw [add_neg_cancel_right, norm_neg] at hle
  exact absurd (hle.trans_lt (max_lt hcon h)) (lt_irrefl _)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- Ultrametric bound for differences: `‖a - b‖ ≤ max ‖a‖ ‖b‖`. -/
lemma norm_sub_le_max' [IsUltrametricDist K] (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (by rw [norm_neg])

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- A unit of norm one other than `1` is off the orbit subgroup `qᶻ`. -/
lemma notMem_qpowers_of_norm_one {s : Kˣ} (hs : ‖(s : K)‖ = 1) (hs1 : s ≠ 1) :
    s ∉ t.qpowers := by
  intro h
  obtain ⟨n, hn⟩ := t.mem_qpowers_iff_val_eq.mp h
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := t.norm_q_pos
  have hq1 : ‖(t.q : K)‖ < 1 := t.norm_lt_one
  have hnorm : ‖(t.q : K)‖ ^ n = 1 := by
    rw [← norm_zpow, ← hn, hs]
  have hn0 : n = 0 := by
    by_contra hn0
    have hlt : ∀ m : ℤ, 0 < m → ‖(t.q : K)‖ ^ m < 1 := by
      intro m hm
      calc ‖(t.q : K)‖ ^ m = ‖(t.q : K)‖ ^ m.toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hm.le]
        _ ≤ ‖(t.q : K)‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        _ < 1 := by rwa [pow_one]
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have h1 := hlt (-n) (by omega)
      have h2 : (1 : ℝ) < ‖(t.q : K)‖ ^ n := by
        rw [← neg_neg n, zpow_neg]
        exact (one_lt_inv₀ (zpow_pos hq0 _)).mpr h1
      linarith [hnorm ▸ h2]
    · linarith [hnorm ▸ hlt n hpos]
  rw [hn0, zpow_zero] at hn
  exact hs1 (Units.ext (by simpa using hn))

/-- **Exact-hit branch selector**: if `X(s) = x` for an off-orbit unit `s`, then the
affine point `(x, y)` is `tatePoint s` or `tatePoint s⁻¹`. -/
lemma mem_range_of_X_eq {s : Kˣ} (hs : s ∉ t.qpowers) {x y : K}
    (hns : t.tateCurve.toAffine.Nonsingular x y) (hXeq : t.X s = x) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u =
      WeierstrassCurve.Affine.Point.some x y hns := by
  classical
  subst hXeq
  have hoff := t.qzpow_mul_ne_one_of_notMem hs
  have hxy : y ^ 2 + t.X s * y = t.X s ^ 3 + t.a₄ * t.X s + t.a₆ :=
    (t.tateCurve_equation_iff _ y).mp hns.1
  have hsxy : t.Y s ^ 2 + t.X s * t.Y s = t.X s ^ 3 + t.a₄ * t.X s + t.a₆ :=
    (t.tateCurve_equation_iff _ _).mp (hmem s hoff)
  have hfac : (y - t.Y s) * (y + t.Y s + t.X s) = 0 := by
    linear_combination hxy - hsxy
  rcases mul_eq_zero.mp hfac with h0 | h0
  · refine ⟨s, ?_⟩
    rw [t.tatePoint_of_notMem hmem h12 hs]
    exact point_some_congr rfl (sub_eq_zero.mp h0).symm
  · have hs' : s⁻¹ ∉ t.qpowers := fun h => hs ((t.inv_mem_qpowers_iff s).mp h)
    refine ⟨s⁻¹, ?_⟩
    rw [t.tatePoint_of_notMem hmem h12 hs']
    refine point_some_congr (t.X_inv hoff) ?_
    rw [t.Y_inv hoff]
    linear_combination -h0

/-- **The translation engine**: a secant of slope-norm `> 1` from an affine point to an
off-orbit Tate point of integral abscissa pushes the sum into the solved large-point
region `1 < ‖x'‖`; subtracting the Tate point exhibits the original point in the range
of the parametrization. -/
lemma mem_range_of_slope_norm_gt {s : Kˣ} (hs : s ∉ t.qpowers)
    {x y : K} (hns : t.tateCurve.toAffine.Nonsingular x y) (hne : x ≠ t.X s)
    (hx1 : ‖x‖ ≤ 1) (hXs1 : ‖t.X s‖ ≤ 1)
    (hlam : 1 < ‖(y - t.Y s) / (x - t.X s)‖) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u =
      WeierstrassCurve.Affine.Point.some x y hns := by
  classical
  set W := t.tateCurve.toAffine with hW
  haveI : W.IsElliptic := t.tateCurve_isElliptic h12.2
  have hoff := t.qzpow_mul_ne_one_of_notMem hs
  have hnss : W.Nonsingular (t.X s) (t.Y s) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (hmem s hoff)
  set lam : K := (y - t.Y s) / (x - t.X s) with hlamdef
  have hslope : W.slope x (t.X s) y (t.Y s) = lam :=
    WeierstrassCurve.Affine.slope_of_X_ne hne
  -- the abscissa of the sum is `lam² + lam - x - X s`, of norm `‖lam‖² > 1`
  have haddX : W.addX x (t.X s) (W.slope x (t.X s) y (t.Y s))
      = lam ^ 2 + lam - x - t.X s := by
    rw [hslope, WeierstrassCurve.Affine.addX, t.tateCurve_a₁, t.tateCurve_a₂]
    ring
  have hxbig : 1 < ‖W.addX x (t.X s) (W.slope x (t.X s) y (t.Y s))‖ := by
    rw [haddX]
    have h1 : ‖lam - x - t.X s‖ ≤ ‖lam‖ := by
      have e1 : lam - x - t.X s = lam + (-x + -t.X s) := by ring
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg]; exact hx1.trans hlam.le
      · rw [norm_neg]; exact hXs1.trans hlam.le
    have h2 : ‖lam - x - t.X s‖ < ‖lam ^ 2‖ := by
      rw [norm_pow]
      refine lt_of_le_of_lt h1 ?_
      nlinarith [hlam]
    have e2 : lam ^ 2 + lam - x - t.X s = lam ^ 2 + (lam - x - t.X s) := by ring
    rw [e2, norm_add_eq_left_of_norm_lt h2, norm_pow]
    nlinarith [hlam, norm_nonneg lam]
  -- solve the sum in the large region and subtract
  have hcond : ¬(x = t.X s ∧ y = W.negY (t.X s) (t.Y s)) := fun h => hne h.1
  obtain ⟨v, hv⟩ := t.exists_tatePoint_eq_some hmem h12
    (WeierstrassCurve.Affine.nonsingular_add hns hnss hcond) hxbig
  refine ⟨v * s⁻¹, ?_⟩
  have hsum : WeierstrassCurve.Affine.Point.some x y hns + t.tatePoint hmem h12 s
      = t.tatePoint hmem h12 v := by
    rw [t.tatePoint_of_notMem hmem h12 hs, hv]
    exact WeierstrassCurve.Affine.Point.add_of_X_ne hne
  rw [t.tatePoint_mul hmem h12 v s⁻¹, t.tatePoint_inv hmem h12 s, ← hsum]
  abel

/-- **Unit-sphere surjectivity**: every affine point of the Tate curve with `‖x‖ = 1`
and `‖y‖ ≤ 1` — i.e. reducing to the smooth locus of the nodal special fibre — lies in
the range of the Tate point map. -/
theorem mem_range_tatePoint_of_unit_sphere {x y : K}
    (hns : t.tateCurve.toAffine.Nonsingular x y) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    ∃ u : Kˣ, t.tatePoint hmem h12 u =
      WeierstrassCurve.Affine.Point.some x y hns := by
  classical
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := t.norm_q_pos
  have hq1 : ‖(t.q : K)‖ < 1 := t.norm_lt_one
  have h2 : ‖(2 : K)‖ = 1 := norm_two_eq_one_of_norm_twelve h12
  have hxy : y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆ :=
    (t.tateCurve_equation_iff x y).mp hns.1
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have ha₄x : ‖t.a₄ * x + t.a₆‖ ≤ ‖(t.q : K)‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (t.norm_a₆_le h12.2))
    rw [norm_mul, hx, mul_one]
    exact t.norm_a₄_le
  have hrhs : ‖x ^ 3 + t.a₄ * x + t.a₆‖ = 1 := by
    have e : x ^ 3 + t.a₄ * x + t.a₆ = x ^ 3 + (t.a₄ * x + t.a₆) := by ring
    rw [e, norm_add_eq_left_of_norm_lt (by
      rw [norm_pow, hx, one_pow]; exact ha₄x.trans_lt hq1), norm_pow, hx, one_pow]
  have hy1 : ‖y‖ = 1 := by
    by_contra h
    have hylt : ‖y‖ < 1 := lt_of_le_of_ne hy h
    have hsmall : ‖y ^ 2 + x * y‖ < 1 := by
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_pow]; nlinarith [norm_nonneg y]
      · rw [norm_mul, hx, one_mul]; exact hylt
    rw [hxy, hrhs] at hsmall
    linarith
  have hxy1 : ‖x + y‖ = 1 := by
    have hfac : y * (y + x) = x ^ 3 + t.a₄ * x + t.a₆ := by linear_combination hxy
    have hnorm := congrArg norm hfac
    rw [norm_mul, hy1, one_mul, hrhs] at hnorm
    rwa [add_comm]
  have hxy0 : x + y ≠ 0 := by intro h; rw [h, norm_zero] at hxy1; linarith
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy1; linarith
  -- the explicit nodal-parametrization unit `u₀ = y/(x+y)`
  set v : K := y / (x + y) with hvdef
  have hv0 : v ≠ 0 := div_ne_zero hy0 hxy0
  set u₀ : Kˣ := Units.mk0 v hv0 with hu₀def
  have hu₀val : ((u₀ : Kˣ) : K) = v := rfl
  have hvnorm : ‖v‖ = 1 := by rw [hvdef, norm_div, hy1, hxy1, div_one]
  have hone_sub : 1 - v = x / (x + y) := by
    rw [hvdef]
    field_simp
    ring
  have h1v0 : 1 - v ≠ 0 := by
    rw [hone_sub]
    exact div_ne_zero hx0 hxy0
  have hu₀ne1 : u₀ ≠ 1 := by
    intro h
    have hv1 : v = 1 := by rw [← hu₀val, h, Units.val_one]
    exact h1v0 (by rw [hv1, sub_self])
  have hu₀mem : u₀ ∉ t.qpowers :=
    t.notMem_qpowers_of_norm_one (by rw [hu₀val]; exact hvnorm) hu₀ne1
  have hoff := t.qzpow_mul_ne_one_of_notMem hu₀mem
  -- exact nodal identities: the parametrization hits `(x, y)` to order `‖q‖`
  have hpc : y * (x + y) - x ^ 3 = t.a₄ * x + t.a₆ := by linear_combination hxy
  have hfrac : v / (1 - v) ^ 2 = y * (x + y) / x ^ 2 := by
    rw [hone_sub, hvdef, div_pow, div_div_div_comm,
      show ((x + y) : K) / (x + y) ^ 2 = 1 / (x + y) from by
        rw [pow_two, div_mul_eq_div_div, div_self hxy0],
      div_div_eq_mul_div, div_one, div_mul_eq_mul_div]
  have hfrac2 : v ^ 2 / (1 - v) ^ 3 = y ^ 2 * (x + y) / x ^ 3 := by
    rw [hone_sub, hvdef, div_pow, div_pow, div_div_div_comm,
      show ((x + y) : K) ^ 2 / (x + y) ^ 3 = 1 / (x + y) from by
        rw [show ((x + y) : K) ^ 3 = (x + y) ^ 2 * (x + y) from by ring,
          div_mul_eq_div_div, div_self (pow_ne_zero 2 hxy0)],
      div_div_eq_mul_div, div_one, div_mul_eq_mul_div]
  have hx2 : (x : K) ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hx3 : (x : K) ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hp : v / (1 - v) ^ 2 - x = (t.a₄ * x + t.a₆) / x ^ 2 := by
    rw [hfrac, eq_div_iff hx2, sub_mul, div_mul_cancel₀ _ hx2]
    linear_combination hpc
  have hyk : v ^ 2 / (1 - v) ^ 3 - y = y * (t.a₄ * x + t.a₆) / x ^ 3 := by
    rw [hfrac2, eq_div_iff hx3, sub_mul, div_mul_cancel₀ _ hx3]
    linear_combination y * hpc
  have hXu₀ : ‖t.X u₀ - x‖ ≤ ‖(t.q : K)‖ := by
    have hb := t.norm_X_sub_node_le (u := u₀) (by rw [hu₀val]; exact hvnorm)
    have hsplit : t.X u₀ - x
        = (t.X u₀ - (u₀ : K) / (1 - (u₀ : K)) ^ 2) + (v / (1 - v) ^ 2 - x) := by
      rw [hu₀val]; ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb ?_)
    rw [hp, norm_div, norm_pow, hx, one_pow, div_one]
    exact ha₄x
  have hYu₀ : ‖t.Y u₀ - y‖ ≤ ‖(t.q : K)‖ := by
    have hb := t.norm_Y_sub_node_le (u := u₀) (by rw [hu₀val]; exact hvnorm)
    have hsplit : t.Y u₀ - y
        = (t.Y u₀ - (u₀ : K) ^ 2 / (1 - (u₀ : K)) ^ 3) + (v ^ 2 / (1 - v) ^ 3 - y) := by
      rw [hu₀val]; ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb ?_)
    rw [hyk, norm_div, norm_mul, norm_pow, hx, one_pow, div_one, hy1, one_mul]
    exact ha₄x
  have hXu₀1 : ‖t.X u₀‖ ≤ 1 := by
    have e : t.X u₀ = x + (t.X u₀ - x) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.le ?_)
    exact hXu₀.trans hq1.le
  -- the inverse point `s = u₀⁻¹`
  set s : Kˣ := u₀⁻¹ with hsdef
  have hsmem : s ∉ t.qpowers := fun h => hu₀mem ((t.inv_mem_qpowers_iff u₀).mp h)
  have hXs : t.X s = t.X u₀ := t.X_inv hoff
  have hYs : t.Y s = -t.Y u₀ - t.X u₀ := t.Y_inv hoff
  have hXs1 : ‖t.X s‖ ≤ 1 := by rw [hXs]; exact hXu₀1
  by_cases hhit : t.X s = x
  · exact t.mem_range_of_X_eq hmem h12 hsmem hns hhit
  have hδ : ‖x - t.X s‖ ≤ ‖(t.q : K)‖ := by
    rw [hXs, show x - t.X u₀ = -(t.X u₀ - x) by ring, norm_neg]
    exact hXu₀
  have hδ0 : x - t.X s ≠ 0 := sub_ne_zero.mpr (Ne.symm hhit)
  by_cases hgen : ‖2 * y + x‖ = 1
  · -- generic position: the secant to `P(u₀⁻¹)` has huge slope
    have hN : ‖y - t.Y s‖ = 1 := by
      have hNval : y - t.Y s = (2 * y + x) + ((t.Y u₀ - y) + (t.X u₀ - x)) := by
        rw [hYs]; ring
      rw [hNval, norm_add_eq_left_of_norm_lt (by
        rw [hgen]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
          (max_lt (hYu₀.trans_lt hq1) (hXu₀.trans_lt hq1)))]
      exact hgen
    have hlam : 1 < ‖(y - t.Y s) / (x - t.X s)‖ := by
      rw [norm_div, hN, one_div]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hδ0)).mpr (hδ.trans_lt hq1)
    exact t.mem_range_of_slope_norm_gt hmem h12 hsmem hns (Ne.symm hhit) hx.le hXs1 hlam
  · -- ramification position `2y + x ≡ 0`: translate by the literal unit `-1`
    have h4 : ‖(4 : K)‖ = 1 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this, norm_mul, h2, one_mul]
    have h40 : (4 : K) ≠ 0 := by intro h; rw [h, norm_zero] at h4; linarith
    have h20 : (2 : K) ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith
    have h2yx : ‖2 * y + x‖ < 1 := by
      refine lt_of_le_of_ne ?_ hgen
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx.le)
      rw [norm_mul, h2, one_mul]
      exact hy
    have hneg1ne : (-1 : Kˣ) ≠ 1 := by
      intro h
      have : ((-1 : Kˣ) : K) = 1 := by rw [h, Units.val_one]
      rw [Units.val_neg, Units.val_one] at this
      exact h20 (by linear_combination -this)
    have hneg1mem : (-1 : Kˣ) ∉ t.qpowers :=
      t.notMem_qpowers_of_norm_one (by rw [Units.val_neg, Units.val_one, norm_neg, norm_one])
        hneg1ne
    have hoff1 := t.qzpow_mul_ne_one_of_notMem hneg1mem
    have hval : ((-1 : Kˣ) : K) = -1 := by rw [Units.val_neg, Units.val_one]
    -- x is near the branch point `-1/4`
    have hx4 : ‖x + 4⁻¹‖ < 1 := by
      have h4inv : (4 : K) * 4⁻¹ = 1 := mul_inv_cancel₀ h40
      have hkey : x ^ 2 * (x + 4⁻¹) * 4
          = (2 * y + x) ^ 2 - 4 * (t.a₄ * x) - 4 * t.a₆ := by
        linear_combination (-4 : K) * hxy + x ^ 2 * h4inv
      have hnorm := congrArg norm hkey
      simp only [norm_mul, norm_pow, hx, one_pow, h4, one_mul, mul_one] at hnorm
      rw [hnorm]
      refine lt_of_le_of_lt (norm_sub_le_max' _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (norm_sub_le_max' _ _) (max_lt ?_ ?_)
        · rw [norm_pow]
          nlinarith [norm_nonneg (2 * y + x)]
        · rw [show ((4 : K)) * (t.a₄ * x) = 4 * t.a₄ * x from by ring, norm_mul,
            norm_mul, h4, one_mul, hx, mul_one]
          exact t.norm_a₄_le.trans_lt hq1
      · rw [norm_mul, h4, one_mul]
        exact (t.norm_a₆_le h12.2).trans_lt hq1
    -- `X(-1) ≡ -1/4` and `Y(-1) ≡ 1/8`
    have hp1 : ((-1 : Kˣ) : K) / (1 - ((-1 : Kˣ) : K)) ^ 2 = -4⁻¹ := by
      rw [hval, show (1 : K) - -1 = 2 by ring, show ((2 : K)) ^ 2 = 4 by norm_num,
        neg_div, one_div]
    have hyk1 : ((-1 : Kˣ) : K) ^ 2 / (1 - ((-1 : Kˣ) : K)) ^ 3 = 8⁻¹ := by
      rw [hval, show ((-1 : K)) ^ 2 = 1 by ring, show (1 : K) - -1 = 2 by ring,
        show ((2 : K)) ^ 3 = 8 by norm_num, one_div]
    have hXneg : ‖t.X (-1) + 4⁻¹‖ ≤ ‖(t.q : K)‖ := by
      have hb := t.norm_X_sub_node_le (u := (-1 : Kˣ)) (by rw [hval]; simp)
      rwa [hp1, sub_neg_eq_add] at hb
    have hYneg : ‖t.Y (-1) - 8⁻¹‖ ≤ ‖(t.q : K)‖ := by
      have hb := t.norm_Y_sub_node_le (u := (-1 : Kˣ)) (by rw [hval]; simp)
      rwa [hyk1] at hb
    have hXneg1 : ‖t.X (-1)‖ ≤ 1 := by
      have e : t.X (-1) = -(4 : K)⁻¹ + (t.X (-1) + 4⁻¹) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hXneg.trans hq1.le))
      rw [norm_neg, norm_inv, h4, inv_one]
    by_cases hhit' : t.X (-1) = x
    · exact t.mem_range_of_X_eq hmem h12 hneg1mem hns hhit'
    -- `y ≡ 1/8`
    have hy8 : ‖y - 8⁻¹‖ < 1 := by
      have h8 : ‖(8 : K)‖ = 1 := by
        have : (8 : K) = 2 * 4 := by norm_num
        rw [this, norm_mul, h2, h4, one_mul]
      have h8inv : (8 : K)⁻¹ * 2 = 4⁻¹ := by
        rw [show (8 : K) = 4 * 2 by norm_num, mul_inv]
        have h20' : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h20
        rw [mul_assoc, h20', mul_one]
      have hkey : (y - 8⁻¹) * 2 = (2 * y + x) - (x + 4⁻¹) := by
        linear_combination -h8inv
      have hnorm := congrArg norm hkey
      rw [norm_mul, h2, mul_one] at hnorm
      rw [hnorm]
      exact lt_of_le_of_lt (norm_sub_le_max' _ _) (max_lt h2yx hx4)
    -- the curve equation at `-1` and the divided-difference identity
    have hc2 : t.Y (-1) ^ 2 + t.X (-1) * t.Y (-1)
        = t.X (-1) ^ 3 + t.a₄ * t.X (-1) + t.a₆ :=
      (t.tateCurve_equation_iff _ _).mp (hmem _ hoff1)
    have hident : (y - t.Y (-1)) * (y + t.Y (-1) + x)
        = (x - t.X (-1)) * (x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1)) := by
      linear_combination hxy - hc2
    -- `‖M‖ = 1` where `M ≡ 3/16 - 1/8 = 1/16`
    have h16 : ‖(16 : K)⁻¹‖ = 1 := by
      have : (16 : K) = 4 * 4 := by norm_num
      rw [norm_inv, this, norm_mul, h4, one_mul, inv_one]
    have hM : ‖x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1)‖ = 1 := by
      have h1616 : (4 : K)⁻¹ * 4⁻¹ = 16⁻¹ := by
        rw [← mul_inv]
        norm_num
      have hsq : ∀ a b : K, ‖a + 4⁻¹‖ < 1 → ‖b + 4⁻¹‖ < 1 → ‖a * b - 16⁻¹‖ < 1 := by
        intro a b ha hb
        have e : a * b - 16⁻¹
            = (a + 4⁻¹) * (b + 4⁻¹) + (-4⁻¹) * ((a + 4⁻¹) + (b + 4⁻¹)) := by
          linear_combination h1616
        rw [e]
        have h4i : ‖(-4⁻¹ : K)‖ = 1 := by rw [norm_neg, norm_inv, h4, inv_one]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_mul]; nlinarith [norm_nonneg (a + 4⁻¹), norm_nonneg (b + 4⁻¹)]
        · rw [norm_mul, h4i, one_mul]
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      have hXneg' : ‖t.X (-1) + 4⁻¹‖ < 1 := hXneg.trans_lt hq1
      have h1 := hsq x x hx4 hx4
      have h2' := hsq x (t.X (-1)) hx4 hXneg'
      have h3 := hsq (t.X (-1)) (t.X (-1)) hXneg' hXneg'
      have h160 : (16 : K) ≠ 0 := by
        intro h
        have h16n : ‖(16 : K)‖ = 1 := by
          rw [show (16 : K) = 4 * 4 by norm_num, norm_mul, h4, one_mul]
        rw [h, norm_zero] at h16n
        linarith
      have h80 : (8 : K) ≠ 0 := by
        intro h
        have h8n : ‖(8 : K)‖ = 1 := by
          rw [show (8 : K) = 2 * 4 by norm_num, norm_mul, h2, h4, one_mul]
        rw [h, norm_zero] at h8n
        linarith
      have h816' : (8 : K)⁻¹ = 2 * 16⁻¹ := by
        field_simp
        norm_num
      have hMsub : ‖(x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1)) - 16⁻¹‖
          < 1 := by
        have e : (x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1)) - 16⁻¹
            = (x * x - 16⁻¹) + ((x * t.X (-1) - 16⁻¹) + ((t.X (-1) * t.X (-1) - 16⁻¹)
              + (t.a₄ + (-(t.Y (-1) - 8⁻¹) + (-16⁻¹ + 8⁻¹ - 16⁻¹))))) := by
          linear_combination (-2 : K) * h816'
        rw [e]
        have h816 : (-16⁻¹ + 8⁻¹ - 16⁻¹ : K) = 0 := by
          linear_combination h816'
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2' ?_)
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 ?_)
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
          (max_lt (t.norm_a₄_le.trans_lt hq1) ?_)
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_neg]; exact hYneg.trans_lt hq1
        · rw [h816, norm_zero]; linarith
      have e : x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1)
          = (16⁻¹ : K) + ((x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1))
            - 16⁻¹) := by ring
      rw [e, norm_add_eq_left_of_norm_lt (by rw [h16]; exact hMsub), h16]
    -- the denominator `D = y + Y(-1) + x` is small and nonzero
    have hM0 : x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hM
      linarith
    have hD : ‖y + t.Y (-1) + x‖ < 1 := by
      have e : y + t.Y (-1) + x = (2 * y + x) + ((t.Y (-1) - 8⁻¹) - (y - 8⁻¹)) := by
        ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2yx ?_)
      exact lt_of_le_of_lt (norm_sub_le_max' _ _) (max_lt (hYneg.trans_lt hq1) hy8)
    have hD0 : y + t.Y (-1) + x ≠ 0 := by
      intro h
      rw [h, mul_zero] at hident
      exact absurd hident.symm
        (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hhit')) hM0)
    have hlam : 1 < ‖(y - t.Y (-1)) / (x - t.X (-1))‖ := by
      have heq : (y - t.Y (-1)) / (x - t.X (-1))
          = (x ^ 2 + x * t.X (-1) + t.X (-1) ^ 2 + t.a₄ - t.Y (-1))
            / (y + t.Y (-1) + x) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr (Ne.symm hhit')) hD0]
        linear_combination hident
      rw [heq, norm_div, hM, one_div]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hD0)).mpr hD
    exact t.mem_range_of_slope_norm_gt hmem h12 hneg1mem hns (Ne.symm hhit') hx.le
      hXneg1 hlam

end TateParameter

end TateCurvesTheta

end
end TateTateCurveSurjectivitySphere

section TateTateCurveTateUniformization

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/TateUniformization.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Tate uniformization isomorphism `Kˣ/qᶻ ≃* E_q(K)`

The capstone of the `q`-uniformization (issue #36): over a complete nonarchimedean field
with `TameResidueChar K` (`‖2‖ = 1 ∧ 12 ≠ 0`, i.e. residue characteristic `≠ 2` and
`12 ≠ 0`; residue characteristic `3` is allowed), the Tate point map is **surjective** — every
point of the Mordell–Weil group `E_q(K)` is `tatePoint u` for some unit `u` — and therefore the
injective homomorphism `Kˣ/qᶻ →* E_q(K)` of `GroupLaw.lean` is an **isomorphism**
(`tateUniformization`), completing the exact sequence

  `1 → qᶻ → Kˣ → E_q(K) → 0`.

Surjectivity is assembled from the three regions established in
`LargePointParametrization.lean` (`1 < ‖x‖`, fixed-point iteration),
`SurjectivitySphere.lean` (`‖x‖ = 1`, exact nodal lift and translation) and
`SurjectivityAnnulus.lean` (`‖x‖ < 1`, translation by explicit annulus points); the
degenerate configuration `‖x‖ < 1 = ‖y‖` is impossible on the curve.

## Main results

* `TateCurvesTheta.TateParameter.tatePoint_surjective`: the point map is surjective.
* `TateCurvesTheta.TateParameter.mapTatePointHom_bijective`.
* `TateCurvesTheta.TateParameter.tateUniformization`: the Tate uniformization
  isomorphism `Kˣ/qᶻ ≃* E_q(K)` (multiplicativized Mordell–Weil group).

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V,
  Theorem 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* P. Roquette, *Analytic theory of elliptic functions over local fields*.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)
variable (hmem : ∀ u : Kˣ, (∀ n : ℤ, (t.q : K) ^ n * (u : K) ≠ 1) →
    t.tateCurve.toAffine.Equation (t.X u) (t.Y u)) (h12 : TameResidueChar K)

/-- **Surjectivity of the Tate point map**: every point of the Mordell–Weil group of the
Tate curve is `tatePoint u` for some unit `u`. -/
theorem tatePoint_surjective : Function.Surjective (t.tatePoint hmem h12) := by
  classical
  intro P
  cases P with
  | zero => exact ⟨1, t.tatePoint_one hmem h12⟩
  | some x y hns =>
    have hxy : y ^ 2 + x * y = x ^ 3 + t.a₄ * x + t.a₆ :=
      (t.tateCurve_equation_iff x y).mp hns.1
    rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
    · have hy1 : ‖y‖ ≤ 1 := t.norm_y_le_one_of_norm_x_le_one h12 hxy hlt.le
      rcases lt_or_eq_of_le hy1 with hylt | hyeq
      · exact t.mem_range_tatePoint_of_annulus hmem h12 hns hlt hylt
      · -- `‖x‖ < 1 = ‖y‖` is impossible on the curve
        exfalso
        have hq1 : ‖(t.q : K)‖ < 1 := t.norm_lt_one
        have hL : ‖y ^ 2 + x * y‖ = 1 := by
          have h1 : ‖x * y‖ < ‖y ^ 2‖ := by
            rw [norm_mul, norm_pow, hyeq, mul_one, one_pow]
            exact hlt
          rw [norm_add_eq_left_of_norm_lt h1, norm_pow, hyeq, one_pow]
        have hR : ‖x ^ 3 + t.a₄ * x + t.a₆‖ < 1 := by
          refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
            · rw [norm_pow]
              exact pow_lt_one₀ (norm_nonneg x) hlt (by omega)
            · rw [norm_mul]
              calc ‖t.a₄‖ * ‖x‖ ≤ ‖(t.q : K)‖ * 1 :=
                    mul_le_mul t.norm_a₄_le hlt.le (norm_nonneg x) (norm_nonneg _)
                _ < 1 := by rwa [mul_one]
          · exact (t.norm_a₆_le h12.2).trans_lt hq1
        rw [hxy] at hL
        linarith
    · exact t.mem_range_tatePoint_of_unit_sphere hmem h12 hns heq
        (t.norm_y_le_one_of_norm_x_le_one h12 hxy heq.le)
    · exact t.exists_tatePoint_eq_some hmem h12 hns hgt

/-- The descended homomorphism `Kˣ/qᶻ →* E_q(K)` is bijective. -/
theorem mapTatePointHom_bijective [DecidableEq K] :
    Function.Bijective (t.mapTatePointHom hmem h12) := by
  refine ⟨t.mapTatePointHom_injective hmem h12, ?_⟩
  intro P
  obtain ⟨u, hu⟩ := t.tatePoint_surjective hmem h12 (Multiplicative.toAdd P)
  refine ⟨t.toAnalyticQuotient u, ?_⟩
  rw [t.mapTatePointHom_mk hmem h12 u, hu]
  rfl

/-- **The Tate uniformization isomorphism** `Kˣ/qᶻ ≃* E_q(K)`: the analytic quotient is
isomorphic, as a group, to the Mordell–Weil group of the Tate curve (written
multiplicatively). This completes the exact sequence `1 → qᶻ → Kˣ → E_q(K) → 0` of the
`q`-uniformization. -/
noncomputable def tateUniformization [DecidableEq K] :
    t.AnalyticQuotient ≃* Multiplicative t.tateCurve.toAffine.Point :=
  MulEquiv.ofBijective (t.mapTatePointHom hmem h12)
    (t.mapTatePointHom_bijective hmem h12)

@[simp] lemma tateUniformization_apply_mk [DecidableEq K] (u : Kˣ) :
    t.tateUniformization hmem h12 (t.toAnalyticQuotient u)
      = Multiplicative.ofAdd (t.tatePoint hmem h12 u) :=
  t.mapTatePointHom_mk hmem h12 u

end TateParameter

end TateCurvesTheta

end
end TateTateCurveTateUniformization
