import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.Filter.AtTopBot.Ring
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateParameter
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ThetaProducts in the Goldbach archive (Apache-2.0).

section TateThetaBasic

-- Adapted from LANA-Project/tate-curves-theta, Theta/Basic.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The naive `q`-theta series of the Tate curve and its convergence

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the *naive
`q`-theta series* is the two-sided Laurent series in a unit `u : Kˣ`
```
θ q u = ∑' n : ℤ, q ^ (e n) * u ^ n,   e n = n * (n + 1) / 2,
```
where `e n` is the `n`-th triangular number. The key features of `e` are that it is a
*nonnegative* integer for every `n : ℤ` (`thetaExp_nonneg`, so `q ^ (e n)` is an honest
nonnegative power of the small element `q`) and that it grows *quadratically*
(`2 * e n = n * (n + 1)`, `thetaExp_cast`).

This file fixes the normalization — the **unsigned** series above, the cleanest convergence
target — and proves that the family `n ↦ q ^ (e n) * u ^ n` is unconditionally `Summable`.
The functional equations of `θ` (`q`-periodicity, inversion) and its divisor build on the
normalization chosen here and are developed in sibling files.

## Convergence

Convergence needs two hypotheses beyond the metric datum of a `TateParameter`: completeness
(`[CompleteSpace K]`) and the nonarchimedean/ultrametric triangle inequality
(`[IsUltrametricDist K]`). These specialize the general `TateParameter` base field and are
added locally, matching the seam-style of `QParameter/BaseChange.lean`. In a complete
nonarchimedean additive group a family is summable as soon as its terms tend to zero along
the cofinite filter (`NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero`), and the
term norm here is
```
‖q ^ (e n) * u ^ n‖ = ‖q‖ ^ (e n) * ‖u‖ ^ n = exp (log‖q‖ · e n + log‖u‖ · n),
```
whose exponent is a downward quadratic in `n` (leading coefficient `log‖q‖ / 2 < 0`), hence
tends to `-∞` on both `atBot` and `atTop`, i.e. on all of `cofinite = atBot ⊔ atTop`. This
two-sided decay of the term norm is the analytic core.

## Main definitions

* `TateCurvesTheta.thetaExp` : the triangular exponent `e n = n * (n + 1) / 2`.
* `TateCurvesTheta.TateParameter.thetaTerm` : the general term `q ^ (e n) * u ^ n`.
* `TateCurvesTheta.TateParameter.theta` : the naive `q`-theta function `∑' n, thetaTerm n`.

## Main results

* `thetaExp_nonneg`, `two_mul_thetaExp`, `thetaExp_cast` : basic facts about the triangular
  exponent, reused by the functional-equation files.
* `TateParameter.thetaTerm_summable` : the theta family is `Summable` over a complete
  nonarchimedean field.
* `TateParameter.theta_apply` : the defining `tsum` unfolding of `theta`.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Chapter V.
* S. Mochizuki, *The Étale Theta Function*, §1, Proposition 1.4.
-/

open Filter Topology

namespace TateCurvesTheta

/-- The **triangular exponent** `e n = n * (n + 1) / 2` appearing in the `q`-theta series.
The integer division is exact because `n * (n + 1)` is even (`two_mul_thetaExp`). -/
def thetaExp (n : ℤ) : ℤ := n * (n + 1) / 2

/-- The triangular exponent doubles to the product of consecutive integers: `2 * e n = n*(n+1)`.
The division in `thetaExp` is therefore exact. -/
lemma two_mul_thetaExp (n : ℤ) : 2 * thetaExp n = n * (n + 1) := by
  have h : (2 : ℤ) ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
  rw [thetaExp, Int.mul_ediv_cancel' h]

/-- The triangular exponent is nonnegative for every integer `n`, so `q ^ (e n)` is a genuine
nonnegative power of `q`. -/
lemma thetaExp_nonneg (n : ℤ) : 0 ≤ thetaExp n := by
  have h2 : 2 * thetaExp n = n * (n + 1) := two_mul_thetaExp n
  have hnn : 0 ≤ n * (n + 1) := by
    by_cases h : 0 ≤ n
    · exact mul_nonneg h (by omega)
    · have key : (0 : ℤ) ≤ (-n) * (-(n + 1)) := mul_nonneg (by omega) (by omega)
      nlinarith [key]
  omega

/-- The real cast of the triangular exponent as a quadratic: `(e n : ℝ) = n * (n + 1) / 2`. -/
lemma thetaExp_cast (n : ℤ) : (thetaExp n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * (thetaExp n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_thetaExp n
  linarith

namespace TateParameter

variable {K : Type*} [NormedField K]

/-- The general term `q ^ (e n) * u ^ n` of the naive `q`-theta series, indexed by `n : ℤ`. -/
noncomputable def thetaTerm (T : TateParameter K) (u : Kˣ) (n : ℤ) : K :=
  (T.q : K) ^ (thetaExp n) * (u : K) ^ n

/-- The **naive `q`-theta function** `θ q u = ∑' n : ℤ, q ^ (e n) * u ^ n` (unsigned
normalization). Over a complete nonarchimedean field the series converges
(`thetaTerm_summable`). -/
noncomputable def theta (T : TateParameter K) (u : Kˣ) : K :=
  ∑' n : ℤ, T.thetaTerm u n

/-- The defining unfolding of the `q`-theta function as a `tsum`. -/
lemma theta_apply (T : TateParameter K) (u : Kˣ) :
    T.theta u = ∑' n : ℤ, (T.q : K) ^ (thetaExp n) * (u : K) ^ n :=
  rfl

/-- **Convergence of the naive `q`-theta series.** Over a complete nonarchimedean field, the
family `n ↦ q ^ (e n) * u ^ n` is unconditionally summable: the term norm
`‖q‖ ^ (e n) * ‖u‖ ^ n` decays to zero as `|n| → ∞` because the triangular exponent `e n`
grows quadratically while `0 < ‖q‖ < 1`. -/
theorem thetaTerm_summable [CompleteSpace K] [IsUltrametricDist K]
    (T : TateParameter K) (u : Kˣ) : Summable (T.thetaTerm u) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ha : 0 < ‖(T.q : K)‖ := T.norm_q_pos
  have hb : 0 < ‖(u : K)‖ := norm_pos_iff.mpr u.ne_zero
  -- The term norm is `exp` of a downward quadratic in `n`.
  have hnorm : (fun n : ℤ => ‖T.thetaTerm u n‖)
      = fun n : ℤ =>
        Real.exp (Real.log ‖(T.q : K)‖ * (thetaExp n : ℝ) + Real.log ‖(u : K)‖ * (n : ℝ)) := by
    funext n
    rw [thetaTerm, norm_mul, norm_zpow, norm_zpow,
      ← Real.rpow_intCast ‖(T.q : K)‖ (thetaExp n), ← Real.rpow_intCast ‖(u : K)‖ n,
      Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
  -- The exponent tends to `-∞` along the cofinite filter, so `exp` of it tends to `0`.
  have hg : Tendsto
      (fun n : ℤ => Real.log ‖(T.q : K)‖ * (thetaExp n : ℝ) + Real.log ‖(u : K)‖ * (n : ℝ))
      cofinite atBot := by
    have hLa2 : Real.log ‖(T.q : K)‖ / 2 < 0 := by
      have := Real.log_neg ha T.norm_lt_one
      linarith
    have hfac :
        (fun n : ℤ =>
            Real.log ‖(T.q : K)‖ * (thetaExp n : ℝ) + Real.log ‖(u : K)‖ * (n : ℝ))
          = fun n : ℤ =>
            (n : ℝ) * ((Real.log ‖(T.q : K)‖ / 2 + Real.log ‖(u : K)‖)
              + Real.log ‖(T.q : K)‖ / 2 * (n : ℝ)) := by
      funext n
      rw [thetaExp_cast]
      ring
    rw [hfac, Int.cofinite_eq, tendsto_sup]
    refine ⟨?_, ?_⟩
    · exact Tendsto.atBot_mul_atTop₀ (tendsto_intCast_atBot_iff.2 tendsto_id)
        (Tendsto.add_atTop tendsto_const_nhds
          (Tendsto.const_mul_atBot_of_neg hLa2 (tendsto_intCast_atBot_iff.2 tendsto_id)))
    · exact Tendsto.atTop_mul_atBot₀ tendsto_intCast_atTop_atTop
        (Tendsto.add_atBot tendsto_const_nhds
          (Tendsto.const_mul_atTop_of_neg hLa2 tendsto_intCast_atTop_atTop))
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp hg

end TateParameter

end TateCurvesTheta

end TateThetaBasic

section TateThetaPeriodicity

-- Adapted from LANA-Project/tate-curves-theta, Theta/Periodicity.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The `q`-periodicity (quasi-periodicity) functional equation of the `q`-theta function

For a Tate parameter `q` over a nonarchimedean field `K`, the naive `q`-theta series
`θ q u = ∑' n : ℤ, q ^ (e n) * u ^ n` (with `e n = n * (n + 1) / 2` the triangular exponent,
fixed in `TateCurvesTheta.Theta.Basic`) is *not* invariant under the `qᶻ`-action `u ↦ q · u`;
instead it transforms by an explicit monomial automorphy factor. This quasi-periodicity is
exactly what makes `θ` a section of a line bundle on `E_q = Kˣ/qᶻ` rather than a genuine
function on the quotient.

## Main results

* `TateCurvesTheta.thetaExp_add` : `e (m + n) = e m + e n + m * n`, the quadratic identity
  driving the index shift.
* `TateCurvesTheta.TateParameter.theta_zpow_smul_eq` : the reindexing identity
  `θ q u = q ^ (e m) * u ^ m * θ q (qᵐ · u)`.
* `TateCurvesTheta.TateParameter.theta_zpow_q_smul` : the full `qᶻ`-automorphy
  `θ q (qᵐ · u) = (q ^ (e m) * u ^ m)⁻¹ * θ q u` for every `m : ℤ`.
* `TateCurvesTheta.TateParameter.theta_q_smul` : the single-shift functional equation
  `θ q (q · u) = (q · u)⁻¹ * θ q u`.

The identities hold over any `NormedField` (they are purely formal reindexings of the
defining `tsum`, valid via the division-ring `tsum_mul_left` even when the series fails to
converge, in which case both sides vanish); convergence of `θ` itself is the content of
`Theta.Basic`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Chapter V.
* S. Mochizuki, *The Étale Theta Function*, §1, Proposition 1.4.
-/

namespace TateCurvesTheta

/-- The triangular exponent is quasi-additive: `e (m + n) = e m + e n + m * n`. This is the
combinatorial identity behind the `q`-periodicity of the theta series. -/
lemma thetaExp_add (m n : ℤ) : thetaExp (m + n) = thetaExp m + thetaExp n + m * n := by
  have h2 : (2 : ℤ) * thetaExp (m + n) = 2 * (thetaExp m + thetaExp n + m * n) := by
    have h := two_mul_thetaExp (m + n)
    have hm := two_mul_thetaExp m
    have hn := two_mul_thetaExp n
    linear_combination h - hm - hn
  linarith

/-- The triangular exponent at `1` is `1`. -/
lemma thetaExp_one : thetaExp 1 = 1 := by decide

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (T : TateParameter K)

/-- **Reindexing identity for the `q`-theta series.** Shifting the summation index by `m`
peels off the monomial `q ^ (e m) * u ^ m`:
`θ q u = q ^ (e m) * u ^ m * θ q (qᵐ · u)`.

This is the source of the quasi-periodicity; it is a formal reindexing of the defining
`tsum` (via `Equiv.addRight` and the quadratic identity `thetaExp_add`) and needs no
convergence hypotheses. -/
theorem theta_zpow_smul_eq (u : Kˣ) (m : ℤ) :
    T.theta u = (T.q : K) ^ thetaExp m * (u : K) ^ m * T.theta (T.q ^ m * u) := by
  have hq : (T.q : K) ≠ 0 := T.q.ne_zero
  have hu : (u : K) ≠ 0 := u.ne_zero
  simp only [theta]
  rw [← Equiv.tsum_eq (Equiv.addRight m) (T.thetaTerm u)]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [thetaTerm, Equiv.coe_addRight, Units.val_mul, Units.val_zpow_eq_zpow_val]
  rw [thetaExp_add n m, mul_zpow, ← zpow_mul, zpow_add₀ hq, zpow_add₀ hq, zpow_add₀ hu,
    mul_comm n m]
  ring

/-- **The full `qᶻ`-automorphy of the `q`-theta function.** For every `m : ℤ`,
`θ q (qᵐ · u) = (q ^ (e m) * u ^ m)⁻¹ * θ q u`, with the automorphy factor the reciprocal of
the theta monomial `q ^ (e m) * u ^ m`. -/
theorem theta_zpow_q_smul (u : Kˣ) (m : ℤ) :
    T.theta (T.q ^ m * u) = ((T.q : K) ^ thetaExp m * (u : K) ^ m)⁻¹ * T.theta u := by
  have hq : (T.q : K) ≠ 0 := T.q.ne_zero
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hC : (T.q : K) ^ thetaExp m * (u : K) ^ m ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq) (zpow_ne_zero _ hu)
  rw [T.theta_zpow_smul_eq u m, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

/-- **The `q`-periodicity functional equation.** Under the generating translation `u ↦ q · u`
the `q`-theta function transforms by the automorphy factor `(q · u)⁻¹`:
`θ q (q · u) = (q · u)⁻¹ * θ q u`. -/
theorem theta_q_smul (u : Kˣ) :
    T.theta (T.q * u) = ((T.q : K) * (u : K))⁻¹ * T.theta u := by
  have h := T.theta_zpow_q_smul u 1
  simpa only [zpow_one, thetaExp_one] using h

end TateParameter

end TateCurvesTheta

end TateThetaPeriodicity

section TateThetaProduct

-- Adapted from LANA-Project/tate-curves-theta, Theta/Product.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The product form of the `q`-theta function (Jacobi triple product)

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the naive
`q`-theta series `θ q u = ∑' n : ℤ, q ^ (e n) * u ^ n` (with `e n = n * (n + 1) / 2` the
triangular exponent, fixed in `TateCurvesTheta.Theta.Basic`) admits a *product form*. This is
the nonarchimedean **Jacobi triple product** identity; unlike the series, the product exhibits
each zero of `θ` as the vanishing of an explicit linear factor `1 + qⁿ · u`, which is the
handle needed to locate the divisor of `θ` (issue #88).

## The normalization

With the *unsigned* exponent `e n = n * (n + 1) / 2` fixed in `Theta/Basic.lean`, the classical
Jacobi triple product reads
```
∑' n : ℤ, q ^ (e n) * uⁿ  =  ∏' m ≥ 1, (1 - q ^ m) · (1 + q ^ m · u) · (1 + q ^ (m-1) · u⁻¹).
```
(One derives this from the symmetric form `∑ x ^ (n²) y ^ (2n) = ∏ (1-x^{2m})(1+x^{2m-1}y²)
(1+x^{2m-1}y^{-2})` by the substitution `x = q^{1/2}`, `y² = q^{1/2}·u`; all fractional powers
cancel, giving the integer-exponent product above.) Re-indexing all three products by `n : ℕ`
(`m = n + 1`) and factoring out the leading `qⁿ`, every factor has the uniform shape
`1 + qⁿ · c` for a constant `c`:

* `1 - q ^ (n+1)  = 1 + qⁿ · (-q)`;
* `1 + q ^ (n+1) · u = 1 + qⁿ · (q·u)`;
* `1 + q ^ n · u⁻¹`.

This motivates the single building block `thetaProdFactor c := ∏' n, (1 + qⁿ · c)` and the
definition
```
thetaProd q u = thetaProdFactor (-q) · thetaProdFactor (q · u) · thetaProdFactor u⁻¹.
```
This file **fixes this normalization** as the definitive product form for downstream work.

## Main definitions

* `TateCurvesTheta.TateParameter.thetaProdFactor` : the building block `∏' n : ℕ, (1 + qⁿ · c)`.
* `TateCurvesTheta.TateParameter.thetaProd` : the product form of the `q`-theta function.

## Main results

* `TateParameter.multipliable_thetaProdFactor` : each factor family `n ↦ 1 + qⁿ · c` is
  `Multipliable` over a complete field, because `‖qⁿ · c‖ = ‖q‖ⁿ · ‖c‖` is geometric hence
  summable. Packaged for the three factors of `thetaProd` as `multipliable_thetaProd_*`.
* `TateParameter.thetaProdFactor_eq` : the index-shift relation
  `thetaProdFactor c = (1 + c) · thetaProdFactor (q · c)`, the engine of quasi-periodicity.
* `TateParameter.thetaProd_q_smul` : the product form satisfies the **same** `q`-periodicity
  functional equation as the series, `thetaProd q (q · u) = (q · u)⁻¹ · thetaProd q u`
  (compare `theta_q_smul`).

## The identity `θ = thetaProd` (documented seam)

The full Jacobi triple product identity `theta q u = thetaProd q u` is **not** proved here.
Its standard proof observes that both sides satisfy the same `q`-difference equation
`f (q·u) = (q·u)⁻¹ · f u` (established here for `thetaProd` as `thetaProd_q_smul`, and for the
series as `theta_q_smul`), so their ratio is `qᶻ`-invariant, i.e. descends to a nowhere-zero
“holomorphic” function on the compact quotient `Kˣ/qᶻ` and is therefore constant; matching the
constant term closes the identity. The closing uniqueness step requires a nonarchimedean
Liouville/properness input for `Kˣ/qᶻ` that is not yet in this tree, so it is left as a
documented seam. Everything *claimed proved* below is proved without placeholders; the two sides are shown to
obey the identical functional equation, which is the substantive analytic agreement.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.4 (Jacobi triple product).
* S. Mochizuki, *The Étale Theta Function*, §1, Proposition 1.4.
-/

open Filter Topology

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K)

/-- The **elementary factor family** of the `q`-theta product form: `n ↦ 1 + qⁿ · c`. Every
factor of `thetaProd` is `thetaProdFactor` at a suitable constant `c`. -/
noncomputable def thetaProdFactor (c : K) : K := ∏' n : ℕ, (1 + (t.q : K) ^ n * c)

/-- The defining unfolding of `thetaProdFactor`. -/
lemma thetaProdFactor_apply (c : K) :
    t.thetaProdFactor c = ∏' n : ℕ, (1 + (t.q : K) ^ n * c) := rfl

/-- The **product form** of the `q`-theta function,
`thetaProd q u = ∏' n, (1 - q ^ (n+1)) · ∏' n, (1 + q ^ (n+1) · u) · ∏' n, (1 + q ^ n · u⁻¹)`,
written through the uniform building block `thetaProdFactor`. See the module docstring for the
normalization pinning it to the unsigned series `theta`. -/
noncomputable def thetaProd (u : Kˣ) : K :=
  t.thetaProdFactor (-(t.q : K)) * t.thetaProdFactor ((t.q : K) * (u : K)) *
    t.thetaProdFactor ((u : K)⁻¹)

/-- The defining unfolding of `thetaProd`. -/
lemma thetaProd_apply (u : Kˣ) :
    t.thetaProd u = t.thetaProdFactor (-(t.q : K)) * t.thetaProdFactor ((t.q : K) * (u : K)) *
      t.thetaProdFactor ((u : K)⁻¹) := rfl

/-- **Multipliability of the elementary factor family.** Over a complete field the family
`n ↦ 1 + qⁿ · c` is `Multipliable`: its factors are `1 + (small)` with
`‖qⁿ · c‖ = ‖q‖ⁿ · ‖c‖` a geometric (hence summable) sequence, so the Banach-ring criterion
`multipliable_one_add_of_summable` applies. No ultrametric hypothesis is needed. -/
lemma multipliable_thetaProdFactor [CompleteSpace K] (c : K) :
    Multipliable (fun n : ℕ => 1 + (t.q : K) ^ n * c) := by
  apply multipliable_one_add_of_summable
  have hnorm : (fun n : ℕ => ‖(t.q : K) ^ n * c‖) = fun n : ℕ => ‖(t.q : K)‖ ^ n * ‖c‖ := by
    funext n; rw [norm_mul, norm_pow]
  rw [hnorm]
  exact (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one).mul_right ‖c‖

/-- The three factor families of `thetaProd` are each `Multipliable`. -/
lemma multipliable_thetaProd_qpow [CompleteSpace K] :
    Multipliable (fun n : ℕ => 1 + (t.q : K) ^ n * (-(t.q : K))) :=
  t.multipliable_thetaProdFactor _

lemma multipliable_thetaProd_u [CompleteSpace K] (u : Kˣ) :
    Multipliable (fun n : ℕ => 1 + (t.q : K) ^ n * ((t.q : K) * (u : K))) :=
  t.multipliable_thetaProdFactor _

lemma multipliable_thetaProd_uinv [CompleteSpace K] (u : Kˣ) :
    Multipliable (fun n : ℕ => 1 + (t.q : K) ^ n * (u : K)⁻¹) :=
  t.multipliable_thetaProdFactor _

/-- **The index-shift (quasi-periodicity) relation for the elementary factor.** Peeling off the
`n = 0` factor and re-absorbing the shift `q ^ (n+1) = qⁿ · q` gives
`thetaProdFactor c = (1 + c) · thetaProdFactor (q · c)`. This is the multiplicative engine
behind the `q`-periodicity of the product form. -/
lemma thetaProdFactor_eq [CompleteSpace K] (c : K) :
    t.thetaProdFactor c = (1 + c) * t.thetaProdFactor ((t.q : K) * c) := by
  -- Peel the `n = 0` factor.  `Multipliable.tprod_eq_zero_mul` lives in the topological-*group*
  -- section, which does not apply to the multiplicative monoid of the field `K`; the monoid-level
  -- `tprod_eq_zero_mul'` does, once we pin `f` explicitly to sidestep higher-order unification.
  have hshift : Multipliable (fun n : ℕ => 1 + (t.q : K) ^ (n + 1) * c) := by
    have h := t.multipliable_thetaProdFactor ((t.q : K) * c)
    have hfun : (fun n : ℕ => 1 + (t.q : K) ^ (n + 1) * c)
        = fun n : ℕ => 1 + (t.q : K) ^ n * ((t.q : K) * c) := by
      funext n; rw [pow_succ]; ring
    rw [hfun]; exact h
  have key : (∏' n : ℕ, (1 + (t.q : K) ^ n * c))
      = (1 + (t.q : K) ^ 0 * c) * ∏' n : ℕ, (1 + (t.q : K) ^ (n + 1) * c) :=
    tprod_eq_zero_mul' (f := fun n : ℕ => 1 + (t.q : K) ^ n * c) hshift
  rw [thetaProdFactor, key, pow_zero, one_mul]
  congr 1
  rw [thetaProdFactor]
  refine tprod_congr fun n => ?_
  rw [pow_succ]; ring

/-- **The `q`-periodicity functional equation of the product form.** Under the generating
translation `u ↦ q · u` the product form `thetaProd` transforms by exactly the automorphy factor
`(q · u)⁻¹` of the series (`theta_q_smul`):
`thetaProd q (q · u) = (q · u)⁻¹ · thetaProd q u`.

The proof applies the shift relation `thetaProdFactor_eq` to the two `u`-dependent factors,
`thetaProdFactor (q·u)` and `thetaProdFactor (q·u)⁻¹`, and collapses the resulting scalars using
`(1 + w⁻¹) = w⁻¹ · (1 + w)` for `w = q·u ≠ 0`. It holds unconditionally on `u : Kˣ` (no
avoidance of the divisor is needed). -/
theorem thetaProd_q_smul [CompleteSpace K] (u : Kˣ) :
    t.thetaProd (t.q * u) = ((t.q : K) * (u : K))⁻¹ * t.thetaProd u := by
  set w : K := (t.q : K) * (u : K) with hw
  have hwne : w ≠ 0 := mul_ne_zero t.q.ne_zero u.ne_zero
  -- Shift relation on the middle factor: `thetaProdFactor (q·u) = (1 + w) · thetaProdFactor (q·w)`.
  have hA : t.thetaProdFactor w = (1 + w) * t.thetaProdFactor ((t.q : K) * w) :=
    t.thetaProdFactor_eq w
  -- Shift relation on the inverse factor: `thetaProdFactor w⁻¹ = (1 + w⁻¹) · thetaProdFactor u⁻¹`,
  -- because `q · w⁻¹ = q · (q·u)⁻¹ = u⁻¹`.
  have hqw : (t.q : K) * w⁻¹ = (u : K)⁻¹ := by
    rw [hw, mul_inv_rev, ← mul_assoc, mul_comm (t.q : K), mul_assoc, mul_inv_cancel₀ t.q.ne_zero,
      mul_one]
  have hB : t.thetaProdFactor w⁻¹ = (1 + w⁻¹) * t.thetaProdFactor ((u : K)⁻¹) := by
    rw [t.thetaProdFactor_eq w⁻¹, hqw]
  -- Scalar collapse.
  have hscal : (1 + w⁻¹) = w⁻¹ * (1 + w) := by
    rw [mul_add, mul_one, inv_mul_cancel₀ hwne, add_comm]
  -- Assemble.  Note `↑(t.q * u) = w` and `(↑(t.q * u))⁻¹ = w⁻¹`.
  rw [thetaProd_apply, thetaProd_apply]
  simp only [Units.val_mul, ← hw]
  rw [hB, hA, hscal]
  ring

/-- Every factor of the constant term `thetaProdFactor (-q) = ∏' n, (1 - q ^ (n+1))` is nonzero:
`1 - q ^ (n+1) ≠ 0` because `q ^ (n+1) ≠ 1` (`q` is not a root of unity), rewritten in the
`thetaProdFactor` normalization `1 + qⁿ · (-q)`. -/
lemma thetaProdFactor_neg_q_factor_ne_zero (n : ℕ) :
    (1 : K) + (t.q : K) ^ n * (-(t.q : K)) ≠ 0 := by
  have h : (1 : K) + (t.q : K) ^ n * (-(t.q : K)) = 1 - (t.q : K) ^ (n + 1) := by
    rw [pow_succ]; ring
  rw [h, sub_ne_zero]
  exact (t.pow_ne_one n.succ_pos).symm

end TateParameter

end TateCurvesTheta

end TateThetaProduct

section TateThetaFactorSeries

-- Adapted from LANA-Project/tate-curves-theta, Theta/FactorSeries.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Euler `q`-binomial power series expansion of the elementary theta factor

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the elementary
theta factor `thetaProdFactor c = ∏' n : ℕ, (1 + qⁿ · c)` (see `Theta/Product.lean`) admits a
convergent power series expansion in `c`,
```
∏' n, (1 + qⁿ · c) = ∑' k, E k · cᵏ,
```
where the coefficients `E k` are the **Euler `q`-binomial coefficients**, determined by the
recursion `E 0 = 1`, `(1 - q^(k+1)) · E (k+1) = qᵏ · E k`. This is the nonarchimedean analogue of
Euler's classical identity `∏ (1 + qⁿ x) = ∑ q^{k(k-1)/2} / ((1-q)⋯(1-qᵏ)) · xᵏ`.

## Strategy

The proof is by the functional-equation/uniqueness method, avoiding any Cauchy product. Writing
`S c = ∑' k, E k · cᵏ`:

* the coefficient recursion is engineered so that `S` satisfies the *same* functional equation
  `S c = (1 + c) · S (q · c)` as `thetaProdFactor` (`tsum_factorCoeff_eq`);
* iterating peels off the finite product, `S c = (∏ n < N, (1 + qⁿ c)) · S (q^N c)`
  (`tsum_factorCoeff_eq_prod_mul`);
* letting `N → ∞`, the truncated products converge to `thetaProdFactor c` and `S (q^N c) → S 0 = 1`
  because `q^N c → 0` and `‖S x - 1‖ ≤ ‖x‖` on the unit ball (`norm_tsum_sub_one_le`).

Uniqueness of limits closes the identity (`thetaProdFactor_eq_tsum`).

## Main definitions

* `TateCurvesTheta.TateParameter.factorCoeff` : the Euler `q`-binomial coefficients `E k`.

## Main results

* `TateParameter.norm_factorCoeff` : `‖E k‖ = ‖q‖ ^ (k * (k - 1) / 2)`.
* `TateParameter.factorCoeff_summable` : the power series `∑ E k cᵏ` converges for every `c`.
* `TateParameter.tsum_factorCoeff_eq` : the series functional equation
  `∑ E k cᵏ = (1 + c) · ∑ E k (q c)ᵏ`.
* `TateParameter.thetaProdFactor_eq_tsum` : the expansion `thetaProdFactor c = ∑' k, E k cᵏ`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.2 (Euler's `q`-binomial theorem).
* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Chapter V.
-/

open Filter Topology Finset

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K)

/-- The **Euler `q`-binomial coefficients** of the elementary theta factor, defined by the
recursion `E 0 = 1` and `E (k+1) = qᵏ · (1 - q^(k+1))⁻¹ · E k`. Equivalently
`(1 - q^(k+1)) · E (k+1) = qᵏ · E k`; this is exactly the coefficient recursion forced by the
functional equation `S c = (1 + c) · S (q c)` of the power series `S c = ∑' k, E k cᵏ`. -/
noncomputable def factorCoeff (t : TateParameter K) : ℕ → K
  | 0 => 1
  | (k + 1) => (t.q : K) ^ k * (1 - (t.q : K) ^ (k + 1))⁻¹ * factorCoeff t k

@[simp] lemma factorCoeff_zero : factorCoeff t 0 = 1 := rfl

lemma factorCoeff_succ (k : ℕ) :
    factorCoeff t (k + 1) = (t.q : K) ^ k * (1 - (t.q : K) ^ (k + 1))⁻¹ * factorCoeff t k := rfl

-- Reuse the q-power estimates from TateParameter.

/-- **The multiplicative form of the coefficient recursion.** Clearing the inverse in the
definition gives `(1 - q^(k+1)) · E (k+1) = qᵏ · E k`, the shape used to match coefficients in
the series functional equation. -/
lemma factorCoeff_rec [IsUltrametricDist K] (k : ℕ) :
    (1 - (t.q : K) ^ (k + 1)) * factorCoeff t (k + 1) = (t.q : K) ^ k * factorCoeff t k := by
  have hne := t.one_sub_qpow_ne_zero k
  have key : factorCoeff t (k + 1)
      = (t.q : K) ^ k * factorCoeff t k * (1 - (t.q : K) ^ (k + 1))⁻¹ := by
    rw [factorCoeff_succ]; ring
  rw [key, ← mul_assoc, mul_comm (1 - (t.q : K) ^ (k + 1)) ((t.q : K) ^ k * factorCoeff t k),
    mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- **The norm of the successive coefficient.** Since `‖1 - q^(k+1)‖ = 1`, the recursion gives
`‖E (k+1)‖ = ‖q‖ᵏ · ‖E k‖`. -/
lemma norm_factorCoeff_succ [IsUltrametricDist K] (k : ℕ) :
    ‖factorCoeff t (k + 1)‖ = ‖(t.q : K)‖ ^ k * ‖factorCoeff t k‖ := by
  rw [factorCoeff_succ, norm_mul, norm_mul, norm_pow, norm_inv, t.norm_one_sub_qpow k, inv_one]
  ring

/-- **Lemma A: the norm of the Euler `q`-binomial coefficients.** By induction on the recursion,
`‖E k‖ = ‖q‖ ^ (k * (k - 1) / 2)`, the triangular-number exponent. -/
lemma norm_factorCoeff [IsUltrametricDist K] (k : ℕ) :
    ‖factorCoeff t k‖ = ‖(t.q : K)‖ ^ (k * (k - 1) / 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hexp : n + n * (n - 1) / 2 = (n + 1) * ((n + 1) - 1) / 2 := by
      rw [← Finset.sum_range_id n, ← Finset.sum_range_id (n + 1), Finset.sum_range_succ]
      exact Nat.add_comm _ _
    rw [t.norm_factorCoeff_succ, ih, ← pow_add, hexp]

/-- Every Euler `q`-binomial coefficient has norm at most one. -/
lemma norm_factorCoeff_le_one [IsUltrametricDist K] (k : ℕ) : ‖factorCoeff t k‖ ≤ 1 := by
  rw [t.norm_factorCoeff k]
  exact pow_le_one₀ (norm_nonneg _) (le_of_lt t.norm_lt_one)

/-- **Lemma B: summability of the power series.** For every `c`, the family `k ↦ E k · cᵏ` is
summable: consecutive term norms satisfy `‖E (k+1) c^(k+1)‖ = (‖q‖ᵏ ‖c‖) · ‖E k cᵏ‖` and the
ratio `‖q‖ᵏ ‖c‖ → 0`, so the ratio test applies. -/
lemma factorCoeff_summable [CompleteSpace K] [IsUltrametricDist K] (c : K) :
    Summable (fun k : ℕ => factorCoeff t k * c ^ k) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have htend : Tendsto (fun k : ℕ => ‖(t.q : K)‖ ^ k * ‖c‖) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (t.q : K)) t.norm_lt_one).mul_const ‖c‖
  filter_upwards [htend.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk
  have key : ‖factorCoeff t (k + 1) * c ^ (k + 1)‖
      = ‖(t.q : K)‖ ^ k * ‖c‖ * ‖factorCoeff t k * c ^ k‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, t.norm_factorCoeff_succ k]
    ring
  rw [key]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- **Lemma C: the functional equation at the series level.** The power series
`S c = ∑' k, E k cᵏ` satisfies `S c = (1 + c) · S (q c)`, the same functional equation as
`thetaProdFactor` (`thetaProdFactor_eq`). This is pure `tsum` algebra: expanding the right-hand
side and subtracting the diagonal part `∑ E k qᵏ cᵏ`, the recursion
`(1 - q^(k+1)) E (k+1) = qᵏ E k` matches the two remaining series coefficient by coefficient. -/
lemma tsum_factorCoeff_eq [CompleteSpace K] [IsUltrametricDist K] (c : K) :
    (∑' k : ℕ, factorCoeff t k * c ^ k)
      = (1 + c) * ∑' k : ℕ, factorCoeff t k * ((t.q : K) * c) ^ k := by
  have hf := t.factorCoeff_summable c
  have hg := t.factorCoeff_summable ((t.q : K) * c)
  have hd : Summable
      (fun k : ℕ => factorCoeff t k * c ^ k - factorCoeff t k * ((t.q : K) * c) ^ k) := hf.sub hg
  -- Split `f = g + d` with `d k = f k - g k`, then evaluate `∑ d = c · ∑ g`.
  have hsplit : ∀ k : ℕ, factorCoeff t k * c ^ k
      = factorCoeff t k * ((t.q : K) * c) ^ k
        + (factorCoeff t k * c ^ k - factorCoeff t k * ((t.q : K) * c) ^ k) := by
    intro k; ring
  rw [tsum_congr hsplit, Summable.tsum_add hg hd, add_mul, one_mul]
  congr 1
  -- `∑ d = c · ∑ g`, using `d 0 = 0` and the recursion on the tail.
  rw [hd.tsum_eq_zero_add]
  simp only [factorCoeff_zero, pow_zero, mul_one, sub_self, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  -- `d (k+1) = c · g k`.
  have hrec := t.factorCoeff_rec k
  rw [mul_pow, mul_pow, pow_succ ((t.q : K)) k, pow_succ c k]
  linear_combination (c ^ k * c) * hrec

/-- **Iterated functional equation.** Peeling the functional equation `N` times exhibits the
finite product: `S c = (∏ n < N, (1 + qⁿ c)) · S (q^N c)`. -/
lemma tsum_factorCoeff_eq_prod_mul [CompleteSpace K] [IsUltrametricDist K] (c : K) (N : ℕ) :
    (∑' k : ℕ, factorCoeff t k * c ^ k)
      = (∏ n ∈ Finset.range N, (1 + (t.q : K) ^ n * c))
        * ∑' k : ℕ, factorCoeff t k * ((t.q : K) ^ N * c) ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hq : (t.q : K) * ((t.q : K) ^ N * c) = (t.q : K) ^ (N + 1) * c := by
      rw [pow_succ]; ring
    rw [ih, t.tsum_factorCoeff_eq ((t.q : K) ^ N * c), hq, Finset.prod_range_succ]
    ring

/-- **Tail estimate near zero.** On the closed unit ball, `‖S x - 1‖ ≤ ‖x‖`. Peeling the constant
term, `S x - 1 = x · ∑' k, E (k+1) xᵏ`, and the ultrametric bound `‖∑' k, E (k+1) xᵏ‖ ≤ 1`
(each `‖E (k+1) xᵏ‖ ≤ 1`) gives the estimate. -/
lemma norm_tsum_sub_one_le [CompleteSpace K] [IsUltrametricDist K] (x : K) (hx : ‖x‖ ≤ 1) :
    ‖(∑' k : ℕ, factorCoeff t k * x ^ k) - 1‖ ≤ ‖x‖ := by
  have hsum := t.factorCoeff_summable x
  rw [hsum.tsum_eq_zero_add]
  simp only [factorCoeff_zero, pow_zero, mul_one, add_sub_cancel_left]
  have hcongr : (∑' k : ℕ, factorCoeff t (k + 1) * x ^ (k + 1))
      = x * ∑' k : ℕ, factorCoeff t (k + 1) * x ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ]; ring
  rw [hcongr, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (t.norm_factorCoeff_le_one _) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hx)

/-- **The Euler `q`-binomial expansion of the elementary theta factor.** For every `c`,
```
thetaProdFactor c = ∏' n, (1 + qⁿ c) = ∑' k, E k cᵏ.
```
Both sides agree because `S c = ∑' k, E k cᵏ` satisfies the defining functional equation of
`thetaProdFactor`; iterating it peels the finite product `∏ n < N, (1 + qⁿ c)`, whose limit
is `thetaProdFactor c`, while the remainder `S (q^N c) → S 0 = 1` since `q^N c → 0`. -/
theorem thetaProdFactor_eq_tsum [CompleteSpace K] [IsUltrametricDist K] (c : K) :
    t.thetaProdFactor c = ∑' k : ℕ, factorCoeff t k * c ^ k := by
  -- Partial products converge to `thetaProdFactor c`.
  have hprod : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + (t.q : K) ^ n * c)) atTop
      (𝓝 (t.thetaProdFactor c)) := by
    have h := (t.multipliable_thetaProdFactor c).hasProd.tendsto_prod_nat
    rwa [← thetaProdFactor_apply] at h
  -- The remainder tends to `1`.
  have hS : Tendsto (fun N => ∑' k : ℕ, factorCoeff t k * ((t.q : K) ^ N * c) ^ k) atTop (𝓝 1) := by
    have hqc : Tendsto (fun N : ℕ => (t.q : K) ^ N * c) atTop (𝓝 0) := by
      simpa using t.tendsto_pow_atTop_zero.mul_const c
    have hnorm : Tendsto (fun N : ℕ => ‖(t.q : K) ^ N * c‖) atTop (𝓝 0) := by
      simpa using hqc.norm
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [hnorm.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with N hN
    exact t.norm_tsum_sub_one_le _ hN
  -- Combine and use uniqueness of limits.
  have hcomb : Tendsto (fun N => (∏ n ∈ Finset.range N, (1 + (t.q : K) ^ n * c))
      * ∑' k : ℕ, factorCoeff t k * ((t.q : K) ^ N * c) ^ k) atTop
      (𝓝 (t.thetaProdFactor c * 1)) := hprod.mul hS
  rw [mul_one] at hcomb
  have hconst : Tendsto (fun _ : ℕ => ∑' k : ℕ, factorCoeff t k * c ^ k) atTop
      (𝓝 (∑' k : ℕ, factorCoeff t k * c ^ k)) := tendsto_const_nhds
  rw [funext fun N => t.tsum_factorCoeff_eq_prod_mul c N] at hconst
  exact (tendsto_nhds_unique hconst hcomb).symm

end TateParameter

end TateCurvesTheta

end TateThetaFactorSeries

section TateThetaDivisor

-- Adapted from LANA-Project/tate-curves-theta, Theta/Divisor.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The zero divisor of the `q`-theta function

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the product
form of the `q`-theta function (`TateCurvesTheta.Theta.Product`)
```
thetaProd q u = thetaProdFactor (-q) · thetaProdFactor (q · u) · thetaProdFactor u⁻¹,
        thetaProdFactor c = ∏' n : ℕ, (1 + qⁿ · c),
```
exhibits each zero of the theta function as the vanishing of an explicit linear factor
`1 + qⁿ · c`. This file reads off the **zero locus** of `thetaProd`: it is exactly the
`qᶻ`-orbit of `-1`,
```
thetaProd q u = 0  ↔  ∃ k : ℤ, (u : K) = -qᵏ,
```
the classical statement that the Tate theta function has its zeros along a single `qᶻ`-orbit,
so it descends to a **degree-one divisor** (a single point) on the Tate curve `E_q = Kˣ/qᶻ`.
This is the geometric input that makes `θ` the theta function of a principal polarization.

## Strategy

Over a complete normed field an infinite product `∏' (1 + f n)` is nonzero as soon as every
factor is nonzero and `‖f‖` is summable (`tprod_one_add_ne_zero_of_summable`); conversely a
single vanishing factor forces the whole product to vanish (peel it off with
`Multipliable.prod_mul_tprod_nat_mul'`). For `thetaProdFactor c = ∏' n, (1 + qⁿ c)` this gives
```
thetaProdFactor c = 0  ↔  ∃ n : ℕ, 1 + qⁿ · c = 0        (`thetaProdFactor_eq_zero_iff`).
```
The constant factor `thetaProdFactor (-q) = ∏' (1 - qⁿ⁺¹)` never vanishes (`q` is not a root of
unity), while the two `u`-dependent factors vanish precisely at `u = -q⁻⁽ⁿ⁺¹⁾` and `u = -qⁿ`;
folding the two sign-parametrized families of exponents into all of `ℤ` gives the orbit.

## Relation to the series `theta`

The naive series `theta` (`TateCurvesTheta.Theta.Basic`) and the product form `thetaProd`
satisfy the same `q`-periodicity functional equation (`theta_q_smul`, `thetaProd_q_smul`), but
the identity `theta = thetaProd` itself is a **documented seam** in
`TateCurvesTheta.Theta.Product` (it needs a nonarchimedean Liouville/properness input for
`Kˣ/qᶻ` not yet in this tree). Accordingly the divisor is computed here for `thetaProd`, and the
transfer to the series is packaged as `theta_eq_zero_iff_of_eq_thetaProd`, which yields the
divisor of `theta` verbatim the moment that seam is closed.

## Transport to `E_q(K)` = `Kˣ/qᶻ`

The `qᶻ`-orbit statement `thetaProd_zero_orbit` (any two zeros differ by an integer power of `q`)
is the elementary, `Kˣ`-level form of “the zeros form a single point of `Kˣ/qᶻ`”. Packaging it
through the analytic-quotient group `AnalyticQuotient := Kˣ ⧸ qᶻ` (which is built on the separate
`TateDatum` structure) is left as a documented seam, matching the divisor-transport seam noted in
the issue.

## Main results

* `TateParameter.thetaProdFactor_eq_zero_iff`: `thetaProdFactor c = 0 ↔ ∃ n, 1 + qⁿ c = 0`.
* `TateParameter.thetaProdFactor_neg_q_ne_zero`: the constant factor `thetaProdFactor (-q)` is
  nonzero.
* `TateParameter.thetaProd_eq_zero_iff`: `thetaProd q u = 0 ↔ ∃ k : ℤ, (u : K) = -qᵏ`.
* `TateParameter.thetaProd_zero_orbit`: the zeros of `thetaProd` form a single `qᶻ`-orbit.
* `TateParameter.theta_eq_zero_iff_of_eq_thetaProd`: the divisor of the series `theta`, granted
  the `theta = thetaProd` seam.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V.
* S. Mochizuki, *The Étale Theta Function*, §1, Proposition 1.4.
-/

open Filter Topology

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K)

/-- The norms `‖qⁿ · c‖ = ‖q‖ⁿ ‖c‖` form a summable (geometric) sequence, the analytic input to
both the nonvanishing and the factor-peeling arguments below. -/
private lemma summable_norm_qpow_mul (c : K) :
    Summable (fun n : ℕ => ‖(t.q : K) ^ n * c‖) := by
  have h : (fun n : ℕ => ‖(t.q : K) ^ n * c‖) = fun n : ℕ => ‖(t.q : K)‖ ^ n * ‖c‖ := by
    funext n; rw [norm_mul, norm_pow]
  rw [h]
  exact (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one).mul_right ‖c‖

/-- **Zero criterion for the elementary factor.** Over a complete field the product
`thetaProdFactor c = ∏' n, (1 + qⁿ c)` vanishes **iff** one of its factors vanishes. The forward
direction is the contrapositive of `tprod_one_add_ne_zero_of_summable` (all factors nonzero ⇒
nonzero product); the backward direction peels the vanishing factor off with
`Multipliable.prod_mul_tprod_nat_mul'`. -/
lemma thetaProdFactor_eq_zero_iff [CompleteSpace K] (c : K) :
    t.thetaProdFactor c = 0 ↔ ∃ n : ℕ, (1 : K) + (t.q : K) ^ n * c = 0 := by
  have hsum := t.summable_norm_qpow_mul c
  constructor
  · intro h
    by_contra hcon
    have hcon' : ∀ n : ℕ, (1 : K) + (t.q : K) ^ n * c ≠ 0 := fun n hn => hcon ⟨n, hn⟩
    have hne :=
      tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => (t.q : K) ^ n * c) hcon' hsum
    rw [thetaProdFactor] at h
    exact hne h
  · rintro ⟨m, hm⟩
    have hshift : Multipliable (fun n : ℕ => (1 : K) + (t.q : K) ^ (n + (m + 1)) * c) := by
      have h := t.multipliable_thetaProdFactor ((t.q : K) ^ (m + 1) * c)
      have hfun : (fun n : ℕ => (1 : K) + (t.q : K) ^ (n + (m + 1)) * c)
          = fun n : ℕ => (1 : K) + (t.q : K) ^ n * ((t.q : K) ^ (m + 1) * c) := by
        funext n; rw [pow_add]; ring
      rw [hfun]; exact h
    have hkey := Multipliable.prod_mul_tprod_nat_mul'
      (f := fun n : ℕ => (1 : K) + (t.q : K) ^ n * c) (k := m + 1) hshift
    rw [thetaProdFactor, ← hkey,
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm, zero_mul]

/-- The **constant factor never vanishes**: `thetaProdFactor (-q) = ∏' n, (1 - qⁿ⁺¹) ≠ 0`, since
`q` is not a root of unity (`thetaProdFactor_neg_q_factor_ne_zero`). -/
lemma thetaProdFactor_neg_q_ne_zero [CompleteSpace K] :
    t.thetaProdFactor (-(t.q : K)) ≠ 0 := by
  rw [ne_eq, t.thetaProdFactor_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact t.thetaProdFactor_neg_q_factor_ne_zero n hn

/-- The middle factor `thetaProdFactor (q · u)` vanishes exactly along `u = -q⁻⁽ⁿ⁺¹⁾`. -/
private lemma factor2_pointwise (u : Kˣ) (n : ℕ) :
    (1 : K) + (t.q : K) ^ n * ((t.q : K) * (u : K)) = 0 ↔
      (u : K) = -(t.q : K) ^ (-((n : ℤ) + 1)) := by
  have hqn : (t.q : K) ^ (n + 1) ≠ 0 := pow_ne_zero _ t.q.ne_zero
  rw [show (-((n : ℤ) + 1)) = -(((n + 1 : ℕ)) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; rw [h]; field_simp; ring

/-- The trailing factor `thetaProdFactor u⁻¹` vanishes exactly along `u = -qⁿ`. -/
private lemma factor3_pointwise (u : Kˣ) (n : ℕ) :
    (1 : K) + (t.q : K) ^ n * (u : K)⁻¹ = 0 ↔ (u : K) = -(t.q : K) ^ (n : ℤ) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  rw [zpow_natCast]
  constructor
  · intro h; field_simp at h; linear_combination h
  · intro h; rw [h]; field_simp; ring

/-- **The zero divisor of the product form.** The `q`-theta product vanishes exactly on the
`qᶻ`-orbit of `-1`:
```
thetaProd q u = 0  ↔  ∃ k : ℤ, (u : K) = -qᵏ.
```
The constant factor `thetaProdFactor (-q)` is nonzero, so `thetaProd u = 0` iff one of the two
`u`-dependent factors vanishes; `factor2_pointwise`/`factor3_pointwise` locate their zeros at the
exponents `-(n+1)` and `n`, which together sweep out all of `ℤ`. -/
theorem thetaProd_eq_zero_iff [CompleteSpace K] (u : Kˣ) :
    t.thetaProd u = 0 ↔ ∃ k : ℤ, (u : K) = -(t.q : K) ^ k := by
  rw [thetaProd_apply, mul_eq_zero, mul_eq_zero, or_iff_right t.thetaProdFactor_neg_q_ne_zero,
    t.thetaProdFactor_eq_zero_iff, t.thetaProdFactor_eq_zero_iff]
  simp only [t.factor2_pointwise u, t.factor3_pointwise u]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨-((n : ℤ) + 1), hn⟩
    · exact ⟨(n : ℤ), hn⟩
  · rintro ⟨k, hk⟩
    by_cases h0 : 0 ≤ k
    · right
      exact ⟨k.toNat, by rw [Int.toNat_of_nonneg h0]; exact hk⟩
    · left
      refine ⟨(-k - 1).toNat, ?_⟩
      rw [show (-(((-k - 1).toNat : ℤ) + 1)) = k by
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -k - 1)]; ring]
      exact hk

/-- **The zeros form a single `qᶻ`-orbit.** Any two zeros of `thetaProd` differ by an integer
power of `q`, so the zero locus descends to a single point of `Kˣ/qᶻ` — a degree-one divisor on
the Tate curve. -/
theorem thetaProd_zero_orbit [CompleteSpace K] {u v : Kˣ}
    (hu : t.thetaProd u = 0) (hv : t.thetaProd v = 0) :
    ∃ k : ℤ, (u : K) = (t.q : K) ^ k * (v : K) := by
  obtain ⟨a, ha⟩ := (t.thetaProd_eq_zero_iff u).mp hu
  obtain ⟨b, hb⟩ := (t.thetaProd_eq_zero_iff v).mp hv
  have hqb : (t.q : K) ^ b ≠ 0 := zpow_ne_zero b t.q.ne_zero
  refine ⟨a - b, ?_⟩
  rw [ha, hb, zpow_sub₀ t.q.ne_zero]
  field_simp

/-- **The zero divisor of the series `theta`, granted the `theta = thetaProd` identity.** Once the
Jacobi-triple-product identity `theta u = thetaProd u` (the documented seam in
`TateCurvesTheta.Theta.Product`) is available at `u`, the divisor of the naive theta series is the
same `qᶻ`-orbit of `-1` as for the product form. -/
theorem theta_eq_zero_iff_of_eq_thetaProd [CompleteSpace K] (u : Kˣ)
    (h : t.theta u = t.thetaProd u) :
    t.theta u = 0 ↔ ∃ k : ℤ, (u : K) = -(t.q : K) ^ k := by
  rw [h]; exact t.thetaProd_eq_zero_iff u

end TateParameter

end TateCurvesTheta

end TateThetaDivisor
