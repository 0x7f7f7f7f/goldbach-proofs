import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TateStrassmann in the Goldbach archive (Apache-2.0).

section TateAnalysisMaxTerm

-- Adapted from LANA-Project/tate-curves-theta, Analysis/MaxTerm.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The maximum term of a summable family is attained

Over a normed additive group, a summable family `g : ι → M` that is not identically zero attains
its supremum norm: there is an index `i₀` with `g i₀ ≠ 0` and `‖g i‖ ≤ ‖g i₀‖` for every `i`.
This is elementary — summability forces `‖g i‖ → 0` along the cofinite filter, so every
superlevel set `{i | ‖g i‖ ≥ ε}` is finite and a maximum can be selected over one of them — but it
is a foundational ingredient of the nonarchimedean theory of the *maximum term* of a convergent
(Laurent) series.

Together with the dominant-term principle
`IsUltrametricDist.norm_tsum_eq_of_dominant` (`Analysis/UltrametricSum.lean`), this is the second
step of the Newton-polygon programme for nonarchimedean Laurent coefficient uniqueness (the
`LaurentStrictDom`/`LaurentCoeffUnique` seam of `Theta/LaurentUnique.lean`): at a fixed radius
`ρ = ‖u‖` the terms `‖cₙ · uⁿ‖` of a convergent Laurent series attain a maximum at some index
`n₀`. The remaining, genuinely harder Newton-polygon step is to choose the radius `u : Kˣ` so that
this maximum is attained *uniquely* (strict domination); that residual seam is `LaurentStrictDom`.

## Main results

* `Summable.exists_max_norm` : a nonzero summable family attains its supremum norm at some index.
* `TateCurvesTheta.exists_max_norm_laurent` : the specialization to a convergent Laurent family
  `n : ℤ ↦ cₙ · uⁿ` at a fixed unit `u : Kˣ`: the maximum term is attained at some index `n₀` with
  `cₙ₀ ≠ 0`.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* A. Robert, *A Course in p-adic Analysis*, §6.1 (the maximum term of a nonarchimedean series).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, §IV (Newton polygons).
-/

open Filter Topology

/-- **The maximum term of a nonzero summable family is attained.** If `g : ι → M` is summable and
`g i₁ ≠ 0` for some `i₁`, then there is an index `i₀` at which the norm is maximal: `g i₀ ≠ 0` and
`‖g i‖ ≤ ‖g i₀‖` for every `i`.

Summability makes the norms tend to `0` along the cofinite filter, so the superlevel set
`{i | ‖g i₁‖ ≤ ‖g i‖}` is finite and nonempty (it contains `i₁`); a maximum over it dominates
every term, since outside it `‖g i‖ < ‖g i₁‖ ≤ ‖g i₀‖`. -/
theorem Summable.exists_max_norm {ι M : Type*} [NormedAddCommGroup M] {g : ι → M}
    (hg : Summable g) {i₁ : ι} (hi₁ : g i₁ ≠ 0) :
    ∃ i₀, g i₀ ≠ 0 ∧ ∀ i, ‖g i‖ ≤ ‖g i₀‖ := by
  classical
  have hpos : 0 < ‖g i₁‖ := norm_pos_iff.mpr hi₁
  -- Summability makes the norms tend to `0` along the cofinite filter.
  have htend : Tendsto (fun i => ‖g i‖) cofinite (𝓝 0) := by
    simpa using hg.tendsto_cofinite_zero.norm
  have hev : ∀ᶠ i in cofinite, ‖g i‖ < ‖g i₁‖ := htend.eventually (Iio_mem_nhds hpos)
  -- Hence the superlevel set `{i | ‖g i₁‖ ≤ ‖g i‖}` is finite.
  have hfin : {i | ‖g i₁‖ ≤ ‖g i‖}.Finite := by
    refine (eventually_cofinite.mp hev).subset fun i hi => ?_
    simpa only [Set.mem_setOf_eq, not_lt] using hi
  have hmem₁ : i₁ ∈ {i | ‖g i₁‖ ≤ ‖g i‖} := le_refl ‖g i₁‖
  have hne : hfin.toFinset.Nonempty := ⟨i₁, hfin.mem_toFinset.mpr hmem₁⟩
  -- Take the argmax over the finite superlevel set.
  obtain ⟨i₀, hi₀mem, hi₀max⟩ := hfin.toFinset.exists_max_image (fun i => ‖g i‖) hne
  have hi₀S : ‖g i₁‖ ≤ ‖g i₀‖ := hfin.mem_toFinset.mp hi₀mem
  refine ⟨i₀, norm_pos_iff.mp (lt_of_lt_of_le hpos hi₀S), fun i => ?_⟩
  by_cases hi : i ∈ hfin.toFinset
  · exact hi₀max i hi
  · -- Outside the superlevel set the term is already dominated by `‖g i₁‖ ≤ ‖g i₀‖`.
    have hlt : ‖g i‖ < ‖g i₁‖ := by
      by_contra h
      exact hi (hfin.mem_toFinset.mpr (not_lt.mp h))
    exact le_trans hlt.le hi₀S

namespace TateCurvesTheta

/-- **The maximum term of a convergent Laurent series is attained.** At a fixed radius (a unit
`u : Kˣ`), if the two-sided family `n ↦ cₙ · uⁿ` is summable and some coefficient `cₘ ≠ 0`, then
the term of maximal norm is attained at an index `n₀` with `cₙ₀ ≠ 0`:
`‖cₙ · uⁿ‖ ≤ ‖cₙ₀ · uⁿ₀‖` for every `n`.

This is the fixed-radius maximum-term selection feeding the Newton-polygon vertex step of the
`LaurentStrictDom` seam in `Theta/LaurentUnique.lean`. -/
theorem exists_max_norm_laurent {K : Type*} [NormedField K] {c : ℤ → K} {u : Kˣ}
    (hsum : Summable fun n : ℤ => c n * (u : K) ^ n) {m : ℤ} (hm : c m ≠ 0) :
    ∃ n₀ : ℤ, c n₀ ≠ 0 ∧ ∀ n : ℤ, ‖c n * (u : K) ^ n‖ ≤ ‖c n₀ * (u : K) ^ n₀‖ := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hm' : c m * (u : K) ^ m ≠ 0 := mul_ne_zero hm (zpow_ne_zero m hu)
  obtain ⟨n₀, hn₀, hmax⟩ := hsum.exists_max_norm hm'
  exact ⟨n₀, left_ne_zero_of_mul hn₀, hmax⟩

end TateCurvesTheta

end TateAnalysisMaxTerm

section TateAnalysisUltrametricSum

-- Adapted from LANA-Project/tate-curves-theta, Analysis/UltrametricSum.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The dominant-term principle for ultrametric infinite sums

Over a complete ultrametric normed group, a summable family with a **strictly dominant** term
has its sum controlled by that term: if `‖g i₀‖ > ‖g i‖` for every `i ≠ i₀`, then
`‖∑' i, g i‖ = ‖g i₀‖`. In particular such a sum is nonzero whenever the dominant term is.

This is the additive/`tsum` analogue of the ultrametric “isosceles” principle
`IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm`, extended from two summands to an infinite
summable family. It is the reusable analytic core behind nonarchimedean coefficient uniqueness
for convergent Laurent series (a `∑' n : ℤ, cₙ uⁿ` that vanishes on all of `Kˣ` must have all
`cₙ = 0`): picking a radius `‖u‖` at which one coefficient strictly dominates forces that
coefficient to vanish.

## Main results

* `IsUltrametricDist.norm_tsum_eq_of_dominant` : for a summable `g : ι → M` with a strictly
  dominant term at `i₀`, `‖∑' i, g i‖ = ‖g i₀‖`.
* `IsUltrametricDist.tsum_ne_zero_of_dominant` : the same hypotheses with `g i₀ ≠ 0` give
  `∑' i, g i ≠ 0`.

## Implementation notes

The tail `∑' i, (if i = i₀ then 0 else g i)` is bounded strictly below `‖g i₀‖` by combining:
* `Summable.tendsto_cofinite_zero`, so `{i | ‖g i‖ ≥ ‖g i₀‖}`-type superlevel sets are finite and
  the tail admits a *uniform* bound `C < ‖g i₀‖` (finite max over the superlevel set, else a
  fixed fraction of `‖g i₀‖`);
* `IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg` to push that bound through the `tsum`;
* `IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm` to conclude via the isosceles law.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* A. Robert, *A Course in p-adic Analysis*, §6.1 (nonarchimedean series and the maximum term).
-/

open Filter Topology

namespace IsUltrametricDist

variable {ι : Type*} {M : Type*} [NormedAddCommGroup M] [IsUltrametricDist M] [CompleteSpace M]

/-- **Uniform strict bound on the non-dominant part.** If `g` is summable and `‖g i‖ < r` for
every `i` while `0 < r`, and moreover the family decays (which summability supplies), there is a
single `C < r` bounding every `‖g i‖`. Stated for the `if`-masked family so it can bound the
tail of a dominant-term decomposition. -/
theorem exists_uniform_bound_lt_of_summable {g : ι → M} (hg : Summable g) {r : ℝ} (hr : 0 < r)
    (hlt : ∀ i, ‖g i‖ < r) : ∃ C, C < r ∧ ∀ i, ‖g i‖ ≤ C := by
  classical
  have hr2 : (0 : ℝ) < r / 2 := by positivity
  -- Summability makes the norms tend to `0` along the cofinite filter.
  have htend : Tendsto (fun i => ‖g i‖) cofinite (𝓝 0) := by
    simpa using hg.tendsto_cofinite_zero.norm
  have hev : ∀ᶠ i in cofinite, ‖g i‖ < r / 2 := htend.eventually (Iio_mem_nhds hr2)
  -- Hence the superlevel set `{i | r / 2 ≤ ‖g i‖}` is finite.
  have hfin : {i | ¬ ‖g i‖ < r / 2}.Finite := eventually_cofinite.mp hev
  by_cases hne : hfin.toFinset.Nonempty
  · -- Take the max of `r / 2` and the finite maximum over the superlevel set.
    refine ⟨max (r / 2) (hfin.toFinset.sup' hne (fun i => ‖g i‖)), ?_, ?_⟩
    · exact max_lt (by linarith) ((Finset.sup'_lt_iff hne).mpr (fun i _ => hlt i))
    · intro i
      by_cases hi : i ∈ hfin.toFinset
      · exact le_trans (Finset.le_sup' (fun i => ‖g i‖) hi) (le_max_right _ _)
      · have hlt2 : ‖g i‖ < r / 2 := by
          by_contra h
          exact hi (hfin.mem_toFinset.mpr h)
        exact le_trans hlt2.le (le_max_left _ _)
  · -- The superlevel set is empty, so `r / 2` already bounds everything.
    refine ⟨r / 2, by linarith, fun i => ?_⟩
    have hlt2 : ‖g i‖ < r / 2 := by
      by_contra h
      exact hne ⟨i, hfin.mem_toFinset.mpr h⟩
    exact hlt2.le

/-- **Dominant-term principle for ultrametric sums.** For a summable family `g : ι → M` over a
complete ultrametric normed additive group, if the term at `i₀` strictly dominates all others in
norm (`‖g i‖ < ‖g i₀‖` for `i ≠ i₀`), then the whole sum has norm exactly `‖g i₀‖`. -/
theorem norm_tsum_eq_of_dominant {g : ι → M} (hg : Summable g) {i₀ : ι}
    (hdom : ∀ i, i ≠ i₀ → ‖g i‖ < ‖g i₀‖) : ‖∑' i, g i‖ = ‖g i₀‖ := by
  classical
  by_cases hz : g i₀ = 0
  · -- If the dominant term is zero, every term is zero and so is the sum.
    have hall : ∀ i, g i = 0 := by
      intro i
      rcases eq_or_ne i i₀ with hi | hi
      · rw [hi]; exact hz
      · have := hdom i hi
        rw [hz, norm_zero] at this
        exact absurd (norm_nonneg _) (not_le.mpr this)
    rw [tsum_congr hall, tsum_zero, hz]
  · have hpos : 0 < ‖g i₀‖ := norm_pos_iff.mpr hz
    -- Mask out the dominant term; the remaining family is summable.
    have hupd : Summable (Function.update g i₀ 0) := hg.update i₀ 0
    have hlt : ∀ i, ‖Function.update g i₀ 0 i‖ < ‖g i₀‖ := by
      intro i
      rcases eq_or_ne i i₀ with hi | hi
      · simpa [hi] using hpos
      · rw [Function.update_of_ne hi]
        exact hdom i hi
    -- Uniformly bound the tail strictly below `‖g i₀‖`.
    obtain ⟨C, hClt, hCbd⟩ := exists_uniform_bound_lt_of_summable hupd hpos hlt
    have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hCbd i₀)
    have htlt : ‖∑' i, Function.update g i₀ 0 i‖ < ‖g i₀‖ :=
      lt_of_le_of_lt (norm_tsum_le_of_forall_le_of_nonneg hCnn hCbd) hClt
    -- Split off the dominant term and apply the isosceles law.
    have hdecomp : ∑' i, g i = g i₀ + ∑' i, Function.update g i₀ 0 i := by
      rw [hg.tsum_eq_add_tsum_ite i₀]
      congr 1
      exact tsum_congr (fun i => (Function.update_apply g i₀ 0 i).symm)
    rw [hdecomp, norm_add_eq_max_of_norm_ne_norm (ne_of_gt htlt), max_eq_left htlt.le]

/-- **A dominant-term ultrametric sum is nonzero.** If `g` is summable, `g i₀ ≠ 0`, and `i₀`
strictly dominates every other term in norm, then `∑' i, g i ≠ 0`. -/
theorem tsum_ne_zero_of_dominant {g : ι → M} (hg : Summable g) {i₀ : ι} (hi₀ : g i₀ ≠ 0)
    (hdom : ∀ i, i ≠ i₀ → ‖g i‖ < ‖g i₀‖) : ∑' i, g i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_tsum_eq_of_dominant hg hdom]
  exact norm_ne_zero_iff.mpr hi₀

end IsUltrametricDist

end TateAnalysisUltrametricSum

section TateAnalysisStrassmann

-- Adapted from LANA-Project/tate-curves-theta, Analysis/Strassmann.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Strassmann's theorem on the closed unit ball

Over a complete nonarchimedean field `K`, a one-sided power series `f v = ∑' n, fₙ vⁿ` whose
coefficients tend to zero (so the series converges on the closed unit ball `𝒪 = {v | ‖v‖ ≤ 1}`)
and which is not identically zero has only **finitely many zeros** in `𝒪`. This is *Strassmann's
theorem*, the nonarchimedean finiteness-of-zeros fact, and the analytic heart of the
Newton-polygon programme for Laurent coefficient uniqueness (`LaurentSphereZerosFinite`, the
residual seam of `Theta/LaurentSphere.lean`).

Unlike the archimedean identity theorem, which relies on preconnectedness, the nonarchimedean
argument is a genuine Weierstrass-division induction: writing `N` for the largest index attaining
`maxₙ ‖fₙ‖`, one shows by induction on `N` that `f` has at most `N` zeros in `𝒪`. The base case
`N = 0` is the ultrametric maximum-modulus principle (the constant term strictly dominates, so
`f` never vanishes); the inductive step divides out a root `α` (`f v = (v - α) · g v`) and checks
that `g` has largest max-index `N - 1`.

## Main results

* `TateCurvesTheta.Strassmann.finite_zeros` : a nonzero convergent one-sided power series over a
  complete nonarchimedean field has finitely many zeros on the closed unit ball.

## References

* A. Robert, *A Course in p-adic Analysis*, §6.1–6.2 (the maximum term; Strassmann's theorem;
  finiteness of zeros).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, §IV (Newton polygons).
* J. W. S. Cassels, *Local Fields*, §4 (Weierstrass preparation / Strassmann).
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
-/

open Filter Topology

namespace TateCurvesTheta.Strassmann

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Comparison test for summability over a complete nonarchimedean field: a family dominated
termwise in norm by a summable one is itself summable. -/
theorem summable_of_norm_le {ι : Type*} {f g : ι → K} (hf : Summable f)
    (h : ∀ i, ‖g i‖ ≤ ‖f i‖) : Summable g := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero] at hf ⊢
  refine squeeze_zero_norm (a := fun i => ‖f i‖) (fun i => h i) ?_
  simpa using hf.norm

/-- If the coefficients are summable, the one-sided power series `∑' n, fₙ vⁿ` converges for every
`v` in the closed unit ball `‖v‖ ≤ 1`. -/
theorem summable_mul_pow {f : ℕ → K} (hf : Summable f) {v : K} (hv : ‖v‖ ≤ 1) :
    Summable fun n : ℕ => f n * v ^ n := by
  refine summable_of_norm_le hf fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖f n‖ * ‖v‖ ^ n ≤ ‖f n‖ * 1 ^ n :=
        by gcongr
    _ = ‖f n‖ := by rw [one_pow, mul_one]

omit [CompleteSpace K] in
/-- **Uniform strict bound on the tail.** If `N` is (an index attaining) the maximum term and the
coefficients strictly beyond `N` are all strictly smaller than `‖f N‖`, then there is a single
constant `C < ‖f N‖` bounding *all* of them. This packages the finiteness of the superlevel set
into a usable strict bound. -/
theorem exists_bound_lt {f : ℕ → K} (hf : Summable f) {N : ℕ} (hfN : f N ≠ 0)
    (hlast : ∀ n, N < n → ‖f n‖ < ‖f N‖) :
    ∃ C, 0 ≤ C ∧ C < ‖f N‖ ∧ ∀ m, N < m → ‖f m‖ ≤ C := by
  have hMpos : 0 < ‖f N‖ := norm_pos_iff.mpr hfN
  have hsfs : Summable fun j : ℕ => f (N + 1 + j) :=
    ((summable_nat_add_iff (N + 1)).mpr hf).congr fun j => by rw [Nat.add_comm]
  -- turn `m > N` into the shifted index `j = m - (N+1)`
  have key : ∀ (C : ℝ), (∀ j : ℕ, ‖f (N + 1 + j)‖ ≤ C) → ∀ m, N < m → ‖f m‖ ≤ C := by
    intro C hC m hm
    have hm' : N + 1 + (m - (N + 1)) = m := by omega
    have := hC (m - (N + 1))
    rwa [hm'] at this
  by_cases hz : ∀ j : ℕ, f (N + 1 + j) = 0
  · exact ⟨0, le_refl 0, hMpos, key 0 fun j => by rw [hz j, norm_zero]⟩
  · rw [not_forall] at hz
    obtain ⟨j₁, hj₁⟩ := hz
    obtain ⟨j₀, _, hj₀⟩ := hsfs.exists_max_norm hj₁
    refine ⟨‖f (N + 1 + j₀)‖, norm_nonneg _, ?_, key _ hj₀⟩
    exact hlast _ (by omega)

/-- **Maximum-modulus principle (Strassmann base case).** If the constant term `f 0` strictly
dominates every higher coefficient in norm, then `f` vanishes nowhere on the closed unit ball:
the sum is congruent to `f 0` modulo strictly smaller terms, so its norm equals `‖f 0‖ > 0`. -/
theorem tsum_mul_pow_ne_zero {f : ℕ → K} (hf : Summable f) (hf0 : f 0 ≠ 0)
    (hlast : ∀ n, 0 < n → ‖f n‖ < ‖f 0‖) {v : K} (hv : ‖v‖ ≤ 1) :
    (∑' n : ℕ, f n * v ^ n) ≠ 0 := by
  obtain ⟨C, hC0, hCM, hCbd⟩ := exists_bound_lt hf hf0 hlast
  have hsum := summable_mul_pow hf hv
  intro hzero
  rw [hsum.tsum_eq_zero_add] at hzero
  simp only [pow_zero, mul_one] at hzero
  set tail := ∑' n : ℕ, f (n + 1) * v ^ (n + 1) with htail
  have htailbd : ‖tail‖ ≤ C := by
    rw [htail]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC0 fun n => ?_
    rw [norm_mul, norm_pow]
    calc ‖f (n + 1)‖ * ‖v‖ ^ (n + 1) ≤ ‖f (n + 1)‖ * 1 ^ (n + 1) := by gcongr
      _ = ‖f (n + 1)‖ := by rw [one_pow, mul_one]
      _ ≤ C := hCbd (n + 1) (by omega)
  have hne : ‖f 0‖ ≠ ‖tail‖ := (ne_of_lt (lt_of_le_of_lt htailbd hCM)).symm
  have heq : ‖f 0 + tail‖ = ‖f 0‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
        max_eq_left (le_of_lt (lt_of_le_of_lt htailbd hCM))]
  rw [hzero, norm_zero] at heq
  exact hf0 (norm_eq_zero.mp heq.symm)

/-! ### Weierstrass division by `v - α` -/

/-- The coefficients of the Weierstrass quotient `f v / (v - α)`, namely
`g n = ∑' j, f (n + 1 + j) · αʲ`. When `α` is a root of `f` on the ball, `f v = (v - α) · g v`. -/
noncomputable def wCoeff (f : ℕ → K) (α : K) (n : ℕ) : K := ∑' j : ℕ, f (n + 1 + j) * α ^ j

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- Unfolding lemma for `wCoeff`. -/
theorem wCoeff_apply (f : ℕ → K) (α : K) (n : ℕ) :
    wCoeff f α n = ∑' j : ℕ, f (n + 1 + j) * α ^ j := rfl

/-- Each defining series of `wCoeff` converges (for `‖α‖ ≤ 1`). -/
theorem wCoeff_summable_family {f : ℕ → K} (hf : Summable f) {α : K} (hα : ‖α‖ ≤ 1) (n : ℕ) :
    Summable fun j : ℕ => f (n + 1 + j) * α ^ j := by
  have hshift : Summable fun j : ℕ => f (n + 1 + j) :=
    ((summable_nat_add_iff (n + 1)).mpr hf).congr fun j => by rw [Nat.add_comm]
  refine summable_of_norm_le hshift fun j => ?_
  rw [norm_mul, norm_pow]
  calc ‖f (n + 1 + j)‖ * ‖α‖ ^ j ≤ ‖f (n + 1 + j)‖ * 1 ^ j := by gcongr
    _ = ‖f (n + 1 + j)‖ := by rw [one_pow, mul_one]

/-- The synthetic-division recursion `f (n+1) = g n - α · g (n+1)`. -/
theorem wCoeff_rec {f : ℕ → K} (hf : Summable f) {α : K} (hα : ‖α‖ ≤ 1) (n : ℕ) :
    f (n + 1) = wCoeff f α n - α * wCoeff f α (n + 1) := by
  have h1 : wCoeff f α n = f (n + 1) + α * wCoeff f α (n + 1) := by
    rw [wCoeff_apply, (wCoeff_summable_family hf hα n).tsum_eq_zero_add, wCoeff_apply,
      ← tsum_mul_left]
    congr 1
    · rw [Nat.add_zero, pow_zero, mul_one]
    · refine tsum_congr fun j => ?_
      rw [pow_succ]
      have hidx : n + 1 + (j + 1) = n + 1 + 1 + j := by omega
      rw [hidx]; ring
  rw [h1]; ring

/-- The Weierstrass quotient coefficients are again summable. -/
theorem wCoeff_summable {f : ℕ → K} (hf : Summable f) {α : K} (hα : ‖α‖ ≤ 1) :
    Summable (wCoeff f α) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hf0t : Tendsto f atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hf.tendsto_cofinite_zero
  obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp hf0t (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop P] with n hn
  rw [wCoeff_apply]
  have hbd : ‖∑' j : ℕ, f (n + 1 + j) * α ^ j‖ ≤ ε / 2 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by linarith) fun j => ?_
    rw [norm_mul, norm_pow]
    calc ‖f (n + 1 + j)‖ * ‖α‖ ^ j ≤ ‖f (n + 1 + j)‖ * 1 ^ j := by gcongr
      _ = ‖f (n + 1 + j)‖ := by rw [one_pow, mul_one]
      _ ≤ ε / 2 := by
          have := hP (n + 1 + j) (by omega)
          rw [dist_eq_norm, sub_zero] at this
          exact this.le
  linarith

/-- **The division identity.** If `α` is a root of the convergent series on the ball, then on the
whole closed ball `f v = (v - α) · g v` where `g = wCoeff f α`. This is a pure rearrangement of
convergent sums via the coefficient recursion; no Cauchy-product machinery is needed because
`v - α` is a two-term polynomial. -/
theorem tsum_wCoeff_div {f : ℕ → K} (hf : Summable f) {α : K} (hα : ‖α‖ ≤ 1)
    (hroot : (∑' n : ℕ, f n * α ^ n) = 0) {v : K} (hv : ‖v‖ ≤ 1) :
    (∑' n : ℕ, f n * v ^ n) = (v - α) * ∑' n : ℕ, wCoeff f α n * v ^ n := by
  have hg := wCoeff_summable hf hα
  have hFsum := summable_mul_pow hf hv
  have hGsum := summable_mul_pow hg hv
  -- the root relation at the constant term
  have hg0 : f 0 + α * wCoeff f α 0 = 0 := by
    have h := (summable_mul_pow hf hα).tsum_eq_zero_add
    rw [hroot, pow_zero, mul_one] at h
    have h2 : (∑' n : ℕ, f (n + 1) * α ^ (n + 1)) = α * wCoeff f α 0 := by
      rw [wCoeff_apply, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [pow_succ]
      have hidx : 0 + 1 + n = n + 1 := by omega
      rw [hidx]; ring
    rw [h2] at h; exact h.symm
  -- ∑ f·vⁿ + α·∑ g·vⁿ = ∑ (f n + α g n)·vⁿ
  have hHsum : Summable fun n : ℕ => (f n + α * wCoeff f α n) * v ^ n := by
    have hrw : (fun n : ℕ => (f n + α * wCoeff f α n) * v ^ n)
        = fun n => f n * v ^ n + α * (wCoeff f α n * v ^ n) := by funext n; ring
    rw [hrw]; exact hFsum.add (hGsum.mul_left α)
  have hHsplit : (∑' n : ℕ, (f n + α * wCoeff f α n) * v ^ n)
      = (∑' n : ℕ, f n * v ^ n) + α * ∑' n : ℕ, wCoeff f α n * v ^ n := by
    rw [← tsum_mul_left, ← hFsum.tsum_add (hGsum.mul_left α)]
    exact tsum_congr fun n => by ring
  -- and it also equals ∑ g·v^(n+1) using the recursion + root
  have hHzero : (∑' n : ℕ, (f n + α * wCoeff f α n) * v ^ n)
      = ∑' n : ℕ, wCoeff f α n * v ^ (n + 1) := by
    rw [hHsum.tsum_eq_zero_add, pow_zero, mul_one, hg0, zero_add]
    refine tsum_congr fun n => ?_
    congr 1
    have hr := wCoeff_rec hf hα n
    rw [hr]; ring
  have hshift : (∑' n : ℕ, wCoeff f α n * v ^ (n + 1))
      = v * ∑' n : ℕ, wCoeff f α n * v ^ n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [pow_succ]; ring
  have key : (∑' n : ℕ, f n * v ^ n) + α * ∑' n : ℕ, wCoeff f α n * v ^ n
      = v * ∑' n : ℕ, wCoeff f α n * v ^ n := by rw [← hHsplit, hHzero, hshift]
  rw [sub_mul, eq_sub_iff_add_eq]
  exact key

/-! ### Finiteness of the zero set -/

/-- **Strassmann's theorem, indexed form.** If `N` is the largest index attaining the maximum
coefficient norm (`f N` dominates weakly, and dominates *strictly* beyond `N`), then `f` has at
most `N` zeros on the closed unit ball — in particular, finitely many. Proved by strong induction
on `N`: with no root the zero set is empty; the base `N = 0` is the maximum-modulus principle; the
step divides out a root and recurses on the quotient, whose largest max-index is `N - 1`. -/
theorem finite_zeros_isTop (N : ℕ) : ∀ f : ℕ → K, Summable f → f N ≠ 0 →
    (∀ n, ‖f n‖ ≤ ‖f N‖) → (∀ n, N < n → ‖f n‖ < ‖f N‖) →
    {v : K | ‖v‖ ≤ 1 ∧ (∑' n : ℕ, f n * v ^ n) = 0}.Finite := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro f hf hfN hmax hlast
    by_cases hroot : ∃ α, ‖α‖ ≤ 1 ∧ (∑' n : ℕ, f n * α ^ n) = 0
    · obtain ⟨α, hα, hαroot⟩ := hroot
      obtain _ | k := N
      · exact absurd hαroot (tsum_mul_pow_ne_zero hf hfN hlast hα)
      · -- `N = k + 1`: divide by `v - α` and recurse on `g = wCoeff f α`.
        obtain ⟨C, hC0, hCM, hCbd⟩ := exists_bound_lt hf hfN hlast
        have hgsum : Summable (wCoeff f α) := wCoeff_summable hf hα
        have hterm : ∀ n j : ℕ, ‖f (n + 1 + j) * α ^ j‖ ≤ ‖f (n + 1 + j)‖ := by
          intro n j
          rw [norm_mul, norm_pow]
          calc ‖f (n + 1 + j)‖ * ‖α‖ ^ j ≤ ‖f (n + 1 + j)‖ * 1 ^ j := by gcongr
            _ = ‖f (n + 1 + j)‖ := by rw [one_pow, mul_one]
        have hgle : ∀ n, ‖wCoeff f α n‖ ≤ ‖f (k + 1)‖ := by
          intro n
          rw [wCoeff_apply]
          exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _)
            fun j => (hterm n j).trans (hmax _)
        have hgC : ∀ n, k + 1 ≤ n → ‖wCoeff f α n‖ ≤ C := by
          intro n hn
          rw [wCoeff_apply]
          exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC0
            fun j => (hterm n j).trans (hCbd _ (by omega))
        have hαgC : ‖α * wCoeff f α (k + 1)‖ ≤ C := by
          rw [norm_mul]
          calc ‖α‖ * ‖wCoeff f α (k + 1)‖ ≤ 1 * ‖wCoeff f α (k + 1)‖ := by gcongr
            _ = ‖wCoeff f α (k + 1)‖ := one_mul _
            _ ≤ C := hgC _ (le_refl _)
        have hαglt : ‖α * wCoeff f α (k + 1)‖ < ‖f (k + 1)‖ := lt_of_le_of_lt hαgC hCM
        have hgkval : wCoeff f α k = f (k + 1) + α * wCoeff f α (k + 1) := by
          have hr := wCoeff_rec hf hα k; rw [hr]; ring
        have hgkM : ‖wCoeff f α k‖ = ‖f (k + 1)‖ := by
          rw [hgkval, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hαglt.ne',
            max_eq_left hαglt.le]
        have hgk_ne : wCoeff f α k ≠ 0 := by
          rw [← norm_pos_iff, hgkM]; exact norm_pos_iff.mpr hfN
        have hgmax : ∀ n, ‖wCoeff f α n‖ ≤ ‖wCoeff f α k‖ := by rw [hgkM]; exact hgle
        have hglast : ∀ n, k < n → ‖wCoeff f α n‖ < ‖wCoeff f α k‖ := by
          intro n hn; rw [hgkM]; exact lt_of_le_of_lt (hgC n (by omega)) hCM
        have hgfin := ih k (by omega) (wCoeff f α) hgsum hgk_ne hgmax hglast
        refine (hgfin.insert α).subset ?_
        rintro v ⟨hv, hzero⟩
        rw [tsum_wCoeff_div hf hα hαroot hv] at hzero
        rcases mul_eq_zero.mp hzero with h | h
        · rw [sub_eq_zero] at h
          exact Set.mem_insert_iff.mpr (Or.inl h)
        · exact Set.mem_insert_iff.mpr (Or.inr ⟨hv, h⟩)
    · -- no root on the ball: the zero set is empty.
      refine Set.finite_empty.subset ?_
      rintro v ⟨hv, hzero⟩
      exact False.elim (hroot ⟨v, hv, hzero⟩)

/-- **Strassmann's theorem on the closed unit ball.** A convergent one-sided power series
`v ↦ ∑' n, fₙ vⁿ` over a complete nonarchimedean field, with summable coefficients and not
identically zero, has only finitely many zeros on the closed unit ball `{v | ‖v‖ ≤ 1}`. -/
theorem finite_zeros {f : ℕ → K} (hf : Summable f) (hf0 : f ≠ 0) :
    {v : K | ‖v‖ ≤ 1 ∧ (∑' n : ℕ, f n * v ^ n) = 0}.Finite := by
  -- pick an index where the coefficient norm is maximal, then the *largest* such index `N`.
  obtain ⟨i₁, hi₁⟩ : ∃ i, f i ≠ 0 := Function.ne_iff.mp hf0
  obtain ⟨i₀, hi₀, hi₀max⟩ := hf.exists_max_norm hi₁
  have hpos : 0 < ‖f i₀‖ := norm_pos_iff.mpr hi₀
  have htend : Tendsto (fun n => ‖f n‖) cofinite (𝓝 0) := by
    simpa using hf.tendsto_cofinite_zero.norm
  -- the superlevel set `{n | ‖f i₀‖ ≤ ‖f n‖}` is finite and nonempty.
  have hfin : {n : ℕ | ‖f i₀‖ ≤ ‖f n‖}.Finite := by
    have hev := Filter.eventually_cofinite.mp (htend.eventually (Iio_mem_nhds hpos))
    exact hev.subset fun n hn => not_lt.mpr (by simpa using hn)
  have hne : hfin.toFinset.Nonempty := by
    refine ⟨i₀, ?_⟩
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  set N := hfin.toFinset.max' hne with hNdef
  have hNle : ‖f i₀‖ ≤ ‖f N‖ :=
    (Set.Finite.mem_toFinset hfin).mp (hfin.toFinset.max'_mem hne)
  have hfN : f N ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpos hNle)
  have hmax : ∀ n, ‖f n‖ ≤ ‖f N‖ := fun n => (hi₀max n).trans hNle
  have hlast : ∀ n, N < n → ‖f n‖ < ‖f N‖ := by
    intro n hn
    refine lt_of_lt_of_le ?_ hNle
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : n ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hcon
    have : n ≤ N := hfin.toFinset.le_max' n hmem
    omega
  exact finite_zeros_isTop N f hf hfN hmax hlast

end TateCurvesTheta.Strassmann

end TateAnalysisStrassmann

section TateAnalysisStrassmannSphere

-- Adapted from LANA-Project/tate-curves-theta, Analysis/StrassmannSphere.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Strassmann's theorem on the unit sphere (two-sided Laurent series)

Over a complete nonarchimedean field `K`, a nonzero convergent **two-sided** Laurent series
`v ↦ ∑' n : ℤ, cₙ vⁿ` — meaning the coefficient family `c : ℤ → K` is summable (equivalently
`‖cₙ‖ → 0` as `|n| → ∞`), so the series converges for every `v` on the unit sphere `‖v‖ = 1` —
which is not identically zero has only **finitely many zeros** on the unit sphere. This is the
two-sided (annulus) analogue of ball-Strassmann (`Analysis/Strassmann.lean`), and it is the
genuine analytic core discharging `LaurentUnitSphereZerosFinite` (`Theta/LaurentSphereReduce.lean`,
#136), hence — via the radius normalization (#27) and `laurentCoeffUnique_of_sphereZerosFinite`
(#23) — the unconditional nonarchimedean Laurent coefficient-uniqueness principle.

## Proof outline

The argument is a **two-sided Weierstrass-division induction on the width** of the maximal-term
index set. Let `M = maxₙ ‖cₙ‖`, attained on the finite nonempty set `S = {n | ‖cₙ‖ = M}` (since
`‖cₙ‖ → 0` both ways), and let `lo = min S`, `hi = max S`, `W = hi − lo` the width.

* **Base `W = 0`** (a single maximal index `lo`): on the sphere `‖cₙ vⁿ‖ = ‖cₙ‖`, so `lo`
  strictly dominates and the ultrametric dominant-term principle
  `IsUltrametricDist.norm_tsum_eq_of_dominant` gives `‖∑ cₙ vⁿ‖ = M ≠ 0`: no zeros.

* **Step `W = k + 1`**: if there is no zero the set is empty; otherwise pick a zero `α`
  (`‖α‖ = 1`, `∑ cₙ αⁿ = 0`) and perform Weierstrass division `∑ cₙ vⁿ = (v − α) · ∑ gₙ vⁿ`,
  where `gₙ = ∑' j, c_{n+1+j} αʲ` is the (forward) Weierstrass quotient. Unlike the one-sided
  case, controlling `g` at `−∞` requires the **root** relation: the forward quotient equals the
  backward quotient (both equal `α^{−(n+1)}` times a one-sided tail of `∑ cₘ αᵐ = 0`), which
  gives `‖gₙ‖ ≤ sup_{m ≤ n} ‖cₘ‖`. Combined with the elementary forward bound
  `‖gₙ‖ ≤ sup_{m > n} ‖cₘ‖`, this shows `g` is summable and that its maximal-term index set is
  `[lo, hi − 1]`, i.e. width `k`. The induction hypothesis bounds `g`'s zeros, and the division
  identity gives `zeros(c) ⊆ {α} ∪ zeros(g)`.

## Main results

* `TateCurvesTheta.StrassmannSphere.finite_zeros` : a nonzero summable coefficient family `c`
  has finitely many zeros of `v ↦ ∑' n, cₙ vⁿ` on the unit sphere `{v : K | ‖v‖ = 1}`.

## References

* A. Robert, *A Course in p-adic Analysis*, §6.1–6.2 (the maximum term; Strassmann's theorem;
  finiteness of zeros on a sphere / annulus).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, §IV (Newton polygons).
* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
-/

open Filter Topology

namespace TateCurvesTheta.StrassmannSphere

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-! ### Convergence on the unit sphere -/

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The `atTop` (`n → +∞`) part of coefficient decay coming from summability. -/
theorem tendsto_atTop_norm {c : ℤ → K} (hc : Summable c) :
    Tendsto (fun n => ‖c n‖) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ‖c n‖) cofinite (𝓝 0) := by
    simpa using hc.tendsto_cofinite_zero.norm
  exact h.mono_left (by rw [Int.cofinite_eq]; exact le_sup_right)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The `atBot` (`n → -∞`) part of coefficient decay coming from summability. -/
theorem tendsto_atBot_norm {c : ℤ → K} (hc : Summable c) :
    Tendsto (fun n => ‖c n‖) atBot (𝓝 0) := by
  have h : Tendsto (fun n => ‖c n‖) cofinite (𝓝 0) := by
    simpa using hc.tendsto_cofinite_zero.norm
  exact h.mono_left (by rw [Int.cofinite_eq]; exact le_sup_left)

/-- On the unit sphere `‖v‖ = 1` the Laurent series `∑' n, cₙ vⁿ` converges. -/
theorem summable_mul_zpow {c : ℤ → K} (hc : Summable c) {v : K} (hv : ‖v‖ = 1) :
    Summable fun n : ℤ => c n * v ^ n := by
  refine Strassmann.summable_of_norm_le hc fun n => ?_
  rw [norm_mul, norm_zpow, hv, one_zpow, mul_one]

/-! ### The Weierstrass quotient -/

/-- Coefficients of the (forward) Weierstrass quotient `∑ cₙ vⁿ / (v − α)`:
`g n = ∑' j, c (n + 1 + j) · αʲ`. -/
noncomputable def wCoeff (c : ℤ → K) (α : K) (n : ℤ) : K :=
  ∑' j : ℕ, c (n + 1 + j) * α ^ j

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem wCoeff_apply (c : ℤ → K) (α : K) (n : ℤ) :
    wCoeff c α n = ∑' j : ℕ, c (n + 1 + j) * α ^ j := rfl

omit [IsUltrametricDist K] in
/-- The shifted coefficient family `j ↦ c (n + 1 + j)` is summable. -/
theorem summable_shift {c : ℤ → K} (hc : Summable c) (n : ℤ) :
    Summable fun j : ℕ => c (n + 1 + j) :=
  hc.comp_injective fun j₁ j₂ h => by exact_mod_cast add_left_cancel h

/-- Each defining series of `wCoeff` converges (for `‖α‖ ≤ 1`). -/
theorem wCoeff_summable_family {c : ℤ → K} (hc : Summable c) {α : K} (hα : ‖α‖ ≤ 1) (n : ℤ) :
    Summable fun j : ℕ => c (n + 1 + j) * α ^ j := by
  refine Strassmann.summable_of_norm_le (summable_shift hc n) fun j => ?_
  rw [norm_mul, norm_pow]
  calc ‖c (n + 1 + j)‖ * ‖α‖ ^ j ≤ ‖c (n + 1 + j)‖ * 1 ^ j := by gcongr
    _ = ‖c (n + 1 + j)‖ := by rw [one_pow, mul_one]

/-- The synthetic-division recursion `c (n+1) = g n − α · g (n+1)`. -/
theorem wCoeff_rec {c : ℤ → K} (hc : Summable c) {α : K} (hα : ‖α‖ ≤ 1) (n : ℤ) :
    c (n + 1) = wCoeff c α n - α * wCoeff c α (n + 1) := by
  have h1 : wCoeff c α n = c (n + 1) + α * wCoeff c α (n + 1) := by
    rw [wCoeff_apply, (wCoeff_summable_family hc hα n).tsum_eq_zero_add, wCoeff_apply,
      ← tsum_mul_left]
    congr 1
    · simp
    · refine tsum_congr fun j => ?_
      have hidx : n + 1 + ((j : ℤ) + 1) = n + 1 + 1 + (j : ℤ) := by ring
      push_cast
      rw [hidx, pow_succ]; ring
  rw [h1]; ring

/-- The recursion in the form `c n + α · g n = g (n − 1)`. -/
theorem wCoeff_rec' {c : ℤ → K} (hc : Summable c) {α : K} (hα : ‖α‖ ≤ 1) (n : ℤ) :
    c n + α * wCoeff c α n = wCoeff c α (n - 1) := by
  have h := wCoeff_rec hc hα (n - 1)
  have hn : n - 1 + 1 = n := by ring
  rw [hn] at h
  rw [h]; ring

/-! #### Forward and backward norm bounds -/

omit [CompleteSpace K] in
/-- **Forward bound.** `‖g n‖` is controlled by the coefficients strictly beyond `n`. -/
theorem wCoeff_norm_le_above {c : ℤ → K} {α : K} (hα : ‖α‖ ≤ 1) (n : ℤ)
    {b : ℝ} (hb : 0 ≤ b) (hbd : ∀ m, n < m → ‖c m‖ ≤ b) : ‖wCoeff c α n‖ ≤ b := by
  rw [wCoeff_apply]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hb fun j => ?_
  rw [norm_mul, norm_pow]
  calc ‖c (n + 1 + j)‖ * ‖α‖ ^ j ≤ ‖c (n + 1 + j)‖ * 1 ^ j := by gcongr
    _ = ‖c (n + 1 + j)‖ := by rw [one_pow, mul_one]
    _ ≤ b := hbd _ (by have := Int.natCast_nonneg j; omega)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `α^{n+1} · g n` is the upper tail `∑_{m > n} cₘ αᵐ` of the series (as a `ℤ`-indexed sum of the
`Ioi n`-indicator). -/
private theorem alpha_wCoeff_eq_upper {c : ℤ → K} {α : K} (hα0 : α ≠ 0) (n : ℤ) :
    α ^ (n + 1) * wCoeff c α n
      = ∑' m : ℤ, (Set.Ioi n).indicator (fun m => c m * α ^ m) m := by
  rw [wCoeff_apply, ← tsum_mul_left]
  have hinj : Function.Injective (fun j : ℕ => n + 1 + (j : ℤ)) :=
    fun a b h => by exact_mod_cast add_left_cancel h
  have hf : Function.support (fun m => (Set.Ioi n).indicator (fun m => c m * α ^ m) m)
      ⊆ Set.range (fun j : ℕ => n + 1 + (j : ℤ)) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxr
    have hxni : x ∉ Set.Ioi n := by
      intro hmem
      simp only [Set.mem_Ioi] at hmem
      exact hxr ⟨(x - n - 1).toNat, by change n + 1 + ((x - n - 1).toNat : ℤ) = x; omega⟩
    exact hx (Set.indicator_of_notMem hxni _)
  rw [← hinj.tsum_eq hf]
  refine tsum_congr fun j => ?_
  rw [Set.indicator_of_mem (by simp only [Set.mem_Ioi]; omega), ← zpow_natCast α j]
  simp only [zpow_add₀ hα0, zpow_one]
  ring

/-- **Backward bound (uses the root relation).** At a root `α` of the series, `‖g n‖` is
controlled by the coefficients up to and including `n`. -/
theorem wCoeff_norm_le_below {c : ℤ → K} (hc : Summable c) {α : K} (hα1 : ‖α‖ = 1)
    (hroot : (∑' n : ℤ, c n * α ^ n) = 0) (n : ℤ)
    {b : ℝ} (hb : 0 ≤ b) (hbd : ∀ m, m ≤ n → ‖c m‖ ≤ b) : ‖wCoeff c α n‖ ≤ b := by
  have hα0 : α ≠ 0 := by rw [← norm_pos_iff, hα1]; norm_num
  have hF : Summable fun m : ℤ => c m * α ^ m := summable_mul_zpow hc hα1
  have hUp : Summable fun m : ℤ => (Set.Ioi n).indicator (fun m => c m * α ^ m) m :=
    Strassmann.summable_of_norm_le hF fun m => by
      rw [Set.indicator_apply]; split_ifs
      · exact le_refl _
      · rw [norm_zero]; exact norm_nonneg _
  have hLo : Summable fun m : ℤ => (Set.Iic n).indicator (fun m => c m * α ^ m) m :=
    Strassmann.summable_of_norm_le hF fun m => by
      rw [Set.indicator_apply]; split_ifs
      · exact le_refl _
      · rw [norm_zero]; exact norm_nonneg _
  have hsplit : (fun m : ℤ => c m * α ^ m)
      = (fun m => (Set.Ioi n).indicator (fun m => c m * α ^ m) m
          + (Set.Iic n).indicator (fun m => c m * α ^ m) m) := by
    funext m
    by_cases hm : n < m
    · rw [Set.indicator_of_mem (by simpa using hm),
        Set.indicator_of_notMem (by simp only [Set.mem_Iic, not_le]; exact hm), add_zero]
    · rw [Set.indicator_of_notMem (by simpa using hm),
        Set.indicator_of_mem (by simp only [Set.mem_Iic]; omega), zero_add]
  have hsum0 : (∑' m : ℤ, (Set.Ioi n).indicator (fun m => c m * α ^ m) m)
      + (∑' m : ℤ, (Set.Iic n).indicator (fun m => c m * α ^ m) m) = 0 := by
    rw [← hUp.tsum_add hLo, ← hsplit]; exact hroot
  have hUeq : α ^ (n + 1) * wCoeff c α n
      = -(∑' m : ℤ, (Set.Iic n).indicator (fun m => c m * α ^ m) m) := by
    rw [alpha_wCoeff_eq_upper hα0]; exact eq_neg_of_add_eq_zero_left hsum0
  have hα1' : ‖α ^ (n + 1)‖ = 1 := by rw [norm_zpow, hα1, one_zpow]
  have hnorm : ‖wCoeff c α n‖
      = ‖∑' m : ℤ, (Set.Iic n).indicator (fun m => c m * α ^ m) m‖ := by
    calc ‖wCoeff c α n‖ = ‖α ^ (n + 1) * wCoeff c α n‖ := by rw [norm_mul, hα1', one_mul]
      _ = ‖∑' m : ℤ, (Set.Iic n).indicator (fun m => c m * α ^ m) m‖ := by rw [hUeq, norm_neg]
  rw [hnorm]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hb fun m => ?_
  by_cases hm : m ≤ n
  · rw [Set.indicator_of_mem (by simpa using hm), norm_mul, norm_zpow, hα1, one_zpow, mul_one]
    exact hbd m hm
  · rw [Set.indicator_of_notMem (by simp only [Set.mem_Iic]; omega), norm_zero]; exact hb

/-- **Summability of the Weierstrass quotient** at a root `α`. -/
theorem wCoeff_summable {c : ℤ → K} (hc : Summable c) {α : K} (hα1 : ‖α‖ = 1)
    (hroot : (∑' n : ℤ, c n * α ^ n) = 0) : Summable (wCoeff c α) := by
  have hα : ‖α‖ ≤ 1 := le_of_eq hα1
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Int.cofinite_eq, tendsto_sup]
  refine ⟨?_, ?_⟩
  · -- `n → -∞`
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨P, hP⟩ := eventually_atBot.mp ((tendsto_atBot_norm hc).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
    filter_upwards [eventually_le_atBot P] with n hn
    calc ‖wCoeff c α n‖
        ≤ ε / 2 := wCoeff_norm_le_below hc hα1 hroot n (by positivity)
          fun m hm => (Set.mem_Iio.mp (hP m (by omega))).le
      _ < ε := by linarith
  · -- `n → +∞`
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨P, hP⟩ := eventually_atTop.mp ((tendsto_atTop_norm hc).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
    filter_upwards [eventually_ge_atTop P] with n hn
    calc ‖wCoeff c α n‖
        ≤ ε / 2 := wCoeff_norm_le_above hα n (by positivity)
          fun m hm => (Set.mem_Iio.mp (hP m (by omega))).le
      _ < ε := by linarith

/-! ### The division identity -/

/-- **The Weierstrass division identity on the sphere.** If `α` is a root (`‖α‖ = 1`,
`∑ cₙ αⁿ = 0`), then `∑ cₙ vⁿ = (v − α) · ∑ gₙ vⁿ` on the unit sphere `‖v‖ = 1`. -/
theorem tsum_wCoeff_div {c : ℤ → K} (hc : Summable c) {α : K} (hα1 : ‖α‖ = 1)
    (hroot : (∑' n : ℤ, c n * α ^ n) = 0) {v : K} (hv : ‖v‖ = 1) :
    (∑' n : ℤ, c n * v ^ n) = (v - α) * ∑' n : ℤ, wCoeff c α n * v ^ n := by
  have hα : ‖α‖ ≤ 1 := le_of_eq hα1
  have hv0 : v ≠ 0 := by rw [← norm_pos_iff, hv]; norm_num
  have hg := wCoeff_summable hc hα1 hroot
  have hFsum := summable_mul_zpow hc hv
  have hGsum := summable_mul_zpow hg hv
  have e1 : (∑' n : ℤ, (c n + α * wCoeff c α n) * v ^ n)
      = (∑' n : ℤ, c n * v ^ n) + α * ∑' n : ℤ, wCoeff c α n * v ^ n := by
    rw [← tsum_mul_left, ← hFsum.tsum_add (hGsum.mul_left α)]
    exact tsum_congr fun n => by ring
  have e2 : (∑' n : ℤ, (c n + α * wCoeff c α n) * v ^ n)
      = ∑' n : ℤ, wCoeff c α (n - 1) * v ^ n :=
    tsum_congr fun n => by rw [wCoeff_rec' hc hα n]
  have e3 : (∑' n : ℤ, wCoeff c α (n - 1) * v ^ n)
      = v * ∑' n : ℤ, wCoeff c α n * v ^ n := by
    rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => wCoeff c α (n - 1) * v ^ n)]
    refine tsum_congr fun n => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [zpow_add₀ hv0, zpow_one]; ring
  have key : (∑' n : ℤ, c n * v ^ n) + α * ∑' n : ℤ, wCoeff c α n * v ^ n
      = v * ∑' n : ℤ, wCoeff c α n * v ^ n := by rw [← e1, e2, e3]
  rw [sub_mul, eq_sub_iff_add_eq]; exact key

/-! ### Finiteness of the zero set -/

/-- **Uniform strict bound off the maximal-index window.** If `lo`, `hi` bound the maximal-term
window and the coefficients are strictly smaller than `M = ‖c lo‖` outside `[lo, hi]`, there is a
single `C < M` bounding all of them there. -/
theorem exists_bound_window {c : ℤ → K} (hc : Summable c) {lo hi : ℤ} (hlo : c lo ≠ 0)
    (hbelow : ∀ n, n < lo → ‖c n‖ < ‖c lo‖) (habove : ∀ n, hi < n → ‖c n‖ < ‖c lo‖) :
    ∃ C, 0 ≤ C ∧ C < ‖c lo‖ ∧ (∀ m, m < lo → ‖c m‖ ≤ C) ∧ (∀ m, hi < m → ‖c m‖ ≤ C) := by
  classical
  have hMpos : 0 < ‖c lo‖ := norm_pos_iff.mpr hlo
  set d : ℤ → K := fun m => if m < lo ∨ hi < m then c m else 0 with hd
  have hdsum : Summable d :=
    Strassmann.summable_of_norm_le hc fun m => by
      rw [hd]; dsimp only; split_ifs <;> simp [norm_nonneg]
  have hdle : ∀ m, m < lo ∨ hi < m → ‖c m‖ < ‖c lo‖ := by
    rintro m (h | h)
    · exact hbelow m h
    · exact habove m h
  by_cases hz : ∀ m, d m = 0
  · refine ⟨0, le_refl 0, hMpos, ?_, ?_⟩
    · intro m hm
      have := hz m; rw [hd] at this; simp only [if_pos (Or.inl hm)] at this
      rw [this, norm_zero]
    · intro m hm
      have := hz m; rw [hd] at this; simp only [if_pos (Or.inr hm)] at this
      rw [this, norm_zero]
  · rw [not_forall] at hz
    obtain ⟨m₁, hm₁⟩ := hz
    obtain ⟨m₀, hm₀, hm₀max⟩ := hdsum.exists_max_norm hm₁
    have hm₀region : m₀ < lo ∨ hi < m₀ := by
      by_contra h
      rw [hd] at hm₀; simp only [if_neg h] at hm₀; exact hm₀ rfl
    have hcm₀ : d m₀ = c m₀ := by rw [hd]; simp only [if_pos hm₀region]
    have hClt : ‖c m₀‖ < ‖c lo‖ := hdle m₀ hm₀region
    refine ⟨‖d m₀‖, norm_nonneg _, by rw [hcm₀]; exact hClt, ?_, ?_⟩
    · intro m hm
      have hdm : d m = c m := by rw [hd]; simp only [if_pos (Or.inl hm)]
      rw [← hdm]; exact hm₀max m
    · intro m hm
      have hdm : d m = c m := by rw [hd]; simp only [if_pos (Or.inr hm)]
      rw [← hdm]; exact hm₀max m

/-- **Two-sided Strassmann, width-indexed form.** With `lo`, `hi` the smallest and largest indices
attaining the maximal coefficient norm `‖c lo‖`, and `hi = lo + W`, the series `∑ cₙ vⁿ` has
finitely many zeros on the unit sphere. Proved by strong induction on `W`. -/
theorem finite_zeros_isWidth (W : ℕ) : ∀ (c : ℤ → K), Summable c → ∀ (lo hi : ℤ),
    c lo ≠ 0 → (∀ n, ‖c n‖ ≤ ‖c lo‖) → ‖c hi‖ = ‖c lo‖ →
    (∀ n, n < lo → ‖c n‖ < ‖c lo‖) → (∀ n, hi < n → ‖c n‖ < ‖c lo‖) →
    hi = lo + W →
    {v : K | ‖v‖ = 1 ∧ (∑' n : ℤ, c n * v ^ n) = 0}.Finite := by
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro c hc lo hi hlo hmax hhiM hbelow habove hW
    have hnv : ∀ w : K, ‖w‖ = 1 → ∀ n : ℤ, ‖c n * w ^ n‖ = ‖c n‖ :=
      fun w hw n => by rw [norm_mul, norm_zpow, hw, one_zpow, mul_one]
    by_cases hroot : ∃ α, ‖α‖ = 1 ∧ (∑' n : ℤ, c n * α ^ n) = 0
    · obtain ⟨α, hα1, hαroot⟩ := hroot
      have hα : ‖α‖ ≤ 1 := le_of_eq hα1
      obtain _ | k := W
      · -- `W = 0`: `hi = lo`, so `lo` is the unique maximal index; strict domination ⇒ no zero.
        refine (Set.finite_empty).subset ?_
        rintro v ⟨hv, hzero⟩
        have hv0 : v ≠ 0 := by rw [← norm_pos_iff, hv]; norm_num
        refine absurd hzero (IsUltrametricDist.tsum_ne_zero_of_dominant (summable_mul_zpow hc hv)
          (i₀ := lo) (mul_ne_zero hlo (zpow_ne_zero lo hv0)) (fun n hn => ?_))
        rw [hnv v hv n, hnv v hv lo]
        rcases lt_or_gt_of_ne hn with h | h
        · exact hbelow n h
        · exact habove n (by omega)
      · -- `W = k + 1`: divide out a root and recurse on `g = wCoeff c α` (width `k`).
        obtain ⟨C, hC0, hCM, hCbelow, hCabove⟩ := exists_bound_window hc hlo hbelow habove
        have hgsum : Summable (wCoeff c α) := wCoeff_summable hc hα1 hαroot
        have hgleM : ∀ n, ‖wCoeff c α n‖ ≤ ‖c lo‖ :=
          fun n => wCoeff_norm_le_above hα n (norm_nonneg _) fun m _ => hmax m
        have hgabove : ∀ n, hi ≤ n → ‖wCoeff c α n‖ ≤ C :=
          fun n hn => wCoeff_norm_le_above hα n hC0 fun m hm => hCabove m (by omega)
        have hgbelow : ∀ n, n < lo → ‖wCoeff c α n‖ ≤ C :=
          fun n hn => wCoeff_norm_le_below hc hα1 hαroot n hC0 fun m hm => hCbelow m (by omega)
        -- `‖g (hi-1)‖ = M`, from the recursion at `hi`.
        have hghiM : ‖wCoeff c α (hi - 1)‖ = ‖c lo‖ := by
          have hgS : wCoeff c α (hi - 1) = c hi + α * wCoeff c α hi := (wCoeff_rec' hc hα hi).symm
          have hαgt : ‖α * wCoeff c α hi‖ < ‖c hi‖ := by
            rw [norm_mul, hα1, one_mul, hhiM]
            exact lt_of_le_of_lt (hgabove hi (le_refl _)) hCM
          rw [hgS, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hαgt.ne',
            max_eq_left hαgt.le, hhiM]
        -- `‖g lo‖ = M`, from the recursion at `lo`.
        have hgloM : ‖wCoeff c α lo‖ = ‖c lo‖ := by
          have hrec := wCoeff_rec' hc hα lo
          have hαgt : ‖wCoeff c α (lo - 1)‖ < ‖c lo‖ :=
            lt_of_le_of_lt (hgbelow (lo - 1) (by omega)) hCM
          have hval : α * wCoeff c α lo = wCoeff c α (lo - 1) + (- c lo) := by
            rw [← hrec]; ring
          have : ‖α * wCoeff c α lo‖ = ‖c lo‖ := by
            rw [hval, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
              (by rw [norm_neg]; exact ne_of_lt hαgt), norm_neg, max_eq_right hαgt.le]
          rwa [norm_mul, hα1, one_mul] at this
        have hglo_ne : wCoeff c α lo ≠ 0 := by
          rw [← norm_pos_iff, hgloM]; exact norm_pos_iff.mpr hlo
        have hgmax : ∀ n, ‖wCoeff c α n‖ ≤ ‖wCoeff c α lo‖ := by rw [hgloM]; exact hgleM
        have hgbelow' : ∀ n, n < lo → ‖wCoeff c α n‖ < ‖wCoeff c α lo‖ := by
          intro n hn; rw [hgloM]; exact lt_of_le_of_lt (hgbelow n hn) hCM
        have hgabove' : ∀ n, hi - 1 < n → ‖wCoeff c α n‖ < ‖wCoeff c α lo‖ := by
          intro n hn; rw [hgloM]; exact lt_of_le_of_lt (hgabove n (by omega)) hCM
        have hgW : hi - 1 = lo + k := by omega
        have hgfin := ih k (by omega) (wCoeff c α) hgsum lo (hi - 1) hglo_ne hgmax
          (by rw [hgloM]; exact hghiM) hgbelow' hgabove' hgW
        refine (hgfin.insert α).subset ?_
        rintro v ⟨hv, hzero⟩
        rw [tsum_wCoeff_div hc hα1 hαroot hv] at hzero
        rcases mul_eq_zero.mp hzero with h | h
        · rw [sub_eq_zero] at h
          exact Set.mem_insert_iff.mpr (Or.inl h)
        · exact Set.mem_insert_iff.mpr (Or.inr ⟨hv, h⟩)
    · -- no root on the sphere: the zero set is empty.
      refine (Set.finite_empty).subset ?_
      rintro v ⟨hv, hzero⟩
      exact absurd ⟨v, hv, hzero⟩ hroot

/-- **Strassmann's theorem on the unit sphere.** A nonzero summable coefficient family
`c : ℤ → K` over a complete nonarchimedean field has only finitely many zeros of
`v ↦ ∑' n, cₙ vⁿ` on the unit sphere `{v : K | ‖v‖ = 1}`. -/
theorem finite_zeros {c : ℤ → K} (hc : Summable c) (hc0 : c ≠ 0) :
    {v : K | ‖v‖ = 1 ∧ (∑' n : ℤ, c n * v ^ n) = 0}.Finite := by
  classical
  obtain ⟨i₁, hi₁⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc0
  obtain ⟨i₀, hi₀, hi₀max⟩ := hc.exists_max_norm hi₁
  have hpos : 0 < ‖c i₀‖ := norm_pos_iff.mpr hi₀
  have htend : Tendsto (fun n => ‖c n‖) cofinite (𝓝 0) := by
    simpa using hc.tendsto_cofinite_zero.norm
  have hfin : {n : ℤ | ‖c i₀‖ ≤ ‖c n‖}.Finite := by
    have hev := Filter.eventually_cofinite.mp (htend.eventually (Iio_mem_nhds hpos))
    exact hev.subset fun n hn => not_lt.mpr (by simpa using hn)
  have hne : hfin.toFinset.Nonempty :=
    ⟨i₀, by rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]⟩
  set lo := hfin.toFinset.min' hne with hlodef
  set hi := hfin.toFinset.max' hne with hhidef
  have hloS : ‖c i₀‖ ≤ ‖c lo‖ :=
    (Set.Finite.mem_toFinset hfin).mp (hfin.toFinset.min'_mem hne)
  have hhiS : ‖c i₀‖ ≤ ‖c hi‖ :=
    (Set.Finite.mem_toFinset hfin).mp (hfin.toFinset.max'_mem hne)
  have hloM : ‖c lo‖ = ‖c i₀‖ := le_antisymm (hi₀max lo) hloS
  have hhiM : ‖c hi‖ = ‖c lo‖ := by rw [hloM]; exact le_antisymm (hi₀max hi) hhiS
  have hlo_ne : c lo ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpos hloS)
  have hmax : ∀ n, ‖c n‖ ≤ ‖c lo‖ := fun n => by rw [hloM]; exact hi₀max n
  have hbelow : ∀ n, n < lo → ‖c n‖ < ‖c lo‖ := by
    intro n hn
    rw [hloM]
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : n ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hcon
    have : lo ≤ n := hfin.toFinset.min'_le n hmem
    omega
  have habove : ∀ n, hi < n → ‖c n‖ < ‖c lo‖ := by
    intro n hn
    rw [hloM]
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : n ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hcon
    have : n ≤ hi := hfin.toFinset.le_max' n hmem
    omega
  have hlohi : lo ≤ hi := hfin.toFinset.min'_le hi (hfin.toFinset.max'_mem hne)
  have hW : hi = lo + (hi - lo).toNat := by omega
  exact finite_zeros_isWidth (hi - lo).toNat c hc lo hi hlo_ne hmax hhiM hbelow habove hW

end TateCurvesTheta.StrassmannSphere

end TateAnalysisStrassmannSphere
