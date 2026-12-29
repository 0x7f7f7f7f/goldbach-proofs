import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateStrassmann
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateConvolution
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateDefect
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateEisenstein
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ThetaLaurent
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateParameter
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateDiscriminant

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TateCurve in the Goldbach archive (Apache-2.0).

section TateTateCurveTatePointOnCurve

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/TatePointOnCurve.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Tate point lies on the Tate curve: closing the Weierstrass identity

This file closes the Tate-parametrization Weierstrass identity unconditionally (away from
characteristics `2` and `3`): for a Tate parameter `q` over a complete nonarchimedean field
`K` with `(12 : K) ≠ 0` and every `u : Kˣ` off the `q`-orbit,
```
Y(u)² + X(u)·Y(u) = X(u)³ + a₄·X(u) + a₆,
```
i.e. the Tate point `(X(u), Y(u))` lies on `E_q` (Silverman, *Advanced Topics*, Ch. V,
Thm 3.1). This discharges the residual seam `DefectLaurentRepr` of
`TateCurve/TatePointMem.lean` (#116/#146/#170) and unblocks the Tate-parametrization
subtree.

## The assembly

`TateCurve/DefectVanishing.lean` reduced the vanishing of the Weierstrass defect at every
off-orbit point to two `u`-free **bracket identities** among the constant Eisenstein series.
Here these brackets are proved by combining:

* the `q`-expansions of `TateCurve/EisensteinSeries.lean`, which place every series on the
  common grid `∑'_N c_N·q^{N+1}` with per-`N` divisor-sum coefficients;
* the two classical convolution identities of `Arithmetic/DivisorConvolution.lean` — the
  **Besge identity** for `σ₁∗σ₁` and the weight-6 **`σ₁∗σ₃` evaluation** — applied
  coefficientwise. In series form these read
  `12·s₁² + 6·ρ = 5·s₃ + s₁` (`eisenstein_besge`) and
  `30·𝔪 + 240·s₁s₃ + s₁ = 10·s₃ + 21·s₅` (`eisenstein_sigma_one_three`), where
  `ρ = ∑ Nσ₁(N)qᴺ` and `𝔪 = ∑ Nσ₃(N)qᴺ` are the weighted Eisenstein series.

With the brackets in hand, `tateDefect_eq_zero` vanishes the defect **pointwise at every
off-orbit `u`** — uniformly, with no annulus restriction and no boundary-sphere case split —
so `DefectLaurentRepr` holds with the zero coefficient family (`defectLaurentRepr`), and the
Weierstrass identity `tatePoint_mem'` follows. As a corollary, Strassmann's theorem turns
the vanishing on a (nonempty) fundamental annulus into the coefficient-level Eisenstein
identity `defectAnnulusCoeff_eq_zero` (#169).

## The characteristic hypothesis

The hypothesis `(12 : K) ≠ 0` (characteristic not `2` or `3`) is genuine for this proof
route: the coefficient `a₆ = -(5s₃ + 7s₅)/12` involves division by `12`, and the
Eisenstein computation divides by `2` throughout.

## Main results

* `TateParameter.eisenstein_besge`, `TateParameter.eisenstein_sigma_one_three`: the two
  convolution identities in convergent-series form.
* `TateParameter.bracketA_eq_zero`, `TateParameter.bracketB_eq`: the two bracket
  identities consumed by the defect computation.
* `TateParameter.tateDefect_eq_zero`: the Weierstrass defect vanishes off the orbit.
* `TateParameter.defectLaurentRepr`: the residual seam `DefectLaurentRepr` holds.
* `TateParameter.tatePoint_mem'`: the unconditional Weierstrass identity.
* `TateParameter.defectAnnulusCoeff_eq_zero`: the coefficient-level identity, on a
  nonempty fundamental annulus.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* M. Besge, *Extrait d'une lettre de M. Besge à M. Liouville*, J. Math. Pures Appl. 7 (1862).
-/

open Filter Topology

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)

/-! ### Norm bounds for divisor-sum coefficients -/

section CoeffBounds

omit [CompleteSpace K] in
private lemma norm_add_le_one' {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma norm_mul_le_one' {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hb

omit [CompleteSpace K] in
private lemma norm_finset_sum_le_one {α : Type*} {s : Finset α} {f : α → K}
    (hf : ∀ a ∈ s, ‖f a‖ ≤ 1) : ‖∑ a ∈ s, f a‖ ≤ 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact norm_add_le_one' (hf a (Finset.mem_cons_self a s))
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

omit [CompleteSpace K] in
private lemma norm_divisor_pow_sum_le_one (k M : ℕ) :
    ‖∑ d ∈ M.divisors, (d : K) ^ k‖ ≤ 1 := by
  refine norm_finset_sum_le_one fun d _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K d)

omit [CompleteSpace K] in
private lemma norm_divisor_sum_le_one (M : ℕ) : ‖∑ d ∈ M.divisors, (d : K)‖ ≤ 1 :=
  norm_finset_sum_le_one fun d _ => IsUltrametricDist.norm_natCast_le_one K d

omit [IsUltrametricDist K] in
/-- Summability of a coefficient family dominated by `1` against the geometric grid. -/
private lemma summable_qexp {c : ℕ → K} (hc : ∀ N, ‖c N‖ ≤ 1) :
    Summable fun N : ℕ => c N * (t.q : K) ^ (N + 1) := by
  have hgeom : Summable fun N : ℕ => ‖(t.q : K)‖ ^ (N + 1) := by
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one).mul_right ‖(t.q : K)‖
  refine hgeom.of_norm_bounded fun N => ?_
  rw [norm_mul, norm_pow]
  calc ‖c N‖ * ‖(t.q : K)‖ ^ (N + 1) ≤ 1 * ‖(t.q : K)‖ ^ (N + 1) := by gcongr; exact hc N
    _ = ‖(t.q : K)‖ ^ (N + 1) := one_mul _

end CoeffBounds

/-! ### The two convolution identities in series form -/

section SeriesIdentities

/-- **Besge's identity in convergent-series form**: `12·s₁² + 6·ρ = 5·s₃ + s₁`, where
`ρ = t.rSum = ∑_N Nσ₁(N)qᴺ` is the weight-2 weighted Eisenstein series. Each `qᴺ`-slot is
the classical Besge evaluation of the `σ₁∗σ₁` convolution. -/
theorem eisenstein_besge :
    12 * t.eisenstein 1 ^ 2 + 6 * t.rSum = 5 * t.eisenstein 3 + t.eisenstein 1 := by
  rw [t.eisenstein_one_sq_eq_qexp, t.rSum_eq_qexp, t.eisenstein_eq_qexp 3, t.eisenstein_eq_qexp 1]
  have hA := t.summable_qexp (c := fun N => ∑ s ∈ Finset.Ico 1 (N + 1),
      (∑ d ∈ s.divisors, (d : K)) * ∑ d ∈ (N + 1 - s).divisors, (d : K))
    fun N => norm_finset_sum_le_one fun s _ =>
      norm_mul_le_one' (norm_divisor_sum_le_one s) (norm_divisor_sum_le_one (N + 1 - s))
  have hB := t.summable_qexp (c := fun N => ((N + 1 : ℕ) : K) * ∑ d ∈ (N + 1).divisors, (d : K))
    fun N => norm_mul_le_one' (IsUltrametricDist.norm_natCast_le_one K (N + 1))
      (norm_divisor_sum_le_one (N + 1))
  have hC := t.summable_qexp (c := fun N => ∑ d ∈ (N + 1).divisors, (d : K) ^ 3)
    fun N => norm_divisor_pow_sum_le_one 3 (N + 1)
  have hD := t.summable_qexp (c := fun N => ∑ d ∈ (N + 1).divisors, (d : K) ^ 1)
    fun N => norm_divisor_pow_sum_le_one 1 (N + 1)
  rw [← tsum_mul_left (a := (12 : K)), ← tsum_mul_left (a := (6 : K)),
    ← tsum_mul_left (a := (5 : K)),
    ← Summable.tsum_add (hA.mul_left 12) (hB.mul_left 6),
    ← Summable.tsum_add (hC.mul_left 5) hD]
  refine tsum_congr fun N => ?_
  have hZ := besge_identity (N + 1) (Nat.succ_pos N)
  simp only [sigmaZ, pow_one] at hZ
  simp only [pow_one]
  have hzid : 12 * ∑ s ∈ Finset.Ico 1 (N + 1),
        (∑ d ∈ s.divisors, (d : ℤ)) * ∑ d ∈ (N + 1 - s).divisors, (d : ℤ)
      + 6 * (((N + 1 : ℕ) : ℤ) * ∑ d ∈ (N + 1).divisors, (d : ℤ))
      = 5 * (∑ d ∈ (N + 1).divisors, (d : ℤ) ^ 3) + ∑ d ∈ (N + 1).divisors, (d : ℤ) := by
    linear_combination hZ
  have hcast : 12 * (∑ s ∈ Finset.Ico 1 (N + 1),
        (∑ d ∈ s.divisors, (d : K)) * ∑ d ∈ (N + 1 - s).divisors, (d : K))
      + 6 * (((N + 1 : ℕ) : K) * ∑ d ∈ (N + 1).divisors, (d : K))
      = 5 * (∑ d ∈ (N + 1).divisors, (d : K) ^ 3) + ∑ d ∈ (N + 1).divisors, (d : K) := by
    have h := congrArg (fun z : ℤ => (z : K)) hzid
    push_cast at h ⊢
    linear_combination h
  linear_combination (t.q : K) ^ (N + 1) * hcast

/-- **The `σ₁∗σ₃` evaluation in convergent-series form**:
`30·𝔪 + 240·s₁s₃ + s₁ = 10·s₃ + 21·s₅`, where `𝔪 = t.psiSum = ∑_N Nσ₃(N)qᴺ`. -/
theorem eisenstein_sigma_one_three :
    30 * t.psiSum + 240 * (t.eisenstein 1 * t.eisenstein 3) + t.eisenstein 1
      = 10 * t.eisenstein 3 + 21 * t.eisenstein 5 := by
  rw [t.eisenstein_one_mul_three_eq_qexp, t.psiSum_eq_qexp, t.eisenstein_eq_qexp 3,
    t.eisenstein_eq_qexp 5, t.eisenstein_eq_qexp 1]
  have hA := t.summable_qexp (c := fun N => ((N + 1 : ℕ) : K)
      * ∑ d ∈ (N + 1).divisors, (d : K) ^ 3)
    fun N => norm_mul_le_one' (IsUltrametricDist.norm_natCast_le_one K (N + 1))
      (norm_divisor_pow_sum_le_one 3 (N + 1))
  have hB := t.summable_qexp (c := fun N => ∑ s ∈ Finset.Ico 1 (N + 1),
      (∑ d ∈ s.divisors, (d : K)) * ∑ d ∈ (N + 1 - s).divisors, (d : K) ^ 3)
    fun N => norm_finset_sum_le_one fun s _ =>
      norm_mul_le_one' (norm_divisor_sum_le_one s) (norm_divisor_pow_sum_le_one 3 (N + 1 - s))
  have hC := t.summable_qexp (c := fun N => ∑ d ∈ (N + 1).divisors, (d : K) ^ 1)
    fun N => norm_divisor_pow_sum_le_one 1 (N + 1)
  have hD := t.summable_qexp (c := fun N => ∑ d ∈ (N + 1).divisors, (d : K) ^ 3)
    fun N => norm_divisor_pow_sum_le_one 3 (N + 1)
  have hE := t.summable_qexp (c := fun N => ∑ d ∈ (N + 1).divisors, (d : K) ^ 5)
    fun N => norm_divisor_pow_sum_le_one 5 (N + 1)
  rw [← tsum_mul_left (a := (30 : K)), ← tsum_mul_left (a := (240 : K)),
    ← tsum_mul_left (a := (10 : K)), ← tsum_mul_left (a := (21 : K)),
    ← Summable.tsum_add (hA.mul_left 30) (hB.mul_left 240),
    ← Summable.tsum_add ((hA.mul_left 30).add (hB.mul_left 240)) hC,
    ← Summable.tsum_add (hD.mul_left 10) (hE.mul_left 21)]
  refine tsum_congr fun N => ?_
  have hZ := sigma_one_three_conv (N + 1) (Nat.succ_pos N)
  simp only [sigmaZ, pow_one] at hZ
  simp only [pow_one]
  have hzid : 30 * (((N + 1 : ℕ) : ℤ) * ∑ d ∈ (N + 1).divisors, (d : ℤ) ^ 3)
      + 240 * (∑ s ∈ Finset.Ico 1 (N + 1),
          (∑ d ∈ s.divisors, (d : ℤ)) * ∑ d ∈ (N + 1 - s).divisors, (d : ℤ) ^ 3)
      + ∑ d ∈ (N + 1).divisors, (d : ℤ)
      = 10 * (∑ d ∈ (N + 1).divisors, (d : ℤ) ^ 3)
        + 21 * ∑ d ∈ (N + 1).divisors, (d : ℤ) ^ 5 := by
    linear_combination hZ
  have hcast : 30 * (((N + 1 : ℕ) : K) * ∑ d ∈ (N + 1).divisors, (d : K) ^ 3)
      + 240 * (∑ s ∈ Finset.Ico 1 (N + 1),
          (∑ d ∈ s.divisors, (d : K)) * ∑ d ∈ (N + 1 - s).divisors, (d : K) ^ 3)
      + ∑ d ∈ (N + 1).divisors, (d : K)
      = 10 * (∑ d ∈ (N + 1).divisors, (d : K) ^ 3)
        + 21 * ∑ d ∈ (N + 1).divisors, (d : K) ^ 5 := by
    have h := congrArg (fun z : ℤ => (z : K)) hzid
    push_cast at h ⊢
    linear_combination h
  linear_combination (t.q : K) ^ (N + 1) * hcast

end SeriesIdentities

/-! ### Identification of the folded constant series and the brackets -/

section Brackets

/-- The unweighted `p`-series is `s₁`: the divisor-swap symmetry of the double series. -/
lemma pSum_eq_eisenstein_one : t.pSum = t.eisenstein 1 := by
  rw [t.pSum_eq_qexp, t.eisenstein_eq_qexp 1]
  exact tsum_congr fun N => by simp only [pow_one]

/-- The unweighted `φ`-series is `s₃`. -/
lemma phiSum_eq_eisenstein_three : t.phiSum = t.eisenstein 3 := by
  rw [t.phiSum_eq_qexp, t.eisenstein_eq_qexp 3]

/-- The squared-`p` series evaluates to `(s₃ - s₁)/6`, in division-free form. -/
lemma pSqSum_six_eq : 6 * t.pSqSum = t.eisenstein 3 - t.eisenstein 1 := by
  rw [t.pSqSum_mul_six_eq_qexp, t.eisenstein_eq_qexp 3, t.eisenstein_eq_qexp 1]
  have hC := t.summable_qexp (c := fun N => ∑ d ∈ (N + 1).divisors, (d : K) ^ 3)
    fun N => norm_divisor_pow_sum_le_one 3 (N + 1)
  have hD := t.summable_qexp (c := fun N => ∑ d ∈ (N + 1).divisors, (d : K) ^ 1)
    fun N => norm_divisor_pow_sum_le_one 1 (N + 1)
  rw [← Summable.tsum_sub hC hD]
  refine tsum_congr fun N => ?_
  simp only [pow_one, Finset.sum_sub_distrib]
  ring

/-- The weighted `p·r`-series evaluates to `(𝔪 - ρ)/12`, in division-free form. -/
lemma prSum_twelve_eq : 12 * t.prSum = t.psiSum - t.rSum := by
  rw [t.prSum_mul_twelve_eq_qexp, t.psiSum_eq_qexp, t.rSum_eq_qexp]
  have hA := t.summable_qexp (c := fun N => ((N + 1 : ℕ) : K)
      * ∑ d ∈ (N + 1).divisors, (d : K) ^ 3)
    fun N => norm_mul_le_one' (IsUltrametricDist.norm_natCast_le_one K (N + 1))
      (norm_divisor_pow_sum_le_one 3 (N + 1))
  have hB := t.summable_qexp (c := fun N => ((N + 1 : ℕ) : K)
      * ∑ d ∈ (N + 1).divisors, (d : K))
    fun N => norm_mul_le_one' (IsUltrametricDist.norm_natCast_le_one K (N + 1))
      (norm_divisor_sum_le_one (N + 1))
  rw [← Summable.tsum_sub hA hB]
  refine tsum_congr fun N => ?_
  simp only [Finset.sum_sub_distrib]
  ring

/-- **The weight-4 bracket identity**: the coefficient of `S` in the Eisenstein assembly of
the Weierstrass defect vanishes. Equivalent to Besge's identity together with
`a₄ = -5s₃`. -/
theorem bracketA_eq_zero (h3 : (3 : K) ≠ 0) :
    12 * t.phiSum + 8 * t.pSqSum + 8 * t.rSum + 16 * t.eisenstein 1 ^ 2 + 4 * t.a₄ = 0 := by
  apply mul_left_cancel₀ h3
  rw [mul_zero]
  linear_combination 36 * t.phiSum_eq_eisenstein_three + 4 * t.pSqSum_six_eq
    + 4 * t.eisenstein_besge + 12 * t.a₄_def

/-- **The weight-6 bracket identity**: the constant term of the Eisenstein assembly of the
Weierstrass defect vanishes. Equivalent to the `σ₁∗σ₃` convolution evaluation together with
Besge's identity and `a₆ = -(5s₃ + 7s₅)/12`. -/
theorem bracketB_eq (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0) :
    2 * t.psiSum + 16 * t.prSum + 2 * t.rSum + 4 * t.eisenstein 1 ^ 2 + 4 * t.a₆
      = 16 * t.eisenstein 1 * t.rSum + 32 * t.eisenstein 1 ^ 3
        + 8 * t.a₄ * t.eisenstein 1 := by
  have h9 : (9 : K) ≠ 0 := by
    have h := mul_ne_zero h3 h3
    rwa [show (3 : K) * 3 = 9 by norm_num] at h
  have ha6 : 12 * t.a₆ = -(5 * t.eisenstein 3 + 7 * t.eisenstein 5) := by
    rw [t.a₆_def]
    field_simp
  apply mul_left_cancel₀ h9
  linear_combination 12 * t.prSum_twelve_eq + 3 * ha6
    + (-72 * t.eisenstein 1) * t.a₄_def
    + (1 - 24 * t.eisenstein 1) * t.eisenstein_besge + t.eisenstein_sigma_one_three

end Brackets

/-! ### The Weierstrass identity, unconditionally -/

section Closure

variable {u : Kˣ}

/-- **Vanishing of the Weierstrass defect** at every point off the `q`-orbit, over any
complete nonarchimedean field of characteristic prime to `12`. This is the analytic heart
of Silverman, *Advanced Topics*, Thm V.3.1, proved by the elementary Eisenstein
computation — uniformly in `u`, with no annulus or value-group restriction. -/
theorem tateDefect_eq_zero (h12 : (12 : K) ≠ 0)
    (hu : ∀ n : ℤ, (t.q : K) ^ n * (u : K) ≠ 1) : t.tateDefect u = 0 := by
  have h2 : (2 : K) ≠ 0 := fun h => h12 (by rw [show (12 : K) = 2 * 6 by norm_num, h, zero_mul])
  have h3 : (3 : K) ≠ 0 := fun h => h12 (by rw [show (12 : K) = 3 * 4 by norm_num, h, zero_mul])
  have h4 : (4 : K) ≠ 0 := by
    have h := mul_ne_zero h2 h2
    rwa [show (2 : K) * 2 = 4 by norm_num] at h
  exact t.tateDefect_eq_zero_of_brackets h2 h4 hu t.pSum_eq_eisenstein_one
    (t.bracketA_eq_zero h3) (t.bracketB_eq h3 h12)

/-- **The residual analytic seam `DefectLaurentRepr` holds** (with the zero coefficient
family): the defect is represented off the orbit by the identically-zero `q`-invariant
Laurent series. This discharges the seam of `TateCurve/TatePointMem.lean` (#146/#170). -/
theorem defectLaurentRepr (h12 : (12 : K) ≠ 0) : t.DefectLaurentRepr := by
  refine ⟨fun _ => 0, fun u => ?_, fun u hu => ?_, fun u => ?_⟩
  · exact summable_zero.congr fun n => (zero_mul _).symm
  · rw [t.tateDefect_eq_zero h12 hu]
    simp
  · simp

/-- **The Tate parametrization Weierstrass identity, unconditionally**: for every `u` off
the `q`-orbit the Tate point `(X(u), Y(u))` lies on the Tate curve `E_q`,
`Y(u)² + X(u)·Y(u) = X(u)³ + a₄·X(u) + a₆` (Silverman, *Advanced Topics*, Thm V.3.1).
This supersedes the conditional `tatePoint_mem`, whose `LaurentCoeffUnique` and
`DefectLaurentRepr` inputs are now both theorems. -/
theorem tatePoint_mem' (h12 : (12 : K) ≠ 0)
    (hu : ∀ n : ℤ, (t.q : K) ^ n * (u : K) ≠ 1) :
    t.tateCurve.toAffine.Equation (t.X u) (t.Y u) :=
  (t.tatePoint_equation_iff u).mpr (t.tateDefect_eq_zero h12 hu)

/-- **The Eisenstein pole-cancellation identity at the coefficient level** (#169): on a
field whose fundamental annulus `1 < ‖u‖ < ‖q‖⁻¹` is nonempty, every coefficient of the
annulus Laurent development of the Weierstrass defect vanishes. The defect vanishes
identically on the annulus (`tateDefect_eq_zero`), so by Strassmann's theorem — applied on
the sphere `‖·‖ = ‖u‖` through the rescaled family `ℓ ↦ defectAnnulusCoeff ℓ · uˡ`, which
kills the infinitely many norm-one witnesses `1 + qᵏ⁺¹` — the coefficients themselves are
zero. (For discretely-valued `K` with `‖Kˣ‖ = ‖q‖ᶻ` the annulus is empty and this
statement requires a base-change argument instead; the parametrization itself needs only
`tateDefect_eq_zero`, which is unconditional.) -/
theorem defectAnnulusCoeff_eq_zero (h12 : (12 : K) ≠ 0) {u : Kˣ}
    (h1 : 1 < ‖(u : K)‖) (h2 : ‖(t.q : K)‖ * ‖(u : K)‖ < 1) (ℓ : ℤ) :
    t.defectAnnulusCoeff ℓ = 0 := by
  classical
  -- every point of the annulus sphere `‖u·x‖ = ‖u‖`, `‖x‖ = 1`, is off the orbit
  have hoff : ∀ x : Kˣ, ‖(x : K)‖ = 1 →
      ∀ n : ℤ, (t.q : K) ^ n * ((u * x : Kˣ) : K) ≠ 1 := by
    intro x hx n hcontra
    have hnorm : ‖(t.q : K)‖ ^ n * ‖(u : K)‖ = 1 := by
      have h := congrArg norm hcontra
      rwa [norm_mul, norm_zpow, Units.val_mul, norm_mul, hx, mul_one, norm_one] at h
    have hsplit : n ≤ 0 ∨ 0 < n := by omega
    rcases hsplit with hn | hn
    · -- `‖q‖ⁿ ≥ 1` for `n ≤ 0`, so `‖q‖ⁿ‖u‖ > 1`
      have hq1 : (1 : ℝ) ≤ ‖(t.q : K)‖ ^ n := by
        have hpow : ‖(t.q : K)‖ ^ (-n).toNat ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) t.norm_lt_one.le
        have hzpow : ‖(t.q : K)‖ ^ n = (‖(t.q : K)‖ ^ (-n).toNat)⁻¹ := by
          rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
        rw [hzpow]
        exact one_le_inv₀ (pow_pos t.norm_q_pos _) |>.mpr hpow
      have : (1 : ℝ) < ‖(t.q : K)‖ ^ n * ‖(u : K)‖ :=
        lt_of_lt_of_le (by simpa using h1)
          (by nlinarith [norm_nonneg (u : K)])
      rw [hnorm] at this
      exact lt_irrefl 1 this
    · -- `‖q‖ⁿ ≤ ‖q‖` for `n ≥ 1`, so `‖q‖ⁿ‖u‖ < 1`
      have hqn : ‖(t.q : K)‖ ^ n ≤ ‖(t.q : K)‖ := by
        have hzpow : ‖(t.q : K)‖ ^ n = ‖(t.q : K)‖ ^ n.toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hzpow]
        calc ‖(t.q : K)‖ ^ n.toNat ≤ ‖(t.q : K)‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le
                (show 1 ≤ n.toNat by omega)
          _ = ‖(t.q : K)‖ := pow_one _
      have hlt : ‖(t.q : K)‖ ^ n * ‖(u : K)‖ < 1 :=
        lt_of_le_of_lt (by nlinarith [norm_nonneg (u : K), t.norm_q_pos]) h2
      rw [hnorm] at hlt
      exact lt_irrefl 1 hlt
  -- the rescaled coefficient family vanishes on the whole unit sphere
  have hzero : ∀ x : Kˣ, ‖(x : K)‖ = 1 →
      HasSum (fun n : ℤ => (t.defectAnnulusCoeff n * (u : K) ^ n) * (x : K) ^ n) 0 := by
    intro x hx
    have hnorm1 : 1 < ‖((u * x : Kˣ) : K)‖ := by
      rwa [Units.val_mul, norm_mul, hx, mul_one]
    have hnorm2 : ‖(t.q : K)‖ * ‖((u * x : Kˣ) : K)‖ < 1 := by
      rwa [Units.val_mul, norm_mul, hx, mul_one]
    have hsum := t.tateDefect_hasSum_laurent (u * x) hnorm1 hnorm2
    rw [t.tateDefect_eq_zero h12 (hoff x hx)] at hsum
    have hfe : (fun n : ℤ => t.defectAnnulusCoeff n * ((u * x : Kˣ) : K) ^ n)
        = fun n : ℤ => (t.defectAnnulusCoeff n * (u : K) ^ n) * (x : K) ^ n := by
      funext n
      rw [Units.val_mul, mul_zpow]
      ring
    exact hfe ▸ hsum
  -- Strassmann on the unit sphere: infinitely many zeros force zero coefficients
  set c' : ℤ → K := fun n => t.defectAnnulusCoeff n * (u : K) ^ n with hc'
  have hc'sum : Summable c' := by
    have h := (hzero 1 (by simp)).summable
    refine h.congr fun n => ?_
    simp [hc']
  by_cases hne : c' = 0
  · have h := congrFun hne ℓ
    simp only [hc', Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right (zpow_ne_zero ℓ u.ne_zero)
  · exfalso
    have hfin := StrassmannSphere.finite_zeros hc'sum hne
    have hmem : ∀ k : ℕ, ((t.sphereWitness k : Kˣ) : K) ∈
        {v : K | ‖v‖ = 1 ∧ (∑' n : ℤ, c' n * v ^ n) = 0} := by
      intro k
      have hwnorm : ‖((t.sphereWitness k : Kˣ) : K)‖ = 1 := by
        rw [t.sphereWitness_val k]
        exact t.norm_one_add_qpow k
      exact ⟨hwnorm, (hzero (t.sphereWitness k) hwnorm).tsum_eq⟩
    have hinj : Function.Injective (fun k : ℕ => ((t.sphereWitness k : Kˣ) : K)) :=
      fun a b hab => t.sphereWitness_injective (Units.ext hab)
    exact Set.infinite_of_injective_forall_mem hinj hmem hfin

end Closure

end TateParameter

end TateCurvesTheta

end
end TateTateCurveTatePointOnCurve

section TateTateCurveDefectCoeffBaseChange

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/DefectCoeffBaseChange.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Eisenstein pole-cancellation identity, unconditionally (quadratic base change)

Over a complete nonarchimedean field `K`, the coefficient-level Eisenstein identity
`TateParameter.defectAnnulusCoeff_eq_zero` (`TateCurve/TatePointOnCurve.lean`, #169) was proved
under the hypothesis that the fundamental annulus `1 < ‖u‖ < ‖q‖⁻¹` of `K` is **nonempty** — a
genuine restriction: for `K = ℚₚ` with `q` a uniformizer the value group is `‖q‖^ℤ` and the
annulus is empty. This file removes that hypothesis.

## The mechanism

The coefficients `defectAnnulusCoeff` are `q`-power series identities, so they are insensitive
to isometric base change. We adjoin a square root `π` of `q`:

* if `q` is already a square in `K`, the annulus of `K` itself is nonempty (`‖s⁻¹‖ = ‖q‖^{-1/2}`
  lies in it) and the existing theorem applies directly;
* otherwise `X² − q` is irreducible (`X_pow_sub_C_irreducible_of_prime`), and
  `L := AdjoinRoot (X² − q)` is a quadratic field extension. The **spectral norm**
  (Bosch–Güntzer–Remmert, via `Mathlib.Analysis.Normed.Unbundled.SpectralNorm`) makes `L` a
  complete ultrametric normed field with `‖algebraMap K L x‖ = ‖x‖`, so `q` is again a Tate
  parameter over `L` (`TateParameter.baseChange`) and `‖π‖² = ‖π²‖ = ‖q‖` puts `π⁻¹` inside the
  fundamental annulus of `L`.

The coefficient transfer `algebraMap K L (defectAnnulusCoeff ℓ) = defectAnnulusCoeff_L ℓ` is
proved for an **abstract** complete ultrametric normed-algebra extension `L / K`: the algebra
map is an isometry (`norm_algebraMap'`), hence maps each of the defining convergent series
(Eisenstein series, Laurent-coefficient convolutions) termwise onto its `L`-counterpart. The
required summability of the convolutions over `K` follows from the uniform geometric bounds
`‖XLaurentCoeff m‖, ‖YLaurentCoeff m‖ ≤ ‖q‖^{m⁺}` proved here. Vanishing over `L` then pulls
back along the injective algebra map.

## Main results

* `TateParameter.norm_XLaurentCoeff_le` / `TateParameter.norm_YLaurentCoeff_le`: uniform
  geometric bounds on the coordinate Laurent coefficients.
* `TateParameter.summable_laurentConvolution_of_norm_le`: convolutions of geometrically bounded
  coefficient families are unconditionally summable.
* `TateParameter.algebraMap_defectAnnulusCoeff`: the annulus defect coefficients commute with an
  isometric complete extension.
* `TateParameter.defectAnnulusCoeff_eq_zero'`: **the Eisenstein pole-cancellation identity**
  (#169), with no annulus-nonemptiness hypothesis.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* S. Bosch, U. Güntzer, R. Remmert, *Non-Archimedean Analysis*, §3.2 (the norm extension
  theorem used through `Mathlib.Analysis.Normed.Unbundled.SpectralNorm`).
* J. Tate, *A review of non-Archimedean elliptic functions*.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)

/-! ### Geometric bounds on the coordinate Laurent coefficients -/

omit [CompleteSpace K] in
/-- The Eisenstein series `sₖ(q)` has norm at most `1`: each summand has norm
`‖(m : K)‖ᵏ·‖q‖ᵐ ≤ 1` and the ultrametric `tsum` bound applies. -/
lemma norm_eisenstein_le_one (k : ℕ) : ‖t.eisenstein k‖ ≤ 1 := by
  rw [eisenstein]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, t.norm_one_sub_qpow n, div_one]
  calc ‖((n + 1 : ℕ) : K)‖ ^ k * ‖(t.q : K)‖ ^ (n + 1)
      ≤ 1 ^ k * 1 ^ (n + 1) := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one K (n + 1)
        · exact t.norm_lt_one.le
    _ = 1 := by rw [one_pow, one_pow, one_mul]

omit [CompleteSpace K] in
/-- **Uniform geometric bound on the `X`-coefficients**: `‖XLaurentCoeff m‖ ≤ ‖q‖^{m⁺}` (with
`m⁺ = max m 0`); in particular all coefficients have norm at most `1`, and the positive-degree
coefficients decay geometrically. -/
lemma norm_XLaurentCoeff_le (m : ℤ) : ‖t.XLaurentCoeff m‖ ≤ ‖(t.q : K)‖ ^ m.toNat := by
  rcases lt_trichotomy 0 m with hm | hm | hm
  · rw [t.XLaurentCoeff_of_pos hm, norm_div, norm_mul, norm_pow]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m.toNat = n + 1 := ⟨m.toNat - 1, by omega⟩
    rw [hn, t.norm_one_sub_qpow n, div_one]
    calc ‖((n + 1 : ℕ) : K)‖ * ‖(t.q : K)‖ ^ (n + 1)
        ≤ 1 * ‖(t.q : K)‖ ^ (n + 1) := by
          gcongr
          exact IsUltrametricDist.norm_natCast_le_one K (n + 1)
      _ = ‖(t.q : K)‖ ^ (n + 1) := one_mul _
  · rw [← hm, t.XLaurentCoeff_zero, Int.toNat_zero, pow_zero, norm_mul]
    have h2 : ‖(-2 : K)‖ ≤ 1 := by
      rw [norm_neg]
      simpa using IsUltrametricDist.norm_natCast_le_one K 2
    exact mul_le_one₀ h2 (norm_nonneg _) (t.norm_eisenstein_le_one 1)
  · rw [t.XLaurentCoeff_of_neg hm, norm_div]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (-m).toNat = n + 1 := ⟨(-m).toNat - 1, by omega⟩
    rw [hn, t.norm_one_sub_qpow n, div_one, (by omega : m.toNat = 0), pow_zero]
    exact IsUltrametricDist.norm_natCast_le_one K _

omit [CompleteSpace K] in
/-- All `X`-coefficients have norm at most `1`. -/
lemma norm_XLaurentCoeff_le_one (m : ℤ) : ‖t.XLaurentCoeff m‖ ≤ 1 :=
  (t.norm_XLaurentCoeff_le m).trans (pow_le_one₀ (norm_nonneg _) t.norm_lt_one.le)

omit [CompleteSpace K] in
/-- **Uniform geometric bound on the `Y`-coefficients**: `‖YLaurentCoeff m‖ ≤ ‖q‖^{m⁺}`. -/
lemma norm_YLaurentCoeff_le (m : ℤ) : ‖t.YLaurentCoeff m‖ ≤ ‖(t.q : K)‖ ^ m.toNat := by
  rcases lt_trichotomy 0 m with hm | hm | hm
  · rw [t.YLaurentCoeff_of_pos hm, norm_div, norm_mul, norm_pow]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m.toNat = n + 1 := ⟨m.toNat - 1, by omega⟩
    rw [hn, t.norm_one_sub_qpow n, div_one]
    calc ‖(((n + 1).choose 2 : ℕ) : K)‖ * ‖(t.q : K)‖ ^ (n + 1)
        ≤ 1 * ‖(t.q : K)‖ ^ (n + 1) := by
          gcongr
          exact IsUltrametricDist.norm_natCast_le_one K _
      _ = ‖(t.q : K)‖ ^ (n + 1) := one_mul _
  · rw [← hm, t.YLaurentCoeff_zero, Int.toNat_zero, pow_zero]
    exact t.norm_eisenstein_le_one 1
  · rw [t.YLaurentCoeff_of_neg hm, norm_div, norm_neg]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (-m).toNat = n + 1 := ⟨(-m).toNat - 1, by omega⟩
    rw [hn, t.norm_one_sub_qpow n, div_one, (by omega : m.toNat = 0), pow_zero]
    exact IsUltrametricDist.norm_natCast_le_one K _

omit [CompleteSpace K] in
/-- All `Y`-coefficients have norm at most `1`. -/
lemma norm_YLaurentCoeff_le_one (m : ℤ) : ‖t.YLaurentCoeff m‖ ≤ 1 :=
  (t.norm_YLaurentCoeff_le m).trans (pow_le_one₀ (norm_nonneg _) t.norm_lt_one.le)

omit [CompleteSpace K] in
/-- The inner `X²`-convolution inherits the geometric bound `‖·‖ ≤ ‖q‖^{j⁺}`: each summand is
bounded by `‖q‖^{(j−k)⁺ + k⁺} ≤ ‖q‖^{j⁺}` and the ultrametric `tsum` bound applies. -/
lemma norm_tsum_XLaurentCoeff_mul_le (j : ℤ) :
    ‖∑' k : ℤ, t.XLaurentCoeff (j - k) * t.XLaurentCoeff k‖ ≤ ‖(t.q : K)‖ ^ j.toNat := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
  rw [norm_mul]
  calc ‖t.XLaurentCoeff (j - k)‖ * ‖t.XLaurentCoeff k‖
      ≤ ‖(t.q : K)‖ ^ (j - k).toNat * ‖(t.q : K)‖ ^ k.toNat := by
        gcongr
        · exact t.norm_XLaurentCoeff_le (j - k)
        · exact t.norm_XLaurentCoeff_le k
    _ = ‖(t.q : K)‖ ^ ((j - k).toNat + k.toNat) := (pow_add _ _ _).symm
    _ ≤ ‖(t.q : K)‖ ^ j.toNat :=
        pow_le_pow_of_le_one (norm_nonneg _) t.norm_lt_one.le (by omega)

/-! ### Unconditional summability of the coefficient convolutions -/

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The shifted geometric majorant `n ↦ ‖q‖^{(c + n)⁺}` is summable over `ℕ`. -/
private lemma summable_qpow_shift (c : ℤ) :
    Summable fun n : ℕ => ‖(t.q : K)‖ ^ (c + (n : ℤ)).toNat := by
  refine (summable_nat_add_iff (-c).toNat).mp ?_
  have hfun : (fun n : ℕ => ‖(t.q : K)‖ ^ (c + ((n + (-c).toNat : ℕ) : ℤ)).toNat)
      = fun n : ℕ => ‖(t.q : K)‖ ^ (c + ((-c).toNat : ℤ)).toNat * ‖(t.q : K)‖ ^ n := by
    funext n
    rw [← pow_add]
    congr 1
    omega
  rw [hfun]
  exact (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one).mul_left _

/-- **Unconditional summability of coefficient convolutions.** If two coefficient families
satisfy the geometric bound `‖A m‖, ‖B m‖ ≤ ‖q‖^{m⁺}`, their convolution family
`m ↦ A (ℓ − m) · B m` is summable: it decays like `‖q‖^m` as `m → ∞` and like `‖q‖^{ℓ−m}` as
`m → −∞`. This is the coefficient-level input for transporting `defectAnnulusCoeff` along an
isometric base change. -/
lemma summable_laurentConvolution_of_norm_le {A B : ℤ → K} (ℓ : ℤ)
    (hA : ∀ m, ‖A m‖ ≤ ‖(t.q : K)‖ ^ m.toNat) (hB : ∀ m, ‖B m‖ ≤ ‖(t.q : K)‖ ^ m.toNat) :
    Summable fun m : ℤ => A (ℓ - m) * B m := by
  have hq1 : ∀ m : ℤ, ‖(t.q : K)‖ ^ m.toNat ≤ 1 := fun m =>
    pow_le_one₀ (norm_nonneg _) t.norm_lt_one.le
  have h₁ : Summable fun n : ℕ => A (ℓ - (n : ℤ)) * B (n : ℤ) := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one).of_norm_bounded
      fun n => ?_
    rw [norm_mul]
    calc ‖A (ℓ - (n : ℤ))‖ * ‖B (n : ℤ)‖
        ≤ 1 * ‖(t.q : K)‖ ^ ((n : ℤ)).toNat :=
          mul_le_mul ((hA _).trans (hq1 _)) (hB _) (norm_nonneg _) zero_le_one
      _ = ‖(t.q : K)‖ ^ n := by rw [one_mul, Int.toNat_natCast]
  have h₂ : Summable fun n : ℕ => A (ℓ - -((n : ℤ) + 1)) * B (-((n : ℤ) + 1)) := by
    refine (t.summable_qpow_shift (ℓ + 1)).of_norm_bounded fun n => ?_
    rw [norm_mul]
    calc ‖A (ℓ - -((n : ℤ) + 1))‖ * ‖B (-((n : ℤ) + 1))‖
        ≤ ‖(t.q : K)‖ ^ (ℓ - -((n : ℤ) + 1)).toNat * 1 :=
          mul_le_mul (hA _) ((hB _).trans (hq1 _)) (norm_nonneg _) (by positivity)
      _ = ‖(t.q : K)‖ ^ (ℓ + 1 + (n : ℤ)).toNat := by
          rw [mul_one]
          congr 1
          omega
  exact Summable.of_nat_of_neg_add_one h₁ h₂

/-! ### Transfer of the coefficients along an isometric complete extension

Throughout this section `L / K` is an abstract complete ultrametric normed-algebra extension;
`NormedAlgebra K L` over the normed field `L` provides exactly the isometry
`‖algebraMap K L x‖ = ‖x‖` (`norm_algebraMap'`). -/

section Transfer

variable (L : Type*) [NormedField L] [NormedAlgebra K L]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The algebra map of an isometric extension maps convergent sums to convergent sums. -/
private lemma algebraMap_tsum {ι : Type*} {f : ι → K} (hf : Summable f) :
    algebraMap K L (∑' i : ι, f i) = ∑' i : ι, algebraMap K L (f i) :=
  ((hf.hasSum.map (algebraMap K L)
    (AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' L)).continuous).tsum_eq).symm

/-- The Eisenstein series `sₖ(q)` commutes with an isometric complete extension. -/
lemma algebraMap_eisenstein (k : ℕ) :
    algebraMap K L (t.eisenstein k) = (t.baseChange L).eisenstein k := by
  simp only [eisenstein]
  rw [algebraMap_tsum L (t.eisenstein_summand_summable k)]
  refine tsum_congr fun n => ?_
  simp only [map_div₀, map_mul, map_pow, map_natCast, map_sub, map_one, baseChange_q_coe]

/-- The `X`-coordinate Laurent coefficients commute with an isometric complete extension. -/
lemma algebraMap_XLaurentCoeff (m : ℤ) :
    algebraMap K L (t.XLaurentCoeff m) = (t.baseChange L).XLaurentCoeff m := by
  rcases lt_trichotomy 0 m with hm | hm | hm
  · rw [t.XLaurentCoeff_of_pos hm, (t.baseChange L).XLaurentCoeff_of_pos hm, map_div₀, map_mul,
      map_natCast, map_pow, map_sub, map_one, map_pow, baseChange_q_coe]
  · rw [← hm, t.XLaurentCoeff_zero, (t.baseChange L).XLaurentCoeff_zero, map_mul, map_neg,
      map_ofNat, t.algebraMap_eisenstein L 1]
  · rw [t.XLaurentCoeff_of_neg hm, (t.baseChange L).XLaurentCoeff_of_neg hm, map_div₀,
      map_natCast, map_sub, map_one, map_pow, baseChange_q_coe]

/-- The `Y`-coordinate Laurent coefficients commute with an isometric complete extension. -/
lemma algebraMap_YLaurentCoeff (m : ℤ) :
    algebraMap K L (t.YLaurentCoeff m) = (t.baseChange L).YLaurentCoeff m := by
  rcases lt_trichotomy 0 m with hm | hm | hm
  · rw [t.YLaurentCoeff_of_pos hm, (t.baseChange L).YLaurentCoeff_of_pos hm, map_div₀, map_mul,
      map_natCast, map_pow, map_sub, map_one, map_pow, baseChange_q_coe]
  · rw [← hm, t.YLaurentCoeff_zero, (t.baseChange L).YLaurentCoeff_zero,
      t.algebraMap_eisenstein L 1]
  · rw [t.YLaurentCoeff_of_neg hm, (t.baseChange L).YLaurentCoeff_of_neg hm, map_div₀, map_neg,
      map_natCast, map_sub, map_one, map_pow, baseChange_q_coe]

/-- The Tate coefficient `a₄(q)` commutes with an isometric complete extension. -/
lemma algebraMap_a₄ : algebraMap K L t.a₄ = (t.baseChange L).a₄ := by
  simp only [a₄_def, map_mul, map_neg, map_ofNat, t.algebraMap_eisenstein L]

/-- The Tate coefficient `a₆(q)` commutes with an isometric complete extension. -/
lemma algebraMap_a₆ : algebraMap K L t.a₆ = (t.baseChange L).a₆ := by
  simp only [a₆_def, map_div₀, map_neg, map_add, map_mul, map_ofNat,
    t.algebraMap_eisenstein L]

/-- **Transfer of the annulus defect coefficients.** The coefficients of the annulus Laurent
development of the Weierstrass defect commute with an isometric complete extension `L / K`:
every defining convolution is unconditionally summable over `K` by the geometric coefficient
bounds, so the isometric algebra map carries it termwise onto the corresponding convolution
over `L`. -/
theorem algebraMap_defectAnnulusCoeff (ℓ : ℤ) :
    algebraMap K L (t.defectAnnulusCoeff ℓ) = (t.baseChange L).defectAnnulusCoeff ℓ := by
  have hYY : algebraMap K L (∑' m : ℤ, t.YLaurentCoeff (ℓ - m) * t.YLaurentCoeff m)
      = ∑' m : ℤ, (t.baseChange L).YLaurentCoeff (ℓ - m) * (t.baseChange L).YLaurentCoeff m := by
    rw [algebraMap_tsum L (t.summable_laurentConvolution_of_norm_le ℓ
      t.norm_YLaurentCoeff_le t.norm_YLaurentCoeff_le)]
    exact tsum_congr fun m => by
      rw [map_mul, t.algebraMap_YLaurentCoeff L, t.algebraMap_YLaurentCoeff L]
  have hXY : algebraMap K L (∑' m : ℤ, t.XLaurentCoeff (ℓ - m) * t.YLaurentCoeff m)
      = ∑' m : ℤ, (t.baseChange L).XLaurentCoeff (ℓ - m) * (t.baseChange L).YLaurentCoeff m := by
    rw [algebraMap_tsum L (t.summable_laurentConvolution_of_norm_le ℓ
      t.norm_XLaurentCoeff_le t.norm_YLaurentCoeff_le)]
    exact tsum_congr fun m => by
      rw [map_mul, t.algebraMap_XLaurentCoeff L, t.algebraMap_YLaurentCoeff L]
  have hXXX : algebraMap K L
      (∑' m : ℤ, (∑' k : ℤ, t.XLaurentCoeff (ℓ - m - k) * t.XLaurentCoeff k)
        * t.XLaurentCoeff m)
      = ∑' m : ℤ,
          (∑' k : ℤ, (t.baseChange L).XLaurentCoeff (ℓ - m - k)
            * (t.baseChange L).XLaurentCoeff k) * (t.baseChange L).XLaurentCoeff m := by
    rw [algebraMap_tsum L (t.summable_laurentConvolution_of_norm_le ℓ
      t.norm_tsum_XLaurentCoeff_mul_le t.norm_XLaurentCoeff_le)]
    refine tsum_congr fun m => ?_
    rw [map_mul, t.algebraMap_XLaurentCoeff L]
    congr 1
    rw [algebraMap_tsum L (t.summable_laurentConvolution_of_norm_le (ℓ - m)
      t.norm_XLaurentCoeff_le t.norm_XLaurentCoeff_le)]
    exact tsum_congr fun k => by
      rw [map_mul, t.algebraMap_XLaurentCoeff L, t.algebraMap_XLaurentCoeff L]
  simp only [defectAnnulusCoeff, map_sub, map_add, map_mul, apply_ite (algebraMap K L),
    map_zero, hYY, hXY, hXXX, t.algebraMap_a₄ L, t.algebraMap_a₆ L,
    t.algebraMap_XLaurentCoeff L]

end Transfer

/-! ### The unconditional pole-cancellation identity -/

/-- Elementary annulus bookkeeping: if `0 < a` and `a² = b < 1`, then `a⁻¹` lies in the
fundamental annulus data `1 < a⁻¹` and `b·a⁻¹ < 1`. -/
private lemma one_lt_inv_and_mul_inv_lt_one {a b : ℝ} (ha : 0 < a) (hab : a ^ 2 = b)
    (hb1 : b < 1) : 1 < a⁻¹ ∧ b * a⁻¹ < 1 := by
  have ha1 : a < 1 := by nlinarith
  refine ⟨one_lt_inv_iff₀.mpr ⟨ha, ha1⟩, ?_⟩
  have hba : b * a⁻¹ = a := by
    rw [← hab, pow_two, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  rw [hba]
  exact ha1

/-- If some complete ultrametric extension `L / K` contains a square root `π` of `q`, then the
annulus of `L` is nonempty (`π⁻¹` lies in it, since `‖π‖² = ‖q‖`), so the conditional identity
applies over `L` and pulls back along the injective isometric algebra map. -/
private lemma defectAnnulusCoeff_eq_zero_of_sq_root {L : Type*} [NormedField L]
    [CompleteSpace L] [IsUltrametricDist L] [NormedAlgebra K L] (h12 : (12 : K) ≠ 0)
    {π : L} (hπ : π ^ 2 = algebraMap K L (t.q : K)) (ℓ : ℤ) :
    t.defectAnnulusCoeff ℓ = 0 := by
  have hq0 : (t.q : K) ≠ 0 := Units.ne_zero t.q
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hπ
    exact hq0 ((algebraMap K L).injective (by rw [map_zero]; exact hπ.symm))
  have hnormsq : ‖π‖ ^ 2 = ‖(t.q : K)‖ := by rw [← norm_pow, hπ, norm_algebraMap']
  obtain ⟨h1, h2⟩ :=
    one_lt_inv_and_mul_inv_lt_one (norm_pos_iff.mpr hπ0) hnormsq t.norm_lt_one
  have h12L : (12 : L) ≠ 0 := by
    intro h
    apply h12
    apply (algebraMap K L).injective
    rw [map_ofNat, map_zero, h]
  have hz := (t.baseChange L).defectAnnulusCoeff_eq_zero h12L
    (u := (Units.mk0 π hπ0)⁻¹) (by simpa using h1) (by simpa using h2) ℓ
  have htrans := t.algebraMap_defectAnnulusCoeff L ℓ
  rw [hz] at htrans
  exact (map_eq_zero_iff _ (algebraMap K L).injective).mp htrans

/-- **The Eisenstein pole-cancellation identity** (#169), unconditionally: every coefficient of
the annulus Laurent development of the Weierstrass defect vanishes. This removes the
annulus-nonemptiness hypothesis of `defectAnnulusCoeff_eq_zero`: if `q` is a square in `K` the
annulus of `K` is already nonempty, and otherwise the coefficients are transported along the
quadratic extension `AdjoinRoot (X² − q)`, made a complete ultrametric normed field by the
spectral norm (Bosch–Güntzer–Remmert), whose annulus contains `(√q)⁻¹`. -/
theorem defectAnnulusCoeff_eq_zero' (h12 : (12 : K) ≠ 0) (ℓ : ℤ) :
    t.defectAnnulusCoeff ℓ = 0 := by
  by_cases hs : ∃ s : K, s ^ 2 = (t.q : K)
  · -- `q` is a square in `K`: the annulus of `K` itself is nonempty.
    obtain ⟨s, hsq⟩ := hs
    exact t.defectAnnulusCoeff_eq_zero_of_sq_root (L := K) h12 (π := s)
      (by simpa using hsq) ℓ
  · -- `X² − q` is irreducible: base-change to `AdjoinRoot (X² − q)` with the spectral norm.
    push Not at hs
    have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (t.q : K)) :=
      X_pow_sub_C_irreducible_of_prime Nat.prime_two hs
    haveI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) := ⟨hirr⟩
    haveI : Module.Finite K (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) :=
      (AdjoinRoot.powerBasis hirr.ne_zero).finite
    haveI : Algebra.IsAlgebraic K (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) :=
      Algebra.IsAlgebraic.of_finite K _
    -- The norm of `K` is nontrivial (witnessed by `q⁻¹`), definitionally the ambient one.
    letI : NontriviallyNormedField K :=
      { ‹NormedField K› with
        non_trivial := ⟨((t.q⁻¹ : Kˣ) : K), by
          rw [Units.val_inv_eq_inv_val, norm_inv]
          exact one_lt_inv_iff₀.mpr ⟨t.norm_q_pos, t.norm_lt_one⟩⟩ }
    -- The spectral norm makes the quadratic extension a complete ultrametric normed field
    -- extending the norm of `K` isometrically.
    letI : NormedField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) :=
      spectralNorm.normedField K _
    haveI : IsUltrametricDist (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
    haveI : CompleteSpace (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) :=
      spectralNorm.completeSpace K _
    letI : NormedAlgebra K (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) :=
      spectralNorm.normedAlgebra K _
    -- The adjoined root is a square root of `q`.
    have hπ : AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (t.q : K)) ^ 2
        = algebraMap K (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (t.q : K))) (t.q : K) := by
      have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (t.q : K))
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        sub_eq_zero] at h
      rw [AdjoinRoot.algebraMap_eq]
      exact h
    exact t.defectAnnulusCoeff_eq_zero_of_sq_root h12 hπ ℓ

end TateParameter

end TateCurvesTheta

end
end TateTateCurveDefectCoeffBaseChange

section TateTateCurveCoordinateBaseChange

-- Adapted from LANA-Project/tate-curves-theta, TateCurve/CoordinateBaseChange.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Base change of the Tate coordinate functions and the Tate curve

For a Tate parameter `q` over a complete nonarchimedean field `K` and an isometric extension
`L / K` (modelled as `[NormedField L] [NormedAlgebra K L]`, see
`TateCurvesTheta/QParameter/BaseChange.lean`), the Tate coordinate series
```
X q u = ∑' n : ℤ, qⁿ u / (1 - qⁿ u)²  - 2 s₁(q),
Y q u = ∑' n : ℤ, (qⁿ u)² / (1 - qⁿ u)³ + s₁(q)
```
are defined termwise by rational expressions in `q` and `u`, so the algebra map `K → L` —
an isometry, hence continuous — carries each of them onto the corresponding series of the
base-changed parameter `baseChange L q` evaluated at the image unit. Likewise the Tate
Weierstrass curve `E_q` and its `j`-invariant `c₄³ / Δ` are given by universal formulas in the
coefficients `a₄(q), a₆(q)`, which commute with the extension by
`TateCurvesTheta/TateCurve/DefectCoeffBaseChange.lean`.

## Main results

* `TateParameter.algebraMap_Xterm`, `TateParameter.algebraMap_Yterm`: the general terms of the
  coordinate series commute with the extension.
* `TateParameter.algebraMap_X`, `TateParameter.algebraMap_Y`: the coordinate functions commute
  with the extension.
* `TateParameter.baseChange_notMem`: the image of a unit `u ∉ qᶻ` again avoids `qᶻ`.
* `TateParameter.map_tateCurve`: `E_q` base-changes to `E_{baseChange q}`.
* `TateParameter.algebraMap_tateJ`: the `j`-invariant commutes with the extension.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
-/

noncomputable section

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (L : Type*) [NormedField L] [NormedAlgebra K L]
variable (t : TateParameter K)

/-- The underlying element of the image of a unit under the algebra map. -/
lemma coe_units_map_algebraMap (u : Kˣ) :
    ((Units.map (algebraMap K L).toMonoidHom u : Lˣ) : L) = algebraMap K L (u : K) :=
  Units.coe_map _ _

/-- The algebra map of an isometric extension maps convergent sums to convergent sums. -/
private lemma algebraMap_tsum' {ι : Type*} {f : ι → K} (hf : Summable f) :
    algebraMap K L (∑' i : ι, f i) = ∑' i : ι, algebraMap K L (f i) :=
  ((hf.hasSum.map (algebraMap K L)
    (AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' L)).continuous).tsum_eq).symm

/-! ### The general terms -/

/-- The general term of the `X`-coordinate series commutes with an isometric extension. -/
lemma algebraMap_Xterm (u : Kˣ) (n : ℤ) :
    algebraMap K L (t.Xterm u n)
      = (t.baseChange L).Xterm (Units.map (algebraMap K L).toMonoidHom u) n := by
  rw [Xterm_apply, Xterm_apply, map_div₀, map_pow, map_sub, map_one, map_mul, map_zpow₀,
    baseChange_q_coe, coe_units_map_algebraMap]

/-- The general term of the `Y`-coordinate series commutes with an isometric extension. -/
lemma algebraMap_Yterm (u : Kˣ) (n : ℤ) :
    algebraMap K L (t.Yterm u n)
      = (t.baseChange L).Yterm (Units.map (algebraMap K L).toMonoidHom u) n := by
  rw [Yterm_apply, Yterm_apply, map_div₀, map_pow, map_pow, map_sub, map_one, map_mul,
    map_zpow₀, baseChange_q_coe, coe_units_map_algebraMap]

/-- A unit avoiding `qᶻ` in `K` still avoids `qᶻ` after an isometric extension, since the
algebra map is injective. -/
lemma baseChange_notMem {u : Kˣ} (hu : ∀ n : ℤ, (t.q : K) ^ n * (u : K) ≠ 1) (n : ℤ) :
    ((t.baseChange L).q : L) ^ n * ((Units.map (algebraMap K L).toMonoidHom u : Lˣ) : L)
      ≠ 1 := by
  rw [baseChange_q_coe, coe_units_map_algebraMap, ← map_zpow₀, ← map_mul,
    ← map_one (algebraMap K L)]
  exact fun h => hu n ((algebraMap K L).injective h)

/-! ### The coordinate functions -/

section Coordinates

variable [IsUltrametricDist K] [CompleteSpace K]

/-- The Tate `X`-coordinate commutes with an isometric extension. -/
theorem algebraMap_X (u : Kˣ) :
    algebraMap K L (t.X u) = (t.baseChange L).X (Units.map (algebraMap K L).toMonoidHom u) := by
  rw [X_apply, X_apply, map_sub, map_mul, map_ofNat, t.algebraMap_eisenstein L,
    algebraMap_tsum' L (t.Xterm_summable u)]
  congr 1
  exact tsum_congr fun n => t.algebraMap_Xterm L u n

/-- The Tate `Y`-coordinate commutes with an isometric extension. -/
theorem algebraMap_Y (u : Kˣ) :
    algebraMap K L (t.Y u) = (t.baseChange L).Y (Units.map (algebraMap K L).toMonoidHom u) := by
  rw [Y_apply, Y_apply, map_add, t.algebraMap_eisenstein L,
    algebraMap_tsum' L (t.Yterm_summable u)]
  congr 1
  exact tsum_congr fun n => t.algebraMap_Yterm L u n

/-! ### The Tate curve and its `j`-invariant -/

/-- The Tate Weierstrass curve `E_q` base-changes to the Tate curve of the base-changed
parameter. -/
theorem map_tateCurve : t.tateCurve.map (algebraMap K L) = (t.baseChange L).tateCurve := by
  simp only [WeierstrassCurve.map, tateCurve, map_one, map_zero, t.algebraMap_a₄ L,
    t.algebraMap_a₆ L]

/-- The `j`-invariant `c₄³ / Δ` of the Tate curve commutes with an isometric extension. -/
theorem algebraMap_tateJ : algebraMap K L t.tateJ = (t.baseChange L).tateJ := by
  rw [tateJ_def, tateJ_def, map_div₀, map_pow, ← WeierstrassCurve.map_c₄,
    ← WeierstrassCurve.map_Δ, t.map_tateCurve L]

end Coordinates

end TateParameter

end TateCurvesTheta

end
end TateTateCurveCoordinateBaseChange
