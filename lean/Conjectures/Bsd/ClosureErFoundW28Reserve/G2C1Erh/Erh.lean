import Mathlib
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ComparisonUnboundedGain

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.

Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1
OAI/NumberTheory/ExtendedRiemannHypothesis/{Main,FormalConjectures}.lean
Changes: ported to 4.36.0, isolated the number field result, compared the
pole-removed functions directly and used the frozen statement.
-/

open NumberField Filter ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology Classical

/-- Transport the coefficients of the Dirichlet series by the bijection
of integral ideals, with no restriction on the universe of the source. -/
private theorem zeta_equiv {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

theorem Conjectures.Bsd.ClosureErArithmeticRoot.G2C1Erh.oaiDec12B05 : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [NumberField K], ∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) := by
  intro K _ _ Z hZ s h₀ h₁ hs
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  have line : CriticalLine :=
    critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound
  obtain ⟨g, hg, _, agree, zeros⟩ := line ι.fieldRange
  have hEq : Set.EqOn (fun z => (z - 1) * Z z) g {1}ᶜ := by
    have hol : DifferentiableOn ℂ (fun z => (z - 1) * Z z) {1}ᶜ :=
      (differentiableOn_id.sub_const _).mul hZ.1
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hol.analyticOnNhd isOpen_compl_singleton) (hg.differentiableOn.analyticOnNhd isOpen_compl_singleton)
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    have h : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      (Complex.continuous_re.continuousAt : ContinuousAt Complex.re 2).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [h] with z hz
    change (z - 1) * Z z = g z
    rw [hZ.2 z hz, zeta_equiv e, agree z hz]
  have hne : s ≠ 1 := by rintro rfl; simp at h₁
  apply zeros s h₀ h₁
  rw [← hEq hne]
  exact mul_eq_zero_of_right _ hs


/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
The comparison and Hecke results in the B05 dependency are from OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. This argument extends the
strip conclusion to the whole open right half-plane by nonvanishing.
-/

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open ErhDzBsd.NumberTheory.Transcendence.Arith

theorem Conjectures.Bsd.ClosureErArithmeticRoot.G2C1Erh.alpoge : (∀ (F : Type) [Field F] [NumberField F],
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)) := by
  intro F _ _
  have line : CriticalLine :=
    critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound
  obtain ⟨g, hg, h₁, agree, strip⟩ := line F
  refine ⟨g, hg, agree, ?_⟩
  intro s hs hz
  rcases lt_or_ge s.re 1 with h | h
  · exact strip s hs h hz
  have ne : s ≠ 1 := by
    rintro rfl
    exact h₁ hz
  -- For Re s ≥ 1, use nonvanishing for the trivial Hecke character.
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have cont : IsContinuation F g := ⟨hg, h₁, agree⟩
  have hzeta : meromorphicZeta g s = 0 := (meromorphicZeta_zero_iff ne).mpr hz
  rw [cont.meromorphicZeta_eq_L] at hzeta
  exact (Prime.PIT.Analytic.nonvanishing F h ne hzeta).elim
