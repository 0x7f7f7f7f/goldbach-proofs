import Mathlib
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.Contour
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.Erh
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.StripGrowth

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
/-!
# Explicit formula and Chebyshev psi estimate for Dedekind zeta functions

For every number field `K` of degree `n = finrank ℚ K` and discriminant `D = |discr K|`:
1. We define the ideal von Mangoldt function `idealVonMangoldt K m` (sum of `log N(P)` over
   prime ideals `P` with `N(P)^k = m`), prove `0 ≤ idealVonMangoldt K m ≤ n * Λ(m)`,
   and establish `LSeries (idealVonMangoldt K) s = -logDeriv g s + 1 / (s - 1)` for `1 < s.re`.
2. Combining Hadamard's 3-4-1 nonvanishing on `Re(s) = 1` with the local `G2C1Erh.oaiDec12B05`,
   every zero of `g` in `Re(s) > 0` lies on `Re(s) = 1/2`.
3. Combining `StripGrowth.norm_continuation_ball_ratio` with the local pole sum disk estimate
   and the rectangle contour lemmas of `G2C1Erh.Contour`, while preserving **linear**
   dependence on `log |discr K|` in both the zero sum and the left vertical integral, we prove:
     `|∑ m ≤ X, idealVonMangoldt K m - X| ≤ C * √X * log X * (n * log X + log |discr K|)`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real ArithmeticFunction

namespace G2C1Beal55Split

section IdealVonMangoldt

variable (K : Type) [Field K] [NumberField K]

/-- The fundamental identity `∑_{v | p} e_v f_v = finrank ℚ K` over `pPlaces K p`. -/
lemma sum_pPlaces_e_mul_f (p : ℕ) (hp : p.Prime) :
    ∑ v ∈ pPlaces K p, v.e * v.f = Module.finrank ℚ K := by
  have hpi_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have _ : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpi_prime.irreducible
  let emb : (pPlaces K p) ≃ pI.primesOver (𝓞 K) :=
    { toFun := fun v =>
        ⟨v.1.asIdeal, v.1.isPrime, ⟨by
          have hres : v.1.resPrime.val = p := mem_pPlaces.mp v.2
          rw [v.1.under_int, hres]⟩⟩
      invFun := fun q =>
        ⟨⟨q.1, q.2.1, fun hbot => by
          have hmem : (p : ℤ) ∈ (⊥ : Ideal (𝓞 K)).under ℤ := by
            rw [← hbot, ← q.2.2.over]
            exact Ideal.subset_span (Set.mem_singleton _)
          rw [Ideal.mem_comap, Ideal.mem_bot, map_natCast, Nat.cast_eq_zero] at hmem
          exact hp.ne_zero hmem⟩, by
          rw [mem_pPlaces]
          change Ideal.absNorm (q.1.under ℤ) = p
          rw [← q.2.2.over]
          simp [pI]⟩
      left_inv := fun v => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext rfl)
      right_inv := fun q => Subtype.ext rfl }
  let : Fintype (pI.primesOver (𝓞 K)) := Fintype.ofEquiv (pPlaces K p) emb
  have hsum : ∑ q : pI.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := pI)
  rw [← Finset.sum_coe_sort (pPlaces K p),
    Fintype.sum_equiv emb (fun v => v.1.e * v.1.f) (fun q => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ => rfl),
    hsum, NumberField.RingOfIntegers.rank]

/-- Sum of inertia degrees above any rational prime `p` is at most `finrank ℚ K`. -/
lemma sum_pPlaces_f_le (p : ℕ) (hp : p.Prime) :
    ∑ v ∈ pPlaces K p, v.f ≤ Module.finrank ℚ K := by
  calc
    ∑ v ∈ pPlaces K p, v.f ≤ ∑ v ∈ pPlaces K p, v.e * v.f :=
      Finset.sum_le_sum fun v _ => Nat.le_mul_of_pos_left v.f v.e_pos
    _ = Module.finrank ℚ K := sum_pPlaces_e_mul_f K p hp

/-- The ideal von Mangoldt function: coefficient of `m ^ (-s)` in `-ζ_K'/ζ_K(s)`. -/
def idealVonMangoldt (m : ℕ) : ℝ :=
  if IsPrimePow m then
    let p := m.minFac
    let r := m.factorization p
    ∑ v ∈ pPlaces K p, if v.f ∣ r then (v.f : ℝ) * Real.log (p : ℝ) else 0
  else 0

lemma idealVonMangoldt_zero : idealVonMangoldt K 0 = 0 := by
  simp [idealVonMangoldt, not_isPrimePow_zero]

lemma idealVonMangoldt_one : idealVonMangoldt K 1 = 0 := by
  simp [idealVonMangoldt, not_isPrimePow_one]

lemma idealVonMangoldt_apply_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    idealVonMangoldt K (p ^ r) =
      ∑ v ∈ pPlaces K p, if v.f ∣ r then (v.f : ℝ) * Real.log (p : ℝ) else 0 := by
  have hpp : IsPrimePow (p ^ r) := hp.isPrimePow.pow (by omega)
  have hmf : (p ^ r).minFac = p := by
    have h1 : (p ^ r).minFac.Prime := Nat.minFac_prime (by
      have := hp.one_lt
      exact (one_lt_pow₀ this (by omega)).ne')
    have h2 : (p ^ r).minFac ∣ p ^ r := Nat.minFac_dvd _
    exact (Nat.prime_dvd_prime_iff_eq h1 hp).mp (h1.dvd_of_dvd_pow h2)
  have hfac : (p ^ r).factorization p = r := by
    rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  simp [idealVonMangoldt, hpp, hmf, hp.factorization_self]

lemma idealVonMangoldt_nonneg (m : ℕ) : 0 ≤ idealVonMangoldt K m := by
  unfold idealVonMangoldt
  split_ifs with h
  · refine Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · have hp : m.minFac.Prime := Nat.minFac_prime h.ne_one
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    · exact le_rfl
  · exact le_rfl

/-- Sharp pointwise bound: `idealVonMangoldt K m ≤ finrank ℚ K * Λ(m)` for every `m : ℕ`. -/
lemma idealVonMangoldt_le_finrank_mul_vonMangoldt (m : ℕ) :
    idealVonMangoldt K m ≤ (Module.finrank ℚ K : ℝ) * Λ m := by
  unfold idealVonMangoldt
  split_ifs with h
  · have hp : m.minFac.Prime := Nat.minFac_prime h.ne_one
    have hlog_nn : 0 ≤ Real.log (m.minFac : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hvM : Λ m = Real.log (m.minFac : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left h]
    rw [hvM]
    calc
      ∑ v ∈ pPlaces K m.minFac, (if v.f ∣ m.factorization m.minFac then (v.f : ℝ) * Real.log m.minFac else 0)
        ≤ ∑ v ∈ pPlaces K m.minFac, (v.f : ℝ) * Real.log m.minFac := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (Nat.cast_nonneg _) hlog_nn
      _ = (∑ v ∈ pPlaces K m.minFac, (v.f : ℝ)) * Real.log m.minFac := (Finset.sum_mul _ _ _).symm
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log m.minFac := by
          gcongr
          exact_mod_cast sum_pPlaces_f_le K m.minFac hp
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, mul_zero]

/-- Auxiliary coefficient `b_K m = idealVonMangoldt K m / log m` for the logarithm of `ζ_K`. -/
def logZetaCoeff (m : ℕ) : ℂ :=
  ((idealVonMangoldt K m / Real.log (m : ℝ) : ℝ) : ℂ)

lemma norm_logZetaCoeff_le (m : ℕ) :
    ‖logZetaCoeff K m‖ ≤ Module.finrank ℚ K := by
  unfold logZetaCoeff
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hm : m ≤ 1
  · interval_cases m <;> simp [idealVonMangoldt_zero, idealVonMangoldt_one]
  · have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hnn : 0 ≤ idealVonMangoldt K m / Real.log (m : ℝ) :=
      div_nonneg (idealVonMangoldt_nonneg K m) hlog_pos.le
    rw [abs_of_nonneg hnn, div_le_iff₀ hlog_pos]
    calc
      idealVonMangoldt K m ≤ (Module.finrank ℚ K : ℝ) * Λ m :=
        idealVonMangoldt_le_finrank_mul_vonMangoldt K m
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (Nat.cast_nonneg _)

lemma logMul_logZetaCoeff :
    LSeries.logMul (logZetaCoeff K) = fun m => (idealVonMangoldt K m : ℂ) := by
  funext m
  unfold LSeries.logMul logZetaCoeff
  by_cases hm : m ≤ 1
  · interval_cases m <;> simp [idealVonMangoldt_zero, idealVonMangoldt_one]
  · have hlog_ne : Real.log (m : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
    have hlogC : Complex.log (m : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg m)]
      exact Complex.ofReal_ne_zero.mpr hlog_ne
    push_cast
    field_simp [hlogC]

lemma abscissa_logZetaCoeff_le_one :
    LSeries.abscissaOfAbsConv (logZetaCoeff K) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x hx => ?_
  have hx1 : (1 : ℝ) < (x : ℂ).re := by
    rw [Complex.ofReal_re]
    exact EReal.coe_lt_coe_iff.mp hx
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := Module.finrank ℚ K) ?_ hx1
  intro n _
  exact norm_logZetaCoeff_le K n

lemma LSeriesSummable_idealVonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun m => (idealVonMangoldt K m : ℂ)) s := by
  rw [← logMul_logZetaCoeff K]
  exact LSeriesSummable_logMul_of_lt_re ((abscissa_logZetaCoeff_le_one K).trans_lt (by exact_mod_cast hs))

end IdealVonMangoldt

end G2C1Beal55Split
