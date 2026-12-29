import Mathlib
import Lib.ClassField.Places.DecompositionCompletion
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.TwoSquaresUnique
-- SPDX-License-Identifier: Apache-2.0

/-!
# Embedded Gaussian Field `ℚ(i) ⊂ New.Ω`, Ring of Integers `ℤ[i]`, and Hensel `p`-adic Roots

Constructs:
1. `QGauss := ℚ⟮iΩ⟯ ⊂ New.Ω`, with `NumberField QGauss`, `EmbeddedNumberField QGauss`,
   and `IsTotallyComplex QGauss`.
2. The ring isomorphism `gaussIntEquiv : GaussianInt ≃+* 𝓞 QGauss`, yielding
   `IsPrincipalIdealRing (𝓞 QGauss)` and `∀ u : (𝓞 QGauss)ˣ, u ^ 4 = 1`.
3. Rational integer traces `splitPowerSum a b k = ((a+bi)^{8k} + (a-bi)^{8k}).re` and
   their exact complex evaluation `p^(4k) * 2 cos(8k θ_p)` and Archimedean bound `≤ 2 p^(4k)`.
4. Hensel lifting of primitive `m`-th roots of unity into `ℤ_[ℓ]` whenever `m ∣ ℓ - 1`,
   and Dirichlet existence of an auxiliary prime `ℓ > max 4 q` with `4 * q.totient ∣ ℓ - 1`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open NumberField Polynomial GaussianChen
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-! ### Part 1: The embedded Gaussian field `QGauss = ℚ(i) ⊂ New.Ω` -/

lemma exists_sq_eq_neg_one_omega : ∃ z : New.Ω, z ^ 2 = -1 := by
  have hdeg : (X ^ 2 + 1 : Polynomial New.Ω).degree ≠ 0 := by
    have hlt : (1 : Polynomial New.Ω).degree < (X ^ 2 : Polynomial New.Ω).degree := by
      simp
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt]
    simp
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : Polynomial New.Ω) hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hz
  exact ⟨z, eq_neg_of_add_eq_zero_left hz⟩

/-- Chosen square root of `-1` inside `New.Ω = AlgebraicClosure ℚ`. -/
def iΩ : New.Ω := exists_sq_eq_neg_one_omega.choose

lemma iΩ_sq : iΩ ^ 2 = -1 := exists_sq_eq_neg_one_omega.choose_spec

lemma isIntegral_iΩ : IsIntegral ℚ iΩ := by
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
  · simp [iΩ_sq]

lemma minpoly_iΩ : minpoly ℚ iΩ = X ^ 2 + 1 := by
  have hdeg2 : (X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]; simp
  have hirr : Irreducible (X ^ 2 + 1 : Polynomial ℚ) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg2]; norm_num) ?_
    intro b hb
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hb
    linarith [sq_nonneg b]
  have hmon : (X ^ 2 + 1 : Polynomial ℚ).Monic := Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hroot : Polynomial.aeval iΩ (X ^ 2 + 1 : Polynomial ℚ) = 0 := by simp [iΩ_sq]
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm

/-- The Gaussian field `ℚ(i)` embedded as an intermediate field of `New.Ω / ℚ`. -/
abbrev QGauss : IntermediateField ℚ New.Ω := IntermediateField.adjoin ℚ {iΩ}

/-- The generator `i ∈ QGauss`. -/
def iQ : QGauss := IntermediateField.AdjoinSimple.gen ℚ iΩ

@[simp]
lemma iQ_coe : (iQ : New.Ω) = iΩ := rfl

@[simp]
lemma iQ_sq : iQ ^ 2 = -1 := Subtype.ext iΩ_sq

lemma finrank_QGauss : Module.finrank ℚ QGauss = 2 := by
  rw [IntermediateField.adjoin.finrank isIntegral_iΩ, minpoly_iΩ]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
  simp

instance instNumberFieldQGauss : NumberField QGauss where
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional isIntegral_iΩ

instance instEmbeddedNumberFieldQGauss : New.EmbeddedNumberField QGauss where

instance instIsTotallyComplexQGauss : IsTotallyComplex QGauss := by
  refine ⟨fun w => NumberField.InfinitePlace.not_isReal_iff_isComplex.mp fun hw => ?_⟩
  have hsq := congrArg (NumberField.InfinitePlace.embedding_of_isReal hw) iQ_sq
  rw [map_pow, map_neg, map_one] at hsq
  linarith [sq_nonneg (NumberField.InfinitePlace.embedding_of_isReal hw iQ)]

/-! ### Part 2: `GaussianInt ≃+* 𝓞 QGauss` and PID / unit properties -/

/-- Ring homomorphism `ℤ[i] →+* QGauss` sending `⟨a, b⟩ ↦ a + b * iQ`. -/
def gaussIntToQGauss : GaussianInt →+* QGauss where
  toFun z := (z.re : QGauss) + (z.im : QGauss) * iQ
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]; ring
  map_mul' x y := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    have h := iQ_sq
    linear_combination -((x.im : QGauss) * (y.im : QGauss)) * h

lemma gaussIntToQGauss_apply (z : GaussianInt) :
    gaussIntToQGauss z = (z.re : QGauss) + (z.im : QGauss) * iQ := rfl

lemma gaussIntToQGauss_injective : Function.Injective gaussIntToQGauss := by
  intro x y hxy
  have hdiff : gaussIntToQGauss (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [gaussIntToQGauss_apply] at hdiff
  have him : (x - y).im = 0 := by
    by_contra hne
    have hneQ : ((x - y).im : QGauss) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hi : iQ = -(((x - y).re : QGauss) / ((x - y).im : QGauss)) := by
      have h1 : ((x - y).im : QGauss) * iQ = -((x - y).re : QGauss) := eq_neg_of_add_eq_zero_right hdiff
      rw [← neg_div, eq_div_iff hneQ]
      linear_combination h1
    have hq : (((x - y).re : ℚ) / ((x - y).im : ℚ) : QGauss) = -iQ := by
      rw [hi]; push_cast; ring
    have hsq : ((((x - y).re : ℚ) / ((x - y).im : ℚ)) ^ 2 : QGauss) = -1 := by
      rw [show ((((x - y).re : ℚ) / ((x - y).im : ℚ)) ^ 2 : QGauss) =
        ((((x - y).re : ℚ) / ((x - y).im : ℚ) : QGauss)) ^ 2 by push_cast; rfl, hq, neg_sq, iQ_sq]
    have hsq_rat : (((x - y).re : ℚ) / ((x - y).im : ℚ)) ^ 2 = -1 := by
      exact_mod_cast hsq
    linarith [sq_nonneg (((x - y).re : ℚ) / ((x - y).im : ℚ))]
  have hre : (x - y).re = 0 := by
    rw [him, Int.cast_zero, zero_mul, add_zero] at hdiff
    exact Int.cast_eq_zero.mp hdiff
  apply Zsqrtd.ext
  · have : x.re - y.re = 0 := hre; omega
  · have : x.im - y.im = 0 := him; omega

lemma gaussIntToQGauss_isIntegral (z : GaussianInt) : IsIntegral ℤ (gaussIntToQGauss z) := by
  rw [gaussIntToQGauss_apply]
  have hi_int : IsIntegral ℤ iQ := ⟨X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp [iQ_sq]⟩
  exact IsIntegral.add (isIntegral_intCast z.re) (IsIntegral.mul (isIntegral_intCast z.im) hi_int)

/-- Ring homomorphism `ℤ[i] →+* 𝓞 QGauss`. -/
def gaussIntToRingOfIntegers : GaussianInt →+* 𝓞 QGauss :=
  RingHom.codRestrict gaussIntToQGauss (integralClosure ℤ QGauss).toSubring fun z =>
    gaussIntToQGauss_isIntegral z

lemma gaussIntToRingOfIntegers_coe (z : GaussianInt) :
    ((gaussIntToRingOfIntegers z : 𝓞 QGauss) : QGauss) = gaussIntToQGauss z := rfl

lemma exists_rat_decomp_QGauss (x : QGauss) :
    ∃ r s : ℚ, x = (r : QGauss) + (s : QGauss) * iQ := by
  let pb := IntermediateField.adjoin.powerBasis isIntegral_iΩ
  have hdim : pb.dim = 2 := by
    have := pb.finrank
    rw [finrank_QGauss] at this
    exact this.symm
  have hlin := pb.basis.sum_repr x
  have hgen : pb.gen = iQ := rfl
  let f0 : Fin pb.dim := ⟨0, by omega⟩
  let f1 : Fin pb.dim := ⟨1, by omega⟩
  have huniv : (Finset.univ : Finset (Fin pb.dim)) = {f0, f1} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff, f0, f1]
    have := j.isLt; omega
  have hne : f0 ≠ f1 := by intro h; simp [f0, f1, Fin.ext_iff] at h
  rw [huniv, Finset.sum_pair hne] at hlin
  refine ⟨pb.basis.repr x f0, pb.basis.repr x f1, ?_⟩
  calc x = (pb.basis.repr x f0) • pb.basis f0 + (pb.basis.repr x f1) • pb.basis f1 := hlin.symm
    _ = (pb.basis.repr x f0 : QGauss) * 1 + (pb.basis.repr x f1 : QGauss) * iQ := by
        simp only [PowerBasis.coe_basis, f0, f1, pow_zero, pow_one, Algebra.smul_def, hgen]
        rfl
    _ = (pb.basis.repr x f0 : QGauss) + (pb.basis.repr x f1 : QGauss) * iQ := by ring

lemma rat_int_of_isIntegral_int {r : ℚ} (hr : IsIntegral ℤ r) : ∃ n : ℤ, (n : ℚ) = r := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  exact ⟨n, by simpa using hn⟩

lemma gaussIntToRingOfIntegers_surjective : Function.Surjective gaussIntToRingOfIntegers := by
  intro x
  obtain ⟨r, s, hx⟩ := exists_rat_decomp_QGauss (x : QGauss)
  have hint_x : IsIntegral ℤ (x : QGauss) := x.2
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Rat.cast_zero, zero_mul, add_zero] at hx
    have hr_int : IsIntegral ℤ r := by
      have h1 : IsIntegral ℤ (algebraMap ℚ QGauss r) := by simpa [hx] using hint_x
      exact isIntegral_algebraMap_iff.mp h1
    obtain ⟨a, ha⟩ := rat_int_of_isIntegral_int hr_int
    refine ⟨⟨a, 0⟩, Subtype.ext ?_⟩
    change gaussIntToQGauss ⟨a, 0⟩ = (x : QGauss)
    rw [gaussIntToQGauss_apply, hx]
    simp only [Int.cast_zero, zero_mul, add_zero, ← ha, Rat.cast_intCast]
  · let P : Polynomial ℚ := X ^ 2 - C (2 * r) * X + C (r ^ 2 + s ^ 2)
    have hP_deg : P.degree = 2 := by
      dsimp only [P]
      have h1 : (C (2 * r) * X : Polynomial ℚ).degree < (X ^ 2 : Polynomial ℚ).degree := by
        calc (C (2 * r) * X : Polynomial ℚ).degree
            ≤ (C (2 * r) : Polynomial ℚ).degree + (X : Polynomial ℚ).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 2 := by norm_num
          _ = (X ^ 2 : Polynomial ℚ).degree := by simp
      have h2 : (X ^ 2 - C (2 * r) * X : Polynomial ℚ).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt h1]; simp
      have h3 : (C (r ^ 2 + s ^ 2) : Polynomial ℚ).degree < (X ^ 2 - C (2 * r) * X : Polynomial ℚ).degree := by
        rw [h2]; exact Polynomial.degree_C_le.trans_lt (by norm_num)
      rw [Polynomial.degree_add_eq_left_of_degree_lt h3, h2]
    have hP_natDeg : P.natDegree = 2 :=
      Polynomial.natDegree_eq_of_degree_eq_some (by simpa using hP_deg)
    have hP_mon : P.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_natDeg]
      dsimp only [P]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    have hP_root : Polynomial.aeval (x : QGauss) P = 0 := by
      dsimp only [P]
      simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hx,
        eq_ratCast]
      have h := iQ_sq
      push_cast
      linear_combination (s : QGauss) ^ 2 * h
    have hP_irred : Irreducible P := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hP_natDeg]; norm_num) ?_
      intro t ht
      rw [Polynomial.IsRoot.def] at ht
      dsimp only [P] at ht
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C] at ht
      have hsq : (t - r) ^ 2 + s ^ 2 = 0 := by linarith
      have hs_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs0
      linarith [sq_nonneg (t - r)]
    have hmp : minpoly ℚ (x : QGauss) = P :=
      (minpoly.eq_of_irreducible_of_monic hP_irred hP_root hP_mon).symm
    have hmp_int : (minpoly ℤ (x : QGauss)).map (algebraMap ℤ ℚ) = P := by
      rw [← hmp]
      exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint_x).symm
    have hu_eq : ((minpoly ℤ (x : QGauss)).coeff 1 : ℚ) = -(2 * r) := by
      have hc := congrArg (fun Q : Polynomial ℚ => Q.coeff 1) hmp_int
      simp only [Polynomial.coeff_map, P, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      simpa using hc
    have hw_eq : ((minpoly ℤ (x : QGauss)).coeff 0 : ℚ) = r ^ 2 + s ^ 2 := by
      have hc := congrArg (fun Q : Polynomial ℚ => Q.coeff 0) hmp_int
      simp only [Polynomial.coeff_map, P, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      simpa using hc
    set u : ℤ := -(minpoly ℤ (x : QGauss)).coeff 1
    set w : ℤ := (minpoly ℤ (x : QGauss)).coeff 0
    have hu : (u : ℚ) = 2 * r := by dsimp only [u]; push_cast; linarith
    have hw : (w : ℚ) = r ^ 2 + s ^ 2 := hw_eq
    have h2s_sq : (2 * s) ^ 2 = ((4 * w - u ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hu, hw]; ring
    have h2s_int : IsIntegral ℤ (2 * s) := by
      refine ⟨X ^ 2 - C (4 * w - u ^ 2 : ℤ), Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, h2s_sq]
      simp
    obtain ⟨v, hv⟩ := rat_int_of_isIntegral_int h2s_int
    have huv4 : u ^ 2 + v ^ 2 = 4 * w := by
      have hq : ((u ^ 2 + v ^ 2 : ℤ) : ℚ) = ((4 * w : ℤ) : ℚ) := by
        push_cast; rw [hu, hv, hw]; ring
      exact_mod_cast hq
    have hu_even : u % 2 = 0 := by
      have h1 : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have h2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      have hm : (u ^ 2 + v ^ 2) % 4 = 0 := by omega
      rcases h1 with ha | ha <;> rcases h2 with hb | hb
      · exact ha
      · exfalso
        have : u = 2 * (u / 2) := by omega
        have : v = 2 * (v / 2) + 1 := by omega
        have : (u ^ 2 + v ^ 2) % 4 = 1 := by
          rw [‹u = _›, ‹v = _›]; ring_nf; omega
        omega
      · exfalso
        have : u = 2 * (u / 2) + 1 := by omega
        have : v = 2 * (v / 2) := by omega
        have : (u ^ 2 + v ^ 2) % 4 = 1 := by
          rw [‹u = _›, ‹v = _›]; ring_nf; omega
        omega
      · exfalso
        have : u = 2 * (u / 2) + 1 := by omega
        have : v = 2 * (v / 2) + 1 := by omega
        have : (u ^ 2 + v ^ 2) % 4 = 2 := by
          rw [‹u = _›, ‹v = _›]; ring_nf; omega
        omega
    have hv_even : v % 2 = 0 := by
      have : u = 2 * (u / 2) := by omega
      have h2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases h2 with hb | hb
      · exact hb
      · exfalso
        have : v = 2 * (v / 2) + 1 := by omega
        have : (u ^ 2 + v ^ 2) % 4 = 1 := by
          rw [‹u = _›, ‹v = _›]; ring_nf; omega
        omega
    refine ⟨⟨u / 2, v / 2⟩, Subtype.ext ?_⟩
    change gaussIntToQGauss ⟨u / 2, v / 2⟩ = (x : QGauss)
    rw [gaussIntToQGauss_apply, hx]
    have ha : ((u / 2 : ℤ) : ℚ) = r := by
      have : u = 2 * (u / 2) := by omega
      have hq : (u : ℚ) = 2 * ((u / 2 : ℤ) : ℚ) := by exact_mod_cast this
      linarith
    have hb : ((v / 2 : ℤ) : ℚ) = s := by
      have : v = 2 * (v / 2) := by omega
      have hq : (v : ℚ) = 2 * ((v / 2 : ℤ) : ℚ) := by exact_mod_cast this
      linarith
    rw [← ha, ← hb]
    push_cast; rfl

/-- Canonical ring isomorphism `GaussianInt ≃+* 𝓞 QGauss`. -/
def gaussIntEquiv : GaussianInt ≃+* 𝓞 QGauss :=
  RingEquiv.ofBijective gaussIntToRingOfIntegers
    ⟨fun _ _ h => gaussIntToQGauss_injective (congrArg Subtype.val h),
     gaussIntToRingOfIntegers_surjective⟩

instance instIsPrincipalIdealRingQGauss : IsPrincipalIdealRing (𝓞 QGauss) := by
  refine ⟨fun I => ?_⟩
  let J : Ideal GaussianInt := I.comap gaussIntEquiv.toRingHom
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J
  refine ⟨gaussIntEquiv g, ?_⟩
  ext y
  obtain ⟨z, rfl⟩ := gaussIntEquiv.surjective y
  have h1 : gaussIntEquiv z ∈ I ↔ z ∈ J := Iff.rfl
  rw [h1, hg, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨gaussIntEquiv c, by rw [map_mul]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c', rfl⟩ := gaussIntEquiv.surjective c
    exact ⟨c', gaussIntEquiv.injective (by rw [map_mul]; exact hc)⟩

lemma ringOfIntegers_QGauss_unit_pow_four (u : (𝓞 QGauss)ˣ) : u ^ 4 = 1 := by
  let v : GaussianIntˣ := Units.map gaussIntEquiv.symm.toMonoidHom u
  have hv_mem : (v : GaussianInt) ∈ gUnits := (mem_gUnits_iff (v : GaussianInt)).mpr v.isUnit
  have hv4 : (v : GaussianInt) ^ 4 = 1 := by
    simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with h | h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; apply Zsqrtd.ext <;> simp [gi, pow_succ]
    · rw [h]; apply Zsqrtd.ext <;> simp [gi, pow_succ]
  apply Units.ext
  have hu_eq : (u : 𝓞 QGauss) = gaussIntEquiv (v : GaussianInt) := by
    change (u : 𝓞 QGauss) = gaussIntEquiv (gaussIntEquiv.symm (u : 𝓞 QGauss))
    simp
  rw [Units.val_pow_eq_pow_val, hu_eq, ← map_pow, hv4, map_one, Units.val_one]

/-! ### Part 3: Rational integer split-prime power traces `splitPowerSum` -/

/-- The rational integer `(a + bi)^{8k} + (a - bi)^{8k}`. -/
def splitPowerSum (a b : ℤ) (k : ℕ) : ℤ :=
  ((⟨a, b⟩ : GaussianInt) ^ (8 * k) + (⟨a, -b⟩ : GaussianInt) ^ (8 * k)).re

lemma splitPowerSum_im_zero (a b : ℤ) (k : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (8 * k) + (⟨a, -b⟩ : GaussianInt) ^ (8 * k)).im = 0 := by
  have hstar : star ((⟨a, b⟩ : GaussianInt) ^ (8 * k) + (⟨a, -b⟩ : GaussianInt) ^ (8 * k)) =
      (⟨a, b⟩ : GaussianInt) ^ (8 * k) + (⟨a, -b⟩ : GaussianInt) ^ (8 * k) := by
    rw [star_add, star_pow, star_pow]
    have h1 : star (⟨a, b⟩ : GaussianInt) = ⟨a, -b⟩ := rfl
    have h2 : star (⟨a, -b⟩ : GaussianInt) = ⟨a, b⟩ := by apply Zsqrtd.ext <;> simp
    rw [h1, h2, add_comm]
  have him := congrArg Zsqrtd.im hstar
  change -((⟨a, b⟩ : GaussianInt) ^ (8 * k) + (⟨a, -b⟩ : GaussianInt) ^ (8 * k)).im =
    ((⟨a, b⟩ : GaussianInt) ^ (8 * k) + (⟨a, -b⟩ : GaussianInt) ^ (8 * k)).im at him
  omega

lemma gaussInt_add_pow_eq_intCast (a b : ℤ) (k : ℕ) :
    (⟨a, b⟩ : GaussianInt) ^ (8 * k) + (⟨a, -b⟩ : GaussianInt) ^ (8 * k) =
      (splitPowerSum a b k : GaussianInt) := by
  apply Zsqrtd.ext
  · simp [splitPowerSum]
  · rw [Zsqrtd.im_intCast]
    exact splitPowerSum_im_zero a b k

lemma map_splitPowerSum {R : Type*} [CommRing R] (f : GaussianInt →+* R) (a b : ℤ) (k : ℕ) :
    f ⟨a, b⟩ ^ (8 * k) + f ⟨a, -b⟩ ^ (8 * k) = (splitPowerSum a b k : R) := by
  rw [← map_pow, ← map_pow, ← map_add, gaussInt_add_pow_eq_intCast, map_intCast]

lemma splitPowerSum_complex {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) (k : ℕ) :
    ((splitPowerSum (splitLegA p) (splitLegB p) k : ℝ) : ℂ) =
      ((Real.rpow (p : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ) *
        ((2 * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) := by
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp hmod
  set a0 := splitLegA p
  set b0 := splitLegB p
  set z₁ : GaussianInt := ⟨(a0 : ℤ), (b0 : ℤ)⟩
  set z₂ : GaussianInt := ⟨(b0 : ℤ), (a0 : ℤ)⟩
  set w₁ : GaussianInt := ⟨(a0 : ℤ), -(b0 : ℤ)⟩
  have hw1_rel : z₂ = w₁ * gi := by apply Zsqrtd.ext <;> simp [z₂, w₁, gi]
  have hgn1 : gnorm z₁ = p := by
    have : (gnorm z₁ : ℤ) = (p : ℤ) := by rw [gnorm_eq_int]; dsimp only [z₁]; exact_mod_cast hsq
    exact_mod_cast this
  have hgn2 : gnorm z₂ = p := by
    have : (gnorm z₂ : ℤ) = (p : ℤ) := by
      rw [gnorm_eq_int]; dsimp only [z₂]; exact_mod_cast (by linarith : b0 ^ 2 + a0 ^ 2 = p)
    exact_mod_cast this
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hnorm1 : ‖(z₁ : ℂ)‖ = Real.sqrt (p : ℝ) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : (z₁ : ℂ).re = (a0 : ℝ) := by simp [z₁]
    have him : (z₁ : ℂ).im = (b0 : ℝ) := by simp [z₁]
    rw [hre, him]
    congr 1
    have : (a0 : ℝ) ^ 2 + (b0 : ℝ) ^ 2 = (p : ℝ) := by exact_mod_cast hsq
    linarith
  have hnorm2 : ‖(z₂ : ℂ)‖ = Real.sqrt (p : ℝ) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : (z₂ : ℂ).re = (b0 : ℝ) := by simp [z₂]
    have him : (z₂ : ℂ).im = (a0 : ℝ) := by simp [z₂]
    rw [hre, him]
    congr 1
    have : (a0 : ℝ) ^ 2 + (b0 : ℝ) ^ 2 = (p : ℝ) := by exact_mod_cast hsq
    linarith
  have hz1_ne : (z₁ : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm1; exact (Real.sqrt_pos.mpr hp_pos).ne' hnorm1.symm
  have hz2_ne : (z₂ : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm2; exact (Real.sqrt_pos.mpr hp_pos).ne' hnorm2.symm
  have hpow_sqrt : ((Real.sqrt (p : ℝ) : ℂ)) ^ (8 * k) =
      ((Real.rpow (p : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    change Real.sqrt (p : ℝ) ^ (8 * k) = (p : ℝ) ^ ((4 * k : ℕ) : ℝ)
    rw [Real.rpow_natCast, show 8 * k = 2 * (4 * k) by ring, pow_mul, Real.sq_sqrt hp_pos.le]
  have hz1_pow : (z₁ : ℂ) ^ (8 * k) =
      ((Real.rpow (p : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z₁ := by
    unfold gAngChar gAngCharM gComplexAngCharM
    rw [ite_eq_right hz1_ne, show 4 * (2 * (k : ℤ)) = ((8 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, div_pow, hnorm1, hpow_sqrt]
    have hne : ((Real.rpow (p : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp_pos _).ne'
    field_simp [hne]
  have hz2_pow : (z₂ : ℂ) ^ (8 * k) =
      ((Real.rpow (p : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z₂ := by
    unfold gAngChar gAngCharM gComplexAngCharM
    rw [ite_eq_right hz2_ne, show 4 * (2 * (k : ℤ)) = ((8 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, div_pow, hnorm2, hpow_sqrt]
    have hne : ((Real.rpow (p : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp_pos _).ne'
    field_simp [hne]
  have hw1_pow : (w₁ : ℂ) ^ (8 * k) = (z₂ : ℂ) ^ (8 * k) := by
    have hgi : (gi : ℂ) = Complex.I := by apply Complex.ext <;> simp [gi]
    have hc : (z₂ : ℂ) = (w₁ : ℂ) * Complex.I := by
      have := congrArg (GaussianInt.toComplex : GaussianInt →+* ℂ) hw1_rel
      simpa only [map_mul, hgi] using this
    rw [hc, mul_pow]
    have hI8 : (Complex.I : ℂ) ^ (8 * k) = 1 := by
      rw [pow_mul, show (Complex.I : ℂ) ^ 8 = ((Complex.I ^ 2) ^ 2) ^ 2 by ring, Complex.I_sq]
      norm_num
    rw [hI8, mul_one]
  have hmap := map_splitPowerSum (GaussianInt.toComplex : GaussianInt →+* ℂ) (a0 : ℤ) (b0 : ℤ) k
  change (z₁ : ℂ) ^ (8 * k) + (w₁ : ℂ) ^ (8 * k) = (splitPowerSum a0 b0 k : ℂ) at hmap
  rw [Complex.ofReal_intCast, ← hmap, hw1_pow, hz1_pow, hz2_pow, ← mul_add,
    sum_gAngChar_two_primes k hp hmod]

lemma abs_splitPowerSum_le {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) (k : ℕ) :
    |(splitPowerSum (splitLegA p) (splitLegB p) k : ℝ)| ≤ 2 * (p : ℝ) ^ (4 * k : ℕ) := by
  have hc := congrArg (fun z : ℂ => ‖z‖) (splitPowerSum_complex hp hmod k)
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hc
  have hrp : Real.rpow (p : ℝ) ((4 * k : ℕ) : ℝ) = (p : ℝ) ^ (4 * k : ℕ) := Real.rpow_natCast _ _
  rw [hc, hrp, abs_of_nonneg (by positivity), abs_of_pos zero_lt_two]
  have hcos : |Real.cos (8 * (k : ℝ) * primeAngle p)| ≤ 1 := Real.abs_cos_le_one _
  have hpnn : (0 : ℝ) ≤ (p : ℝ) ^ (4 * k) := by positivity
  nlinarith

/-! ### Part 4: Hensel lift of primitive roots into `ℤ_[ℓ]` and good auxiliary prime `ℓ` -/

lemma padicInt_toZMod_eq_zero_iff_norm_lt_one {ℓ : ℕ} [Fact ℓ.Prime] (x : ℤ_[ℓ]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]

/-- Whenever `m ∣ ℓ - 1`, `ℤ_[ℓ]` contains a primitive `m`-th root of unity. -/
lemma exists_padicInt_primitiveRoot {m ℓ : ℕ} [NeZero m] [Fact ℓ.Prime] (hdvd : m ∣ ℓ - 1) :
    ∃ ζ : ℤ_[ℓ], IsPrimitiveRoot ζ m := by
  have hℓp : ℓ.Prime := Fact.out
  have hm_pos : 0 < m := NeZero.pos m
  have hℓ_sub_pos : 0 < ℓ - 1 := by have := hℓp.two_le; omega
  have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓp]
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod ℓ)ˣ)
  have hord_g : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun y => by
      obtain ⟨k, hk⟩ := hg y; exact ⟨(k : ℤ), by simpa using hk⟩), Nat.card_eq_fintype_card, hcard]
  rcases hdvd with ⟨t, ht⟩
  have ht_pos : 0 < t := by
    by_contra h0; have : t = 0 := by omega
    rw [this, mul_zero] at ht; omega
  set u₀ : (ZMod ℓ)ˣ := g ^ t
  have hord_u₀ : orderOf u₀ = m := by
    rw [orderOf_pow' g ht_pos.ne', hord_g, ht, Nat.gcd_eq_right (dvd_mul_left t m),
      Nat.mul_div_cancel _ ht_pos]
  have hr₀ : IsPrimitiveRoot (u₀ : ZMod ℓ) m := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hord_u₀]
    exact IsPrimitiveRoot.orderOf u₀
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := ℓ)) (u₀ : ZMod ℓ)
  let F : Polynomial ℤ_[ℓ] := X ^ m - 1
  have hFa_mod : PadicInt.toZMod (F.aeval a) = 0 := by
    dsimp only [F]
    simp only [map_sub, map_pow, map_one, Polynomial.aeval_X, ha, hr₀.pow_eq_one, sub_self]
  have hF'_mod : PadicInt.toZMod (F.derivative.aeval a) ≠ 0 := by
    dsimp only [F]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
    simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X, ha]
    have hm_ne : (m : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hℓm
      have hℓ_le : ℓ ≤ m := Nat.le_of_dvd hm_pos hℓm
      have hm_le : m ≤ ℓ - 1 := Nat.le_of_dvd hℓ_sub_pos ⟨t, ht⟩
      omega
    exact mul_ne_zero hm_ne (pow_ne_zero _ (Units.ne_zero u₀))
  have hnorm_Fa : ‖F.aeval a‖ < 1 := (padicInt_toZMod_eq_zero_iff_norm_lt_one _).mp hFa_mod
  have hnorm_F' : ‖F.derivative.aeval a‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp ((padicInt_toZMod_eq_zero_iff_norm_lt_one _).not.mp hF'_mod))
  have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hnorm_F', one_pow]; exact hnorm_Fa
  obtain ⟨ζ, hζ_root, hζ_near, _, _⟩ := hensels_lemma hhensel
  have hζ_pow : ζ ^ m = 1 := by
    dsimp only [F] at hζ_root
    simp only [map_sub, map_pow, map_one, Polynomial.aeval_X] at hζ_root
    exact sub_eq_zero.mp hζ_root
  have hζ_mod : PadicInt.toZMod ζ = (u₀ : ZMod ℓ) := by
    rw [hnorm_F'] at hζ_near
    have hzero : PadicInt.toZMod (ζ - a) = 0 :=
      (padicInt_toZMod_eq_zero_iff_norm_lt_one _).mpr hζ_near
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.trans ha
  refine ⟨ζ, ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hζ_pow, fun d hd => ?_⟩
  have hpow_mod : (u₀ : ZMod ℓ) ^ d = 1 := by
    rw [← hζ_mod, ← map_pow, hd, map_one]
  exact hr₀.dvd_of_pow_eq_one d hpow_mod

/-- Existence of an auxiliary prime `ℓ > max 4 q` with `4 * q.totient ∣ ℓ - 1`. -/
lemma exists_good_prime (q : ℕ) [NeZero q] :
    ∃ ℓ : Nat.Primes, max 4 q < ℓ.val ∧ 4 * q.totient ∣ ℓ.val - 1 := by
  have hq_pos : 0 < q := NeZero.pos q
  have hφ_pos : 0 < q.totient := Nat.totient_pos.mpr hq_pos
  have hM_ne : 4 * q.totient ≠ 0 := by omega
  obtain ⟨ℓ, hℓ_gt, hℓ_prime, hℓ_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max 4 q) hM_ne (Nat.coprime_one_left (4 * q.totient))
  refine ⟨⟨ℓ, hℓ_prime⟩, hℓ_gt, ?_⟩
  change 4 * q.totient ∣ ℓ - 1
  have h1 : 1 ≤ ℓ := hℓ_prime.one_lt.le
  exact (Nat.modEq_iff_dvd' h1).mp hℓ_mod.symm

end

end GaussianNormMinor
