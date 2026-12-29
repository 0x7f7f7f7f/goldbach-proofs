import Mathlib
import Lib.ClassField.Global.ExistenceTheorem
import Lib.ClassField.Global.ArtinMap
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.GaussianFieldBase
-- SPDX-License-Identifier: Apache-2.0

/-!
# `ℓ`-adic Hecke Galois Character on `QGauss = ℚ(i)` via Class Field Theory

Given a prime `ℓ` with `4 ∣ ℓ - 1` and `k : ℕ`:
1. Constructs the `ℓ`-adic embedding `σ_ℓ : QGauss →+* ℚ_[ℓ]` sending `iQ ↦ j_ℓ` (`j_ℓ^2 = -1`),
   its induced finite place `v_ℓ : New.FinPlace QGauss` above `ℓ`, and the continuous completion
   homomorphism `ext_ℓ : New.LocField v_ℓ →+* ℚ_[ℓ]`.
2. Constructs the finite-idele algebraic character `θ_fin : (New.𝔸f QGauss)ˣ →* QGaussˣ`
   sending `x ↦ ∏_v π_v^{log(v(x_v)) * 8k}`, proves `θ_fin (principalIdele y) = y^{-8k}` using
   that `𝓞 QGauss ≃ ℤ[i]` is a PID with unit group of exponent `4`.
3. Applies `New.exists_comp_artinMap` directly into `ℚ_[ℓ]ˣ` to obtain a continuous character
   `μ : Gal(New.Ω / QGauss) →* ℚ_[ℓ]ˣ`, unramified off `ℓ`, whose Frobenius values at every
   split rational prime `p = a^2 + b^2 ≡ 1 (mod 4)` (`p ≠ ℓ`) are `σ_ℓ(a ± bi)^{8k}`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open NumberField IsDedekindDomain Filter WithZero
open GaussianChen

noncomputable section

/-! ### Part 1: `ℓ`-adic embedding `σ_ℓ : QGauss →+* ℚ_[ℓ]` and completion map `ext_ℓ` -/

/-- Chosen square root of `-1` in `ℤ_[ℓ]` when `4 ∣ ℓ - 1`. -/
def padicI {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) : ℤ_[ℓ] :=
  (exists_padicInt_primitiveRoot (m := 4) (ℓ := ℓ) h4).choose ^ 1

lemma padicI_spec {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) :
    padicI h4 ^ 2 = -1 := by
  set ζ : ℤ_[ℓ] := (exists_padicInt_primitiveRoot (m := 4) (ℓ := ℓ) h4).choose
  have hζ : IsPrimitiveRoot ζ 4 := (exists_padicInt_primitiveRoot (m := 4) (ℓ := ℓ) h4).choose_spec
  have h4pow : ζ ^ 4 = 1 := hζ.pow_eq_one
  have h2ne : ζ ^ 2 ≠ 1 := by
    intro h2
    have hdvd := hζ.dvd_of_pow_eq_one 2 h2
    omega
  have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
    calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
      _ = 0 := by rw [h4pow, sub_self]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) h2ne
  · change (ζ ^ 1) ^ 2 = -1
    rw [pow_one]
    exact eq_neg_of_add_eq_zero_left h2

/-- Integral embedding `𝓞 QGauss →+* ℤ_[ℓ]` sending `⟨a, b⟩ ↦ a + b * padicI`. -/
def padicEmbInt {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) : 𝓞 QGauss →+* ℤ_[ℓ] :=
  ({ toFun := fun z : GaussianInt => (z.re : ℤ_[ℓ]) + (z.im : ℤ_[ℓ]) * padicI h4
     map_zero' := by simp
     map_one' := by simp
     map_add' := fun x y => by simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]; ring
     map_mul' := fun x y => by
       simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
       have h := padicI_spec h4
       linear_combination -((x.im : ℤ_[ℓ]) * (y.im : ℤ_[ℓ])) * h } : GaussianInt →+* ℤ_[ℓ]).comp
    gaussIntEquiv.symm.toRingHom

/-- Field embedding `QGauss →+* ℚ_[ℓ]` sending `iQ ↦ (padicI h4 : ℚ_[ℓ])`. -/
def padicEmb {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) : QGauss →+* ℚ_[ℓ] :=
  ((IntermediateField.adjoin.powerBasis isIntegral_iΩ).lift ((padicI h4 : ℚ_[ℓ])) (by
    rw [IntermediateField.adjoin.powerBasis_gen]
    have hmp_gen : minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ iΩ) = minpoly ℚ iΩ :=
      (minpoly.algHom_eq QGauss.val Subtype.val_injective _).symm
    rw [hmp_gen, minpoly_iΩ]
    simp only [map_add, map_pow, map_one, Polynomial.aeval_X]
    have h : ((padicI h4 : ℚ_[ℓ])) ^ 2 = -1 := by
      rw [← PadicInt.coe_pow, padicI_spec h4, PadicInt.coe_neg, PadicInt.coe_one]
    exact add_eq_zero_iff_eq_neg.mpr h)).toRingHom

lemma padicEmb_iQ {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) :
    padicEmb h4 iQ = (padicI h4 : ℚ_[ℓ]) := by
  unfold padicEmb iQ
  exact (IntermediateField.adjoin.powerBasis isIntegral_iΩ).lift_gen _ _

lemma padicEmb_gaussInt {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (z : GaussianInt) :
    padicEmb h4 (gaussIntToQGauss z) = ((padicEmbInt h4 (gaussIntEquiv z) : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  rw [gaussIntToQGauss_apply, map_add, map_mul, map_intCast, map_intCast, padicEmb_iQ]
  unfold padicEmbInt
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  push_cast; rfl

lemma padicEmb_coe_int {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (x : 𝓞 QGauss) :
    padicEmb h4 (x : QGauss) = ((padicEmbInt h4 x : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  obtain ⟨z, rfl⟩ := gaussIntEquiv.surjective x
  exact padicEmb_gaussInt h4 z

/-- The finite place `v_ℓ` of `QGauss` induced by `padicEmbInt h4` above `ℓ`. -/
def padicPlace {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) : New.FinPlace QGauss where
  asIdeal := RingHom.ker (PadicInt.toZMod.comp (padicEmbInt h4))
  isPrime := RingHom.ker_isPrime _
  ne_bot := by
    intro hbot
    have hmem : (ℓ : 𝓞 QGauss) ∈ RingHom.ker (PadicInt.toZMod.comp (padicEmbInt h4)) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, map_natCast, map_natCast, ZMod.natCast_self]
    rw [hbot, Ideal.mem_bot] at hmem
    have hℓ0 : ℓ = 0 := by exact_mod_cast hmem
    exact (Fact.out : ℓ.Prime).ne_zero hℓ0

lemma mem_padicPlace_iff {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (x : 𝓞 QGauss) :
    x ∈ (padicPlace h4).asIdeal ↔ ‖padicEmb h4 (x : QGauss)‖ < 1 := by
  rw [padicEmb_coe_int, PadicInt.norm_coe]
  exact padicInt_toZMod_eq_zero_iff_norm_lt_one (padicEmbInt h4 x)

lemma norm_padicEmb_le_one_of_int {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (x : 𝓞 QGauss) :
    ‖padicEmb h4 (x : QGauss)‖ ≤ 1 := by
  rw [padicEmb_coe_int, PadicInt.norm_coe]
  exact PadicInt.norm_le_one _

lemma prime_gaussIntEquiv {z : GaussianInt} (hz : Prime z) : Prime (gaussIntEquiv z) := by
  refine ⟨fun h0 => hz.ne_zero (gaussIntEquiv.injective (by simpa using h0)),
    fun hu => hz.not_isUnit (by
      rcases hu with ⟨u, hu⟩
      refine isUnit_iff_exists_inv.mpr ⟨gaussIntEquiv.symm u.inv, ?_⟩
      apply gaussIntEquiv.injective
      rw [map_mul, map_one, RingEquiv.apply_symm_apply, ← hu]
      exact u.val_inv),
    fun a b hab => ?_⟩
  obtain ⟨a', rfl⟩ := gaussIntEquiv.surjective a
  obtain ⟨b', rfl⟩ := gaussIntEquiv.surjective b
  have hdvd : z ∣ a' * b' := by
    rcases hab with ⟨c, hc⟩
    obtain ⟨c', rfl⟩ := gaussIntEquiv.surjective c
    exact ⟨c', gaussIntEquiv.injective (by rw [map_mul, map_mul]; exact hc)⟩
  rcases hz.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · left; exact ⟨gaussIntEquiv c, by rw [← map_mul, hc]⟩
  · right; exact ⟨gaussIntEquiv c, by rw [← map_mul, hc]⟩

/-- There is a generator `π_ℓ ∈ 𝓞 QGauss` of `padicPlace h4` with `‖padicEmb h4 π_ℓ‖ = ℓ⁻¹`. -/
lemma exists_uniformizer_padicPlace {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) :
    ∃ π : 𝓞 QGauss, (padicPlace h4).asIdeal = Ideal.span {π} ∧
      ‖padicEmb h4 (π : QGauss)‖ = (ℓ : ℝ)⁻¹ := by
  have hℓp : ℓ.Prime := Fact.out
  have hmod : ℓ % 4 = 1 := by
    rcases h4 with ⟨t, ht⟩
    have h2 := hℓp.two_le
    omega
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hℓp hmod
  set a := splitLegA ℓ
  set b := splitLegB ℓ
  set z₁ : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  set z₂ : GaussianInt := ⟨(a : ℤ), -(b : ℤ)⟩
  set π₁ : 𝓞 QGauss := gaussIntEquiv z₁
  set π₂ : 𝓞 QGauss := gaussIntEquiv z₂
  have hmul : π₁ * π₂ = (ℓ : 𝓞 QGauss) := by
    rw [← map_mul, ← map_natCast gaussIntEquiv]
    congr 1
    apply Zsqrtd.ext
    · simp only [z₁, z₂, Zsqrtd.re_mul, Zsqrtd.re_natCast]
      have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (ℓ : ℤ) := by exact_mod_cast hsq
      nlinarith
    · simp only [z₁, z₂, Zsqrtd.im_mul, Zsqrtd.im_natCast]; ring
  have hmem_prod : π₁ * π₂ ∈ (padicPlace h4).asIdeal := by
    rw [hmul, mem_padicPlace_iff, show ((ℓ : 𝓞 QGauss) : QGauss) = (ℓ : QGauss) from
      map_natCast (algebraMap (𝓞 QGauss) QGauss) ℓ, map_natCast, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓp.one_lt)
  have hnot_both : ¬ (π₁ ∈ (padicPlace h4).asIdeal ∧ π₂ ∈ (padicPlace h4).asIdeal) := by
    rintro ⟨h1, h2⟩
    have hsum : π₁ + π₂ ∈ (padicPlace h4).asIdeal := Ideal.add_mem _ h1 h2
    have hsum_eq : π₁ + π₂ = ((2 * a : ℕ) : 𝓞 QGauss) := by
      rw [← map_add, ← map_natCast gaussIntEquiv]
      congr 1
      apply Zsqrtd.ext <;> simp [z₁, z₂]; ring
    rw [hsum_eq] at hsum
    change PadicInt.toZMod (padicEmbInt h4 ((2 * a : ℕ) : 𝓞 QGauss)) = 0 at hsum
    rw [map_natCast, map_natCast, ZMod.natCast_eq_zero_iff] at hsum
    rcases hℓp.dvd_mul.mp hsum with hd2 | hda
    · have := Nat.le_of_dvd (by norm_num) hd2; omega
    · have ha_pos : 0 < a := by omega
      have ha_lt : a < ℓ := by nlinarith
      have := Nat.le_of_dvd ha_pos hda
      omega
  have hp1 : Prime π₁ := prime_gaussIntEquiv (gaussianInt_prime_of_sq_add_sq hℓp hsq)
  have hp2 : Prime π₂ := prime_gaussIntEquiv (by
    have hconj : Associated z₂ ⟨(b : ℤ), (a : ℤ)⟩ := by
      refine ⟨((mem_gUnits_iff gi).mp (by simp [gUnits])).unit, ?_⟩
      apply Zsqrtd.ext <;> simp [z₂, gi]
    exact (hconj.prime_iff.mpr (gaussianInt_prime_of_sq_add_sq hℓp (by linarith))))
  have hnorm_prod : ‖padicEmb h4 (π₁ : QGauss)‖ * ‖padicEmb h4 (π₂ : QGauss)‖ = (ℓ : ℝ)⁻¹ := by
    rw [← norm_mul, ← map_mul, ← map_mul (algebraMap (𝓞 QGauss) QGauss), hmul,
      map_natCast, map_natCast, Padic.norm_p]
  have hspan_eq : ∀ π : 𝓞 QGauss, Prime π → π ∈ (padicPlace h4).asIdeal →
      (padicPlace h4).asIdeal = Ideal.span {π} := by
    intro π hπ hπmem
    have hmax : (Ideal.span {π}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hπ.irreducible
    have hle : Ideal.span {π} ≤ (padicPlace h4).asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hπmem
    exact (hmax.eq_of_le (padicPlace h4).isPrime.ne_top hle).symm
  rcases (padicPlace h4).isPrime.mem_or_mem hmem_prod with h1 | h2
  · have h2not : π₂ ∉ (padicPlace h4).asIdeal := fun h => hnot_both ⟨h1, h⟩
    have hn2 : ‖padicEmb h4 (π₂ : QGauss)‖ = 1 :=
      le_antisymm (norm_padicEmb_le_one_of_int h4 π₂) (not_lt.mp ((mem_padicPlace_iff h4 π₂).not.mp h2not))
    rw [hn2, mul_one] at hnorm_prod
    exact ⟨π₁, hspan_eq π₁ hp1 h1, hnorm_prod⟩
  · have h1not : π₁ ∉ (padicPlace h4).asIdeal := fun h => hnot_both ⟨h, h2⟩
    have hn1 : ‖padicEmb h4 (π₁ : QGauss)‖ = 1 :=
      le_antisymm (norm_padicEmb_le_one_of_int h4 π₁) (not_lt.mp ((mem_padicPlace_iff h4 π₁).not.mp h1not))
    rw [hn1, one_mul] at hnorm_prod
    exact ⟨π₂, hspan_eq π₂ hp2 h2, hnorm_prod⟩

/-- Exact valuation-to-norm identity: `‖padicEmb h4 z‖ = ℓ ^ (WithZero.log ((padicPlace h4).valuation QGauss z))`. -/
lemma norm_padicEmb_eq_rpow_log {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) {z : QGauss} (hz : z ≠ 0) :
    ‖padicEmb h4 z‖ = (ℓ : ℝ) ^ (WithZero.log ((padicPlace h4).valuation QGauss z)) := by
  have hℓp : ℓ.Prime := Fact.out
  obtain ⟨π, hπ_span, hπ_norm⟩ := exists_uniformizer_padicPlace h4
  have hπ_ne : π ≠ 0 := by
    intro h0; rw [h0, Ideal.span_singleton_zero] at hπ_span; exact (padicPlace h4).ne_bot hπ_span
  have hπ_val : (padicPlace h4).intValuation π = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hπ_ne]
    congr 1; congr 1
    rw [← hπ_span]
    exact_mod_cast (padicPlace h4).prime.irreducible.multiplicity_self
  -- First prove for nonzero integers `x : 𝓞 QGauss`
  have hint_case : ∀ x : 𝓞 QGauss, x ≠ 0 →
      ‖padicEmb h4 (x : QGauss)‖ = (ℓ : ℝ) ^ (WithZero.log ((padicPlace h4).intValuation x)) := by
    intro x hx
    -- Factor out the highest power of `π` dividing `x` via Archimedean bound on `‖padicEmb h4 x‖`
    have hx_emb_ne : padicEmb h4 (x : QGauss) ≠ 0 := by
      intro h0
      have hxQ : (x : QGauss) = 0 := (padicEmb h4).injective (h0.trans (map_zero (padicEmb h4)).symm)
      exact hx (Subtype.ext hxQ)
    have hfin : ∃ n : ℕ, ¬ π ^ (n + 1) ∣ x := by
      have hpos : 0 < ‖padicEmb h4 (x : QGauss)‖ := norm_pos_iff.mpr hx_emb_ne
      have hlt1 : ((ℓ : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓp.one_lt)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hlt1
      refine ⟨N, fun hdvd => ?_⟩
      rcases hdvd with ⟨c, hc⟩
      have hle : ‖padicEmb h4 (x : QGauss)‖ ≤ ((ℓ : ℝ)⁻¹) ^ (N + 1) := by
        have hcoe : (x : QGauss) = (π : QGauss) ^ (N + 1) * (c : QGauss) := by
          rw [hc]
          exact (map_mul (algebraMap (𝓞 QGauss) QGauss) _ _).trans (by rw [map_pow])
        rw [hcoe, map_mul, map_pow, norm_mul, norm_pow, hπ_norm]
        exact mul_le_of_le_one_right (by positivity) (norm_padicEmb_le_one_of_int h4 c)
      have hpow_le : ((ℓ : ℝ)⁻¹) ^ (N + 1) ≤ ((ℓ : ℝ)⁻¹) ^ N := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) hlt1.le
      linarith
    set n : ℕ := Nat.find hfin
    have hnot_succ : ¬ π ^ (n + 1) ∣ x := Nat.find_spec hfin
    have hpow_dvd : π ^ n ∣ x := by
      cases hn : n with
      | zero => simp
      | succ m =>
        by_contra hnot
        have hm_lt : m < n := by omega
        exact Nat.find_min hfin hm_lt hnot
    rcases hpow_dvd with ⟨y, hy⟩
    have hy_not : y ∉ (padicPlace h4).asIdeal := by
      rw [hπ_span, Ideal.mem_span_singleton]
      intro hπy
      rcases hπy with ⟨c, hc⟩
      exact hnot_succ ⟨c, by rw [hy, hc, pow_succ]; ring⟩
    have hy_val : (padicPlace h4).intValuation y = 1 :=
      (padicPlace h4).intValuation_eq_one_iff.mpr hy_not
    have hy_norm : ‖padicEmb h4 (y : QGauss)‖ = 1 :=
      le_antisymm (norm_padicEmb_le_one_of_int h4 y)
        (not_lt.mp ((mem_padicPlace_iff h4 y).not.mp hy_not))
    have hx_val : (padicPlace h4).intValuation x = WithZero.exp (-(n : ℤ)) := by
      rw [hy, map_mul, map_pow, hπ_val, hy_val, mul_one, ← WithZero.exp_nsmul]
      simp
    have hx_norm : ‖padicEmb h4 (x : QGauss)‖ = (ℓ : ℝ) ^ (-(n : ℤ)) := by
      have hcoe : (x : QGauss) = (π : QGauss) ^ n * (y : QGauss) := by
        rw [hy]
        exact (map_mul (algebraMap (𝓞 QGauss) QGauss) _ _).trans (by rw [map_pow])
      rw [hcoe, map_mul, map_pow, norm_mul, norm_pow, hπ_norm, hy_norm, mul_one,
        zpow_neg, zpow_natCast, inv_pow]
    rw [hx_norm, hx_val, WithZero.log_exp]
  -- Extend from `𝓞 QGauss` to fraction field `QGauss`
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 QGauss)) z
  have hb_ne : (b : 𝓞 QGauss) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hb_neQ : ((b : 𝓞 QGauss) : QGauss) ≠ 0 := fun h0 => hb_ne (Subtype.ext h0)
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hab
    exact mul_ne_zero hz hb_neQ hab
  have hzeq : z = (a : QGauss) / ((b : 𝓞 QGauss) : QGauss) := eq_div_of_mul_eq hb_neQ hab
  rw [hzeq, map_div₀, norm_div, map_div₀]
  have hval_a : (padicPlace h4).valuation QGauss (a : QGauss) = (padicPlace h4).intValuation a :=
    (padicPlace h4).valuation_of_algebraMap a
  have hval_b : (padicPlace h4).valuation QGauss ((b : 𝓞 QGauss) : QGauss) =
      (padicPlace h4).intValuation (b : 𝓞 QGauss) :=
    (padicPlace h4).valuation_of_algebraMap (b : 𝓞 QGauss)
  rw [hval_a, hval_b, hint_case a ha_ne, hint_case (b : 𝓞 QGauss) hb_ne]
  have hva_ne : (padicPlace h4).intValuation a ≠ 0 := (padicPlace h4).intValuation_ne_zero a ha_ne
  have hvb_ne : (padicPlace h4).intValuation (b : 𝓞 QGauss) ≠ 0 :=
    (padicPlace h4).intValuation_ne_zero (b : 𝓞 QGauss) hb_ne
  rw [WithZero.log_div hva_ne hvb_ne, zpow_sub₀ (by exact_mod_cast hℓp.ne_zero)]

/-- Continuous extension of `padicEmb h4` to `New.LocField (padicPlace h4) →+* ℚ_[ℓ]`. -/
def padicCompletionEmb {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) :
    New.LocField (padicPlace h4) →+* ℚ_[ℓ] := by
  let f : WithVal ((padicPlace h4).valuation QGauss) →+* ℚ_[ℓ] :=
    (padicEmb h4).comp (WithVal.equiv ((padicPlace h4).valuation QGauss)).toRingHom
  have hf_cont : Continuous f := by
    refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
    change Tendsto f (nhds 0) (nhds (f 0))
    rw [map_zero]
    have hbas := Valued.hasBasis_nhds_zero (R := WithVal ((padicPlace h4).valuation QGauss))
      (WithZero (Multiplicative ℤ))
    rw [hbas.tendsto_iff (Metric.nhds_basis_ball (x := (0 : ℚ_[ℓ])))]
    intro ε hε
    have hℓp : ℓ.Prime := Fact.out
    have hℓ_gt1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓp.one_lt
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hℓ_gt1)
    let y : WithVal ((padicPlace h4).valuation QGauss) := (ℓ : WithVal _) ^ N
    have hy0 : y ≠ 0 := pow_ne_zero N (by exact_mod_cast hℓp.ne_zero)
    have hyv_ne : Valued.v.restrict y ≠ 0 := by
      intro h0
      have h1 : Valued.v y = 0 := by
        rw [← Valuation.embedding_restrict, h0, map_zero]
      exact hy0 ((Valuation.zero_iff _).mp h1)
    refine ⟨Units.mk0 (Valued.v.restrict y) hyv_ne, trivial, ?_⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
    simp only [Metric.mem_ball, dist_zero_right]
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · have hx0' : WithVal.equiv ((padicPlace h4).valuation QGauss) x ≠ 0 := by simpa using hx0
      have hy0' : WithVal.equiv ((padicPlace h4).valuation QGauss) y ≠ 0 := by simpa using hy0
      change ‖padicEmb h4 (WithVal.equiv ((padicPlace h4).valuation QGauss) x)‖ < ε
      rw [norm_padicEmb_eq_rpow_log h4 hx0']
      have hlog_lt : WithZero.log ((padicPlace h4).valuation QGauss (WithVal.equiv _ x)) <
          WithZero.log ((padicPlace h4).valuation QGauss (WithVal.equiv _ y)) := by
        have hvx_ne : (padicPlace h4).valuation QGauss (WithVal.equiv _ x) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hx0'
        have hvy_ne : (padicPlace h4).valuation QGauss (WithVal.equiv _ y) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hy0'
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hvx_ne, WithZero.exp_log hvy_ne]
        exact hx
      have hy_norm : ‖padicEmb h4 (WithVal.equiv ((padicPlace h4).valuation QGauss) y)‖ = ((ℓ : ℝ)⁻¹) ^ N := by
        have hy_eq : WithVal.equiv ((padicPlace h4).valuation QGauss) y = (ℓ : QGauss) ^ N := by
          simp [y]
        rw [hy_eq, map_pow, map_natCast, norm_pow, Padic.norm_p]
      calc (ℓ : ℝ) ^ (WithZero.log ((padicPlace h4).valuation QGauss (WithVal.equiv _ x)))
          ≤ (ℓ : ℝ) ^ (WithZero.log ((padicPlace h4).valuation QGauss (WithVal.equiv _ y))) :=
            zpow_le_zpow_right₀ hℓ_gt1.le hlog_lt.le
        _ = ‖padicEmb h4 (WithVal.equiv ((padicPlace h4).valuation QGauss) y)‖ :=
            (norm_padicEmb_eq_rpow_log h4 hy0').symm
        _ = ((ℓ : ℝ)⁻¹) ^ N := hy_norm
        _ < ε := hN
  exact (UniformSpace.Completion.extensionHom f hf_cont).comp
    (HeightOneSpectrum.adicCompletion.equiv QGauss (padicPlace h4)).toRingHom

lemma continuous_padicCompletionEmb {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) :
    Continuous (padicCompletionEmb h4) := by
  unfold padicCompletionEmb
  exact UniformSpace.Completion.continuous_extension.comp (by fun_prop)

lemma padicCompletionEmb_algebraMap {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (x : QGauss) :
    padicCompletionEmb h4 (algebraMap QGauss (New.LocField (padicPlace h4)) x) = padicEmb h4 x := by
  unfold padicCompletionEmb
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  change UniformSpace.Completion.extensionHom _ _
      ((WithVal.equiv ((padicPlace h4).valuation QGauss)).symm x :
        UniformSpace.Completion (WithVal ((padicPlace h4).valuation QGauss))) = _
  rw [UniformSpace.Completion.extensionHom_coe]
  simp

/-! ### Part 2: Finite-idele character `θ_fin`, `ψ_ℓ`, and CFT Galois avatar `μ` -/

/-- Chosen nonzero principal generator `πGen v : 𝓞 QGauss` of the prime ideal `v.asIdeal`. -/
def πGen (v : New.FinPlace QGauss) : 𝓞 QGauss :=
  Submodule.IsPrincipal.generator v.asIdeal

lemma πGen_span (v : New.FinPlace QGauss) : v.asIdeal = Ideal.span {πGen v} :=
  (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm

lemma πGen_ne_zero (v : New.FinPlace QGauss) : πGen v ≠ 0 := by
  intro h0
  have := πGen_span v
  rw [h0, Ideal.span_singleton_zero] at this
  exact v.ne_bot this

/-- Unit in `QGaussˣ` given by `πGen v`. -/
def πGenU (v : New.FinPlace QGauss) : QGaussˣ :=
  Units.mk0 ((πGen v : 𝓞 QGauss) : QGauss) (fun h0 => πGen_ne_zero v (Subtype.ext h0))

lemma valuation_πGenU_self (v : New.FinPlace QGauss) :
    v.valuation QGauss (πGenU v : QGauss) = WithZero.exp (-1) := by
  change v.valuation QGauss (algebraMap (𝓞 QGauss) QGauss (πGen v)) = _
  rw [v.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (πGen_ne_zero v)]
  congr 1; congr 1
  rw [← πGen_span v]
  exact_mod_cast v.prime.irreducible.multiplicity_self

lemma valuation_πGenU_ne {v w : New.FinPlace QGauss} (hne : w ≠ v) :
    w.valuation QGauss (πGenU v : QGauss) = 1 := by
  change w.valuation QGauss (algebraMap (𝓞 QGauss) QGauss (πGen v)) = 1
  rw [w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
  intro hmem
  have hle : v.asIdeal ≤ w.asIdeal := by
    rw [πGen_span v]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have heq : v.asIdeal = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top hle
  exact hne (HeightOneSpectrum.ext heq.symm)

lemma mulSupport_idele_pow_finite (k : ℕ) (x : (New.𝔸f QGauss)ˣ) :
    (Function.mulSupport (fun v : New.FinPlace QGauss =>
      (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v x).val) * (8 * (k : ℤ))))).Finite := by
  refine (New.finite_setOf_valued_val_ne_one x).subset fun v hv => ?_
  rw [Function.mem_mulSupport] at hv
  rw [Set.mem_ofPred_eq]
  intro h1
  apply hv
  change (πGenU v) ^ (WithZero.log (Valued.v (x.val v)) * (8 * (k : ℤ))) = 1
  rw [h1, WithZero.log_one, zero_mul, zpow_zero]

/-- Finite-idele algebraic character `x ↦ ∏_v π_v^{log(v(x_v)) * 8k}`. -/
def heckeFinIdeleHom (k : ℕ) : (New.𝔸f QGauss)ˣ →* QGaussˣ where
  toFun x := ∏ᶠ v : New.FinPlace QGauss,
    (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v x).val) * (8 * (k : ℤ)))
  map_one' := by
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    simp
  map_mul' x y := by
    have hmul : ∀ v : New.FinPlace QGauss,
        (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (x * y)).val) * (8 * (k : ℤ))) =
        (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v x).val) * (8 * (k : ℤ))) *
        (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v y).val) * (8 * (k : ℤ))) := by
      intro v
      rw [map_mul, Units.val_mul, map_mul]
      have hx_ne : Valued.v (New.ideleAt v x).val ≠ 0 := (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
      have hy_ne : Valued.v (New.ideleAt v y).val ≠ 0 := (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
      rw [WithZero.log_mul hx_ne hy_ne, add_mul, zpow_add]
    simp_rw [hmul]
    exact finprod_mul_distrib (mulSupport_idele_pow_finite k x) (mulSupport_idele_pow_finite k y)

lemma isOpen_ker_heckeFinIdeleHom (k : ℕ) : (heckeFinIdeleHom k).ker.IsOpen := by
  refine Subgroup.isOpen_mono (H₁ := New.idelesUnitOff ∅) ?_ (New.isOpen_idelesUnitOff ∅)
  intro x hx
  rw [MonoidHom.mem_ker]
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  have hv1 : Valued.v (x.val v) = 1 := New.mem_idelesUnitOff.mp hx v (Set.notMem_empty v)
  change (πGenU v) ^ (WithZero.log (Valued.v (x.val v)) * (8 * (k : ℤ))) = 1
  rw [hv1, WithZero.log_one, zero_mul, zpow_zero]

lemma heckeFinIdeleHom_locIdele (k : ℕ) (w : New.FinPlace QGauss) (x : (New.LocField w)ˣ) :
    heckeFinIdeleHom k (New.locIdele w x) =
      (πGenU w) ^ (WithZero.log (Valued.v x.val) * (8 * (k : ℤ))) := by
  unfold heckeFinIdeleHom
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [finprod_eq_single _ w]
  · simp [New.ideleAt_locIdele]
  · intro v hv
    rw [New.ideleAt_locIdele_of_ne hv, Units.val_one, map_one, WithZero.log_one, zero_mul, zpow_zero]

lemma heckeFinIdeleHom_principalIdele (k : ℕ) (y : QGaussˣ) :
    heckeFinIdeleHom k (New.principalIdele y) = y ^ (-(8 * (k : ℤ))) := by
  -- Define `z := y * ∏ᶠ v, (πGenU v)^(log(v(y)))`; its valuation at every `w` is `1`
  have hfin1 : (Function.mulSupport (fun v : New.FinPlace QGauss =>
      (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (New.principalIdele y)).val)))).Finite := by
    refine (New.finite_setOf_valued_val_ne_one (New.principalIdele y)).subset fun v hv => ?_
    rw [Function.mem_mulSupport] at hv; rw [Set.mem_ofPred_eq]
    intro h1; apply hv
    change (πGenU v) ^ (WithZero.log (Valued.v ((New.principalIdele y).val v))) = 1
    rw [h1, WithZero.log_one, zpow_zero]
  set prod1 : QGaussˣ := ∏ᶠ v : New.FinPlace QGauss,
    (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (New.principalIdele y)).val))
  set u : QGaussˣ := y * prod1
  have hval_u : ∀ w : New.FinPlace QGauss, w.valuation QGauss (u : QGauss) = 1 := by
    intro w
    have hprod_val : w.valuation QGauss (prod1 : QGauss) =
        ∏ᶠ v : New.FinPlace QGauss,
          w.valuation QGauss (((πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (New.principalIdele y)).val)) : QGaussˣ) : QGauss) := by
      -- Pull `w.valuation` through finite product
      let S := hfin1.toFinset
      have heq1 : prod1 = ∏ v ∈ S,
          (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (New.principalIdele y)).val)) :=
        finprod_eq_prod_of_mulSupport_subset _ fun v hv => hfin1.mem_toFinset.mpr hv
      rw [heq1]
      change w.valuation QGauss (Units.coeHom QGauss (∏ v ∈ S,
          (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (New.principalIdele y)).val)))) = _
      rw [map_prod, map_prod]
      symm
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      rw [Function.mem_mulSupport] at hv
      refine hfin1.mem_toFinset.mpr (Function.mem_mulSupport.mpr fun h1 => hv ?_)
      rw [h1, Units.val_one, map_one]
    have hsingle : ∏ᶠ v : New.FinPlace QGauss,
        w.valuation QGauss (((πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (New.principalIdele y)).val)) : QGaussˣ) : QGauss) =
        (w.valuation QGauss (y : QGauss))⁻¹ := by
      rw [finprod_eq_single _ w]
      · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, valuation_πGenU_self]
        have hvy : Valued.v (New.ideleAt w (New.principalIdele y)).val = w.valuation QGauss (y : QGauss) := by
          change Valued.v (algebraMap QGauss (New.LocField w) (y : QGauss)) = _
          exact New.v_algebraMap_eq_valuation (y : QGauss)
        rw [hvy, ← WithZero.exp_zsmul]
        have hne : w.valuation QGauss (y : QGauss) ≠ 0 := (Valuation.ne_zero_iff _).mpr (Units.ne_zero y)
        rw [show WithZero.log (w.valuation QGauss (y : QGauss)) • (-1 : ℤ) =
          -(WithZero.log (w.valuation QGauss (y : QGauss))) by simp, WithZero.exp_neg, WithZero.exp_log hne]
      · intro v hv
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, valuation_πGenU_ne hv.symm, one_zpow]
    dsimp only [u]
    rw [Units.val_mul, map_mul, hprod_val, hsingle,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr (Units.ne_zero y))]
  -- Therefore `u` and `u⁻¹` are both integral, so `u ∈ (𝓞 QGauss)ˣ` and `u^4 = 1`
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 QGauss) QGauss (u : QGauss)
    fun w => (hval_u w).le
  obtain ⟨r', hr'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 QGauss) QGauss
    ((u⁻¹ : QGaussˣ) : QGauss) fun w => by
      have h1 : w.valuation QGauss ((u⁻¹ : QGaussˣ) : QGauss) = (w.valuation QGauss (u : QGauss))⁻¹ := by
        rw [Units.val_inv_eq_inv_val, map_inv₀]
      rw [h1, hval_u w, inv_one]
  let uO : (𝓞 QGauss)ˣ :=
    { val := r
      inv := r'
      val_inv := Subtype.ext (by
        change (algebraMap (𝓞 QGauss) QGauss) (r * r') = (1 : QGauss)
        rw [map_mul, hr, hr']
        exact u.val_inv)
      inv_val := Subtype.ext (by
        change (algebraMap (𝓞 QGauss) QGauss) (r' * r) = (1 : QGauss)
        rw [map_mul, hr', hr]
        exact u.inv_val) }
  have hu4 : u ^ 4 = 1 := by
    have h4 := congrArg (fun x : (𝓞 QGauss)ˣ => ((x : 𝓞 QGauss) : QGauss))
      (ringOfIntegers_QGauss_unit_pow_four uO)
    apply Units.ext
    change (u : QGauss) ^ 4 = 1
    have hr4 : ((uO ^ 4 : (𝓞 QGauss)ˣ) : QGauss) = (r : QGauss) ^ 4 := by
      change (algebraMap (𝓞 QGauss) QGauss) (r ^ 4) = _; rw [map_pow]
    rw [← hr, ← hr4]
    exact h4
  have hu8k : u ^ (8 * k) = 1 := by
    rw [show 8 * k = 4 * (2 * k) by ring, pow_mul, hu4, one_pow]
  have hprod_pow : prod1 ^ (8 * k) = heckeFinIdeleHom k (New.principalIdele y) := by
    let S := hfin1.toFinset
    have heq1 : prod1 = ∏ v ∈ S,
        (πGenU v) ^ (WithZero.log (Valued.v (New.ideleAt v (New.principalIdele y)).val)) :=
      finprod_eq_prod_of_mulSupport_subset _ fun v hv => hfin1.mem_toFinset.mpr hv
    rw [heq1, ← Finset.prod_pow]
    unfold heckeFinIdeleHom
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    symm
    refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_).trans (Finset.prod_congr rfl fun v _ => ?_)
    · rw [Function.mem_mulSupport] at hv
      refine hfin1.mem_toFinset.mpr (Function.mem_mulSupport.mpr fun h1 => hv ?_)
      rw [zpow_mul, h1, one_zpow]
    · rw [← zpow_natCast, ← zpow_mul]
      push_cast; rfl
  have hmul_eq : y ^ (8 * k) * heckeFinIdeleHom k (New.principalIdele y) = 1 := by
    rw [← hprod_pow, ← mul_pow]; exact hu8k
  rw [zpow_neg, show ((8 * (k : ℤ)) : ℤ) = ((8 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  exact eq_inv_of_mul_eq_one_right hmul_eq

/-- Continuous idele character `ψ_ℓ : (New.𝔸f QGauss)ˣ →* ℚ_[ℓ]ˣ` trivial on `QGaussˣ`. -/
def heckePadicIdeleHom {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ) :
    (New.𝔸f QGauss)ˣ →* ℚ_[ℓ]ˣ :=
  ((Units.map (padicEmb h4).toMonoidHom).comp (heckeFinIdeleHom k)) *
    (((Units.map (padicCompletionEmb h4).toMonoidHom).comp (New.ideleAt (padicPlace h4))) ^ (8 * (k : ℤ)))

lemma continuous_heckePadicIdeleHom {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ) :
    Continuous (heckePadicIdeleHom h4 k) := by
  unfold heckePadicIdeleHom
  refine Continuous.mul ?_ ?_
  · rw [continuous_def]
    intro U _
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hker_open : IsOpen ((heckeFinIdeleHom k).ker : Set (New.𝔸f QGauss)ˣ) :=
      isOpen_ker_heckeFinIdeleHom k
    have hcoset_open : IsOpen ((x * ·) '' ((heckeFinIdeleHom k).ker : Set (New.𝔸f QGauss)ˣ)) :=
      (isOpenMap_mul_left x) _ hker_open
    have hx_mem : x ∈ (x * ·) '' ((heckeFinIdeleHom k).ker : Set (New.𝔸f QGauss)ˣ) :=
      ⟨1, Subgroup.one_mem _, mul_one x⟩
    refine Filter.mem_of_superset (hcoset_open.mem_nhds hx_mem) ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_preimage, MonoidHom.comp_apply, map_mul, MonoidHom.mem_ker.mp hy, map_one, mul_one]
    exact hx
  · have h1 : Continuous (fun x : (New.𝔸f QGauss)ˣ =>
        Units.map (padicCompletionEmb h4).toMonoidHom (New.ideleAt (padicPlace h4) x)) :=
      ((continuous_padicCompletionEmb h4).units_map).comp (New.continuous_ideleAt (padicPlace h4))
    exact h1.zpow (8 * (k : ℤ))

lemma heckePadicIdeleHom_principalIdele {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ)
    (y : QGaussˣ) : heckePadicIdeleHom h4 k (New.principalIdele y) = 1 := by
  unfold heckePadicIdeleHom
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, heckeFinIdeleHom_principalIdele, map_zpow,
    MonoidHom.zpow_apply, MonoidHom.comp_apply]
  have hext : Units.map (padicCompletionEmb h4).toMonoidHom
      (New.ideleAt (padicPlace h4) (New.principalIdele y)) =
      Units.map (padicEmb h4).toMonoidHom y := by
    apply Units.ext
    change padicCompletionEmb h4 (algebraMap QGauss (New.LocField (padicPlace h4)) (y : QGauss)) =
      padicEmb h4 (y : QGauss)
    exact padicCompletionEmb_algebraMap h4 (y : QGauss)
  rw [hext, zpow_neg, inv_mul_cancel]

/-- Existence of the continuous `ℓ`-adic Hecke Galois character `μ : Gal(New.Ω / QGauss) →* ℚ_[ℓ]ˣ`. -/
lemma exists_heckePadicAvatar {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ) :
    ∃ μ : Gal(New.Ω/QGauss) →* ℚ_[ℓ]ˣ, Continuous μ ∧
      ∀ (x : (New.𝔸f QGauss)ˣ) (g : Gal(New.Ω/QGauss)),
        New.artinMap Gal(New.Ω/QGauss) x = ⟦g⟧ → μ g = heckePadicIdeleHom h4 k x :=
  New.exists_comp_artinMap Gal(New.Ω/QGauss) (heckePadicIdeleHom h4 k)
    (continuous_heckePadicIdeleHom h4 k) (heckePadicIdeleHom_principalIdele h4 k)

/-- Chosen continuous `ℓ`-adic Hecke Galois character `μ : Gal(New.Ω / QGauss) →* ℚ_[ℓ]ˣ`. -/
def heckeAvatar {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ) :
    Gal(New.Ω/QGauss) →* ℚ_[ℓ]ˣ :=
  (exists_heckePadicAvatar h4 k).choose

lemma continuous_heckeAvatar {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ) :
    Continuous (heckeAvatar h4 k) :=
  (exists_heckePadicAvatar h4 k).choose_spec.1

lemma heckeAvatar_artinMap {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ)
    {x : (New.𝔸f QGauss)ˣ} {g : Gal(New.Ω/QGauss)}
    (hg : New.artinMap Gal(New.Ω/QGauss) x = ⟦g⟧) :
    heckeAvatar h4 k g = heckePadicIdeleHom h4 k x :=
  (exists_heckePadicAvatar h4 k).choose_spec.2 x g hg

/-! ### Part 3: Unramifiedness off `ℓ` and Frobenius evaluation at split primes -/

lemma heckeAvatar_localArtin_ne {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ)
    {A : New.ClosurePlace} {w : New.FinPlace QGauss} (hA : New.IsPlaceOver A w)
    (hw : w ≠ padicPlace h4) {x : (New.LocField w)ˣ} {g : New.decompGroup Gal(New.Ω/QGauss) A}
    (hg : New.localArtin Gal(New.Ω/QGauss) A w x = ⟦g⟧) :
    heckeAvatar h4 k g.val =
      (Units.map (padicEmb h4).toMonoidHom (πGenU w)) ^
        (WithZero.log (Valued.v x.val) * (8 * (k : ℤ))) := by
  have hart : New.artinMap Gal(New.Ω/QGauss) (New.locIdele w x) = ⟦g.val⟧ := by
    rw [New.artinMap_locIdele]
    exact hA.artinAt_eq_of_localArtin_eq hg
  rw [heckeAvatar_artinMap h4 k hart]
  unfold heckePadicIdeleHom
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, heckeFinIdeleHom_locIdele, map_zpow,
    MonoidHom.zpow_apply, MonoidHom.comp_apply, New.ideleAt_locIdele_of_ne hw.symm,
    map_one, one_zpow, mul_one]

lemma heckeAvatar_inertia_eq_one {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ)
    {p : ℕ} [Fact p.Prime] (hpℓ : p ≠ ℓ) {A : New.ClosurePlace}
    (hAp : A.valuation (p : New.Ω) < 1) {g : Gal(New.Ω/QGauss)}
    (hg : g ∈ New.inertiaGroup Gal(New.Ω/QGauss) A) :
    heckeAvatar h4 k g = 1 := by
  have hp_ne : (p : New.Ω) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨w, hAw⟩ := New.exists_isPlaceOver_of_val_ne_one QGauss hp_ne hAp.ne
  have hw_ne : w ≠ padicPlace h4 := by
    intro heq
    subst heq
    have hp_mem : (p : 𝓞 QGauss) ∈ (padicPlace h4).asIdeal :=
      (hAw (p : 𝓞 QGauss)).mp (by simpa using hAp)
    change PadicInt.toZMod (padicEmbInt h4 (p : 𝓞 QGauss)) = 0 at hp_mem
    rw [map_natCast, map_natCast, ZMod.natCast_eq_zero_iff] at hp_mem
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mp hp_mem).symm
  obtain ⟨x, hx1, hloc⟩ := hAw.exists_localArtin_eq_of_mem_inertiaGroup hg
  have h := heckeAvatar_localArtin_ne h4 k hAw hw_ne hloc
  rw [hx1, WithZero.log_one, zero_mul, zpow_zero] at h
  exact h

/-- For a split prime `p = a^2 + b^2 ≡ 1 (mod 4)` (`p ≠ ℓ`), any `A` over `p`, and `g : Gal(Ω/QGauss)`
with `IsFrob A p g`, `heckeAvatar h4 k g` equals `padicEmb h4 (a ± bi)^{8k}` according to which of
`(a + bi)` or `(a - bi)` lies under `A`. -/
lemma heckeAvatar_frob_split {ℓ : ℕ} [Fact ℓ.Prime] (h4 : 4 ∣ ℓ - 1) (k : ℕ)
    {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) (hpℓ : p ≠ ℓ)
    {A : New.ClosurePlace} (hAp : A.valuation (p : New.Ω) < 1)
    {g : Gal(New.Ω/QGauss)} (hg : New.IsFrob A p g) :
    let π₁ : 𝓞 QGauss := gaussIntEquiv ⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩
    let π₂ : 𝓞 QGauss := gaussIntEquiv ⟨(splitLegA p : ℤ), -(splitLegB p : ℤ)⟩
    (A.valuation ((π₁ : QGauss) : New.Ω) < 1 ∧
      (heckeAvatar h4 k g : ℚ_[ℓ]) = padicEmb h4 (π₁ : QGauss) ^ (8 * k)) ∨
    (A.valuation ((π₂ : QGauss) : New.Ω) < 1 ∧
      (heckeAvatar h4 k g : ℚ_[ℓ]) = padicEmb h4 (π₂ : QGauss) ^ (8 * k)) := by
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp hmod
  set a := splitLegA p
  set b := splitLegB p
  set z₁ : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  set z₂ : GaussianInt := ⟨(a : ℤ), -(b : ℤ)⟩
  set π₁ : 𝓞 QGauss := gaussIntEquiv z₁
  set π₂ : 𝓞 QGauss := gaussIntEquiv z₂
  have hp_ne : (p : New.Ω) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨w, hAw⟩ := New.exists_isPlaceOver_of_val_ne_one QGauss hp_ne hAp.ne
  have hw_ne : w ≠ padicPlace h4 := by
    intro heq; subst heq
    have hp_mem : (p : 𝓞 QGauss) ∈ (padicPlace h4).asIdeal :=
      (hAw (p : 𝓞 QGauss)).mp (by simpa using hAp)
    change PadicInt.toZMod (padicEmbInt h4 (p : 𝓞 QGauss)) = 0 at hp_mem
    rw [map_natCast, map_natCast, ZMod.natCast_eq_zero_iff] at hp_mem
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) hp).mp hp_mem).symm
  have hmul : π₁ * π₂ = (p : 𝓞 QGauss) := by
    rw [← map_mul, ← map_natCast gaussIntEquiv]
    congr 1
    apply Zsqrtd.ext
    · simp only [z₁, z₂, Zsqrtd.re_mul, Zsqrtd.re_natCast]
      have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hsq
      nlinarith
    · simp only [z₁, z₂, Zsqrtd.im_mul, Zsqrtd.im_natCast]; ring
  have hp1 : Prime π₁ := prime_gaussIntEquiv (gaussianInt_prime_of_sq_add_sq hp hsq)
  have hp2 : Prime π₂ := prime_gaussIntEquiv (by
    have hconj : Associated z₂ ⟨(b : ℤ), (a : ℤ)⟩ := by
      refine ⟨((mem_gUnits_iff gi).mp (by simp [gUnits])).unit, ?_⟩
      apply Zsqrtd.ext <;> simp [z₂, gi]
    exact hconj.prime_iff.mpr (gaussianInt_prime_of_sq_add_sq hp (by linarith)))
  -- Helper: if `w.asIdeal = Ideal.span {π}` with `π` prime of norm `p`, then `w.q = p` and `μ g = padicEmb π^{8k}`
  have heval_of_span : ∀ π : 𝓞 QGauss, Prime π → w.asIdeal = Ideal.span {π} →
      (∀ z : GaussianInt, gaussIntEquiv z = π → gnorm z = p) →
      (heckeAvatar h4 k g : ℚ_[ℓ]) = padicEmb h4 (π : QGauss) ^ (8 * k) := by
    intro π hπ hspan hgn
    -- Compute `w.q = p`: `w.asIdeal.absNorm = |(Algebra.norm ℚ π)| = p`
    have hwq : w.q = p := by
      change w.asIdeal.absNorm = p
      rw [hspan]
      obtain ⟨z, hz⟩ := gaussIntEquiv.surjective π
      have hgnz : gnorm z = p := hgn z hz
      -- `Ideal.absNorm (Ideal.span {π}) = Int.natAbs (Algebra.norm ℤ π)`
      rw [Ideal.absNorm_span_singleton]
      -- Compute `Algebra.norm ℤ π` directly via `π * conj π = p`
      have hbar_mul : (gaussIntEquiv z) * (gaussIntEquiv ⟨z.re, -z.im⟩) = (p : 𝓞 QGauss) := by
        rw [← map_mul, ← map_natCast gaussIntEquiv]
        congr 1
        apply Zsqrtd.ext
        · simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast]
          have : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
          rw [hgnz] at this; linarith
        · simp only [Zsqrtd.im_mul, Zsqrtd.im_natCast]; ring
      -- In `QGauss`, `Algebra.norm ℚ (r + s iQ) = r^2 + s^2`, so `Algebra.norm ℤ π = p`
      have hnorm_rat : Algebra.norm ℚ (π : QGauss) = (p : ℚ) := by
        let hpb := IntermediateField.adjoin.powerBasis isIntegral_iΩ
        have htr : Algebra.norm ℚ (gaussIntToQGauss z) = (z.re : ℚ) ^ 2 + (z.im : ℚ) ^ 2 := by
          rw [Algebra.norm_eq_matrix_det hpb.basis]
          -- Compute 2×2 determinant of multiplication by `z.re + z.im * iQ` in basis `{1, iQ}`
          have hdim : hpb.dim = 2 := by have := hpb.finrank; rw [finrank_QGauss] at this; exact this.symm
          let e : Fin hpb.dim ≃ Fin 2 := finCongr hdim
          rw [← Matrix.det_reindex_self e]
          rw [Matrix.det_fin_two]
          have h0 : hpb.basis (e.symm 0) = 1 := by simp [PowerBasis.coe_basis, e]
          have h1 : hpb.basis (e.symm 1) = iQ := by
            simp [PowerBasis.coe_basis, e, iQ, hpb]
          have hb00 : hpb.basis.repr 1 (e.symm 0) = 1 := by rw [← h0, hpb.basis.repr_self]; simp
          have hb01 : hpb.basis.repr 1 (e.symm 1) = 0 := by rw [← h0, hpb.basis.repr_self]; simp
          have hb10 : hpb.basis.repr iQ (e.symm 0) = 0 := by rw [← h1, hpb.basis.repr_self]; simp
          have hb11 : hpb.basis.repr iQ (e.symm 1) = 1 := by rw [← h1, hpb.basis.repr_self]; simp
          have hrepr1 : hpb.basis.repr (gaussIntToQGauss z) =
              (z.re : ℚ) • hpb.basis.repr 1 + (z.im : ℚ) • hpb.basis.repr iQ := by
            have hdecomp : gaussIntToQGauss z = (z.re : ℚ) • (1 : QGauss) + (z.im : ℚ) • iQ := by
              rw [gaussIntToQGauss_apply, Algebra.smul_def, Algebra.smul_def, mul_one, eq_ratCast, eq_ratCast]
              push_cast; rfl
            rw [hdecomp, map_add, map_smul, map_smul]
          have hrepr2 : hpb.basis.repr (gaussIntToQGauss z * iQ) =
              (-(z.im : ℚ)) • hpb.basis.repr 1 + (z.re : ℚ) • hpb.basis.repr iQ := by
            have hdecomp : gaussIntToQGauss z * iQ =
                (-(z.im : ℚ)) • (1 : QGauss) + (z.re : ℚ) • iQ := by
              rw [gaussIntToQGauss_apply, add_mul, mul_assoc, ← sq, iQ_sq,
                Algebra.smul_def, Algebra.smul_def, mul_one, eq_ratCast, eq_ratCast]
              push_cast; ring
            rw [hdecomp, map_add, map_smul, map_smul]
          have hc00 : (Algebra.leftMulMatrix hpb.basis (gaussIntToQGauss z)) (e.symm 0) (e.symm 0) = (z.re : ℚ) := by
            rw [Algebra.leftMulMatrix_eq_repr_mul, h0, mul_one, hrepr1]; simp [hb00, hb10]
          have hc10 : (Algebra.leftMulMatrix hpb.basis (gaussIntToQGauss z)) (e.symm 1) (e.symm 0) = (z.im : ℚ) := by
            rw [Algebra.leftMulMatrix_eq_repr_mul, h0, mul_one, hrepr1]; simp [hb01, hb11]
          have hc01 : (Algebra.leftMulMatrix hpb.basis (gaussIntToQGauss z)) (e.symm 0) (e.symm 1) = -(z.im : ℚ) := by
            rw [Algebra.leftMulMatrix_eq_repr_mul, h1, hrepr2]; simp [hb00, hb10]
          have hc11 : (Algebra.leftMulMatrix hpb.basis (gaussIntToQGauss z)) (e.symm 1) (e.symm 1) = (z.re : ℚ) := by
            rw [Algebra.leftMulMatrix_eq_repr_mul, h1, hrepr2]; simp [hb01, hb11]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc00, hc10, hc01, hc11]
          ring
        have hcoe : (π : QGauss) = gaussIntToQGauss z := by rw [← hz]; rfl
        rw [hcoe, htr]
        have hgn_int : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
        rw [hgnz] at hgn_int
        exact_mod_cast hgn_int.symm
      have hnorm_int : Algebra.norm ℤ π = (p : ℤ) := by
        have hcoe := Algebra.coe_norm_int π
        rw [hnorm_rat] at hcoe
        exact_mod_cast hcoe
      rw [hnorm_int]; simp
    -- Now apply `exists_localArtin_eq_of_isFrob` to `g⁻¹`!
    have hginv : New.IsFrob A w.q (g⁻¹)⁻¹ := by rw [inv_inv, hwq]; exact hg
    obtain ⟨x, hx_val, hloc⟩ := hAw.exists_localArtin_eq_of_isFrob hginv
    have hμ_inv := heckeAvatar_localArtin_ne h4 k hAw hw_ne hloc
    rw [hx_val, WithZero.log_exp, neg_one_mul, zpow_neg] at hμ_inv
    have hμ_g : heckeAvatar h4 k g = (Units.map (padicEmb h4).toMonoidHom (πGenU w)) ^ (8 * k) := by
      have h1 : (heckeAvatar h4 k g)⁻¹ = ((Units.map (padicEmb h4).toMonoidHom (πGenU w)) ^ (8 * k))⁻¹ := by
        rw [← map_inv, hμ_inv, show (8 * (k : ℤ)) = ((8 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact inv_inj.mp h1
    -- Since `Ideal.span {πGen w} = w.asIdeal = Ideal.span {π}`, `πGen w = u * π` with `u^4 = 1`
    have hass : Associated (πGen w) π := Ideal.span_singleton_eq_span_singleton.mp ((πGen_span w).symm.trans hspan)
    rcases hass with ⟨u, hu⟩
    have hu8k : u ^ (8 * k) = 1 := by
      rw [show 8 * k = 4 * (2 * k) by ring, pow_mul, ringOfIntegers_QGauss_unit_pow_four u, one_pow]
    have hpow_eq : ((πGen w : QGauss) : QGauss) ^ (8 * k) = (π : QGauss) ^ (8 * k) := by
      have h1 : (πGen w : 𝓞 QGauss) ^ (8 * k) = π ^ (8 * k) := by
        rw [← hu, mul_pow, ← Units.val_pow_eq_pow_val, hu8k, Units.val_one, mul_one]
      simpa using congrArg (algebraMap (𝓞 QGauss) QGauss) h1
    have hval := congrArg Units.val hμ_g
    simp only [Units.val_pow_eq_pow_val, Units.coe_map] at hval
    rw [hval]
    change (padicEmb h4 (πGen w : QGauss)) ^ (8 * k) = (padicEmb h4 (π : QGauss)) ^ (8 * k)
    rw [← map_pow, hpow_eq, map_pow]
  have hp_mem : (p : 𝓞 QGauss) ∈ w.asIdeal := (hAw (p : 𝓞 QGauss)).mp (by simpa using hAp)
  rw [← hmul] at hp_mem
  rcases w.isPrime.mem_or_mem hp_mem with h1 | h2
  · left
    have hspan : w.asIdeal = Ideal.span {π₁} :=
      ((PrincipalIdealRing.isMaximal_of_irreducible hp1.irreducible).eq_of_le w.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr h1)).symm
    refine ⟨(hAw π₁).mpr h1, heval_of_span π₁ hp1 hspan fun z hz => ?_⟩
    have : z = z₁ := gaussIntEquiv.injective hz
    subst this
    have : (gnorm z₁ : ℤ) = (p : ℤ) := by rw [gnorm_eq_int]; dsimp only [z₁]; exact_mod_cast hsq
    exact_mod_cast this
  · right
    have hspan : w.asIdeal = Ideal.span {π₂} :=
      ((PrincipalIdealRing.isMaximal_of_irreducible hp2.irreducible).eq_of_le w.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr h2)).symm
    refine ⟨(hAw π₂).mpr h2, heval_of_span π₂ hp2 hspan fun z hz => ?_⟩
    have : z = z₂ := gaussIntEquiv.injective hz
    subst this
    have : (gnorm z₂ : ℤ) = (p : ℤ) := by
      rw [gnorm_eq_int]; dsimp only [z₂]; simp only [neg_sq]; exact_mod_cast hsq
    exact_mod_cast this

end

end GaussianNormMinor
