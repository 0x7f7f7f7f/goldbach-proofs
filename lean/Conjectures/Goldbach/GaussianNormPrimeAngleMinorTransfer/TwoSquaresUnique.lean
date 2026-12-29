import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Defs
-- SPDX-License-Identifier: Apache-2.0

/-!
# Unique Two-Squares Representation and Gaussian Prime Angle Bridge

For every rational prime `p ≡ 1 (mod 4)`, establishes:
1. Existence and uniqueness of `(a, b) : ℕ × ℕ` with `1 ≤ b < a` and `a ^ 2 + b ^ 2 = p`.
2. Simplification of `aWeight X p` to `bump ((Real.arctan (b / a) - π / 8) / delta X)`.
3. Identification of the two primary Gaussian primes of norm `p` as `⟨a, b⟩` and `⟨b, a⟩`,
   and the exact identity relating `heckePrimeSum k X α` to
   `∑ p ∈ PSet X, log p * cos(8 k θ_p) * phase α p`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Finset GaussianChen Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-- If `a^2 + b^2 = p` with `p` prime, then `⟨a, b⟩ : GaussianInt` is prime in `ℤ[i]`. -/
lemma gaussianInt_prime_of_sq_add_sq {p a b : ℕ} (hp : p.Prime) (heq : a ^ 2 + b ^ 2 = p) :
    Prime (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) := by
  let z : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hgn : gnorm z = p := by
    have h1 : (gnorm z : ℤ) = (p : ℤ) := by
      rw [gnorm_eq_int]
      dsimp only [z]
      exact_mod_cast heq
    exact_mod_cast h1
  have hirr : Irreducible z := by
    refine ⟨?_, ?_⟩
    · rw [isUnit_iff_gnorm_eq_one, hgn]
      exact hp.ne_one
    · intro x y hxy
      have hm : gnorm x * gnorm y = p := by
        rw [← gnorm_mul, ← hxy, hgn]
      have hdvd : gnorm x ∣ p := ⟨gnorm y, hm.symm⟩
      rcases hp.eq_one_or_self_of_dvd (gnorm x) hdvd with hx1 | hxp
      · exact Or.inl ((isUnit_iff_gnorm_eq_one x).mpr hx1)
      · have hy1 : gnorm y = 1 := by
          rw [hxp] at hm
          have hp0 : 0 < p := hp.pos
          nlinarith
        exact Or.inr ((isUnit_iff_gnorm_eq_one y).mpr hy1)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- Existence of `(a, b)` with `1 ≤ b < a` and `a ^ 2 + b ^ 2 = p` for prime `p ≡ 1 (mod 4)`. -/
lemma exists_two_squares_ordered {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    ∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ a ≤ p ∧ a ^ 2 + b ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hx0 : x ≠ 0 := by
    intro hx
    subst hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hxy
    have hsq : y * y = p := by simpa [sq] using hxy
    have hdvd : y ∣ p := ⟨y, hsq.symm⟩
    rcases hp.eq_one_or_self_of_dvd y hdvd with hy1 | hyp
    · rw [hy1] at hsq; exact hp.ne_one (by simpa using hsq.symm)
    · have hp1 : 1 < p := hp.one_lt
      rw [hyp] at hsq; nlinarith
  have hy0 : y ≠ 0 := by
    intro hy
    subst hy
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hxy
    have hsq : x * x = p := by simpa [sq] using hxy
    have hdvd : x ∣ p := ⟨x, hsq.symm⟩
    rcases hp.eq_one_or_self_of_dvd x hdvd with hx1 | hxp
    · rw [hx1] at hsq; exact hp.ne_one (by simpa using hsq.symm)
    · have hp1 : 1 < p := hp.one_lt
      rw [hxp] at hsq; nlinarith
  have hne : x ≠ y := by
    intro h
    subst h
    have h2 : 2 * x ^ 2 = p := by linarith
    have h2dvd : 2 ∣ p := ⟨x ^ 2, h2.symm⟩
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd |>.symm
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨y, x, by omega, hlt, ?_, by linarith⟩
    nlinarith
  · refine ⟨x, y, by omega, hgt, ?_, hxy⟩
    nlinarith

/-- Uniqueness of `(a, b)` with `1 ≤ b < a` and `a ^ 2 + b ^ 2 = p` for prime `p`. -/
lemma unique_two_squares_ordered {p a₁ b₁ a₂ b₂ : ℕ} (hp : p.Prime)
    (h1 : 1 ≤ b₁ ∧ b₁ < a₁ ∧ a₁ ^ 2 + b₁ ^ 2 = p)
    (h2 : 1 ≤ b₂ ∧ b₂ < a₂ ∧ a₂ ^ 2 + b₂ ^ 2 = p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let z₁ : GaussianInt := ⟨(a₁ : ℤ), (b₁ : ℤ)⟩
  let z₂ : GaussianInt := ⟨(a₂ : ℤ), (b₂ : ℤ)⟩
  let w₂ : GaussianInt := ⟨(a₂ : ℤ), -(b₂ : ℤ)⟩
  have hz₁p : Prime z₁ := gaussianInt_prime_of_sq_add_sq hp h1.2.2
  have hz₂p : Prime z₂ := gaussianInt_prime_of_sq_add_sq hp h2.2.2
  have hprod : z₂ * w₂ = (p : GaussianInt) := by
    apply Zsqrtd.ext
    · simp only [z₂, w₂, Zsqrtd.re_natCast, Zsqrtd.re_mul]
      have hcast : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2.2.2
      nlinarith
    · simp only [z₂, w₂, Zsqrtd.im_natCast, Zsqrtd.im_mul]
      ring
  have hdvd_p : z₁ ∣ (p : GaussianInt) := by
    refine ⟨⟨(a₁ : ℤ), -(b₁ : ℤ)⟩, ?_⟩
    apply Zsqrtd.ext
    · simp only [z₁, Zsqrtd.re_natCast, Zsqrtd.re_mul]
      have hcast : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1.2.2
      nlinarith
    · simp only [z₁, Zsqrtd.im_natCast, Zsqrtd.im_mul]
      ring
  rw [← hprod] at hdvd_p
  rcases hz₁p.dvd_or_dvd hdvd_p with hd1 | hd2
  · have hass : Associated z₁ z₂ := by
      rcases hd1 with ⟨u, hu⟩
      have hgn1 : gnorm z₁ = p := by
        have : (gnorm z₁ : ℤ) = (p : ℤ) := by
          rw [gnorm_eq_int]; dsimp only [z₁]; exact_mod_cast h1.2.2
        exact_mod_cast this
      have hgn2 : gnorm z₂ = p := by
        have : (gnorm z₂ : ℤ) = (p : ℤ) := by
          rw [gnorm_eq_int]; dsimp only [z₂]; exact_mod_cast h2.2.2
        exact_mod_cast this
      have hgnu : gnorm u = 1 := by
        have hm := congrArg gnorm hu
        rw [gnorm_mul, hgn1, hgn2] at hm
        have hp0 : 0 < p := hp.pos
        nlinarith
      exact ⟨((isUnit_iff_gnorm_eq_one u).mpr hgnu).unit, hu.symm⟩
    have hpr1 : IsPrimary z₁ := ⟨by show (0 : ℤ) < (a₁ : ℤ); exact_mod_cast (by omega : 0 < a₁),
      by show (0 : ℤ) ≤ (b₁ : ℤ); exact_mod_cast (by omega : 0 ≤ b₁)⟩
    have hpr2 : IsPrimary z₂ := ⟨by show (0 : ℤ) < (a₂ : ℤ); exact_mod_cast (by omega : 0 < a₂),
      by show (0 : ℤ) ≤ (b₂ : ℤ); exact_mod_cast (by omega : 0 ≤ b₂)⟩
    have heq := primary_unique hpr1 hpr2 hass
    have hre : (a₁ : ℤ) = (a₂ : ℤ) := congrArg Zsqrtd.re heq
    have him : (b₁ : ℤ) = (b₂ : ℤ) := congrArg Zsqrtd.im heq
    exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩
  · have hass : Associated z₁ w₂ := by
      rcases hd2 with ⟨u, hu⟩
      have hgn1 : gnorm z₁ = p := by
        have : (gnorm z₁ : ℤ) = (p : ℤ) := by
          rw [gnorm_eq_int]; dsimp only [z₁]; exact_mod_cast h1.2.2
        exact_mod_cast this
      have hgnw : gnorm w₂ = p := by
        have : (gnorm w₂ : ℤ) = (p : ℤ) := by
          rw [gnorm_eq_int]; dsimp only [w₂]; simp only [neg_sq]; exact_mod_cast h2.2.2
        exact_mod_cast this
      have hgnu : gnorm u = 1 := by
        have hm := congrArg gnorm hu
        rw [gnorm_mul, hgn1, hgnw] at hm
        have hp0 : 0 < p := hp.pos
        nlinarith
      exact ⟨((isUnit_iff_gnorm_eq_one u).mpr hgnu).unit, hu.symm⟩
    let z₂' : GaussianInt := ⟨(b₂ : ℤ), (a₂ : ℤ)⟩
    have hz₂'_eq : z₂' = w₂ * gi := by
      apply Zsqrtd.ext <;> simp [z₂', gi, w₂]
    have hass' : Associated z₁ z₂' := by
      rw [hz₂'_eq]
      exact hass.trans (associated_mul_unit_left w₂ gi ((mem_gUnits_iff gi).mp (by simp [gUnits]))).symm
    have hpr1 : IsPrimary z₁ := ⟨by show (0 : ℤ) < (a₁ : ℤ); exact_mod_cast (by omega : 0 < a₁),
      by show (0 : ℤ) ≤ (b₁ : ℤ); exact_mod_cast (by omega : 0 ≤ b₁)⟩
    have hpr2' : IsPrimary z₂' := ⟨by show (0 : ℤ) < (b₂ : ℤ); exact_mod_cast (by omega : 0 < b₂),
      by show (0 : ℤ) ≤ (a₂ : ℤ); exact_mod_cast (by omega : 0 ≤ a₂)⟩
    have heq := primary_unique hpr1 hpr2' hass'
    have hre : (a₁ : ℤ) = (b₂ : ℤ) := congrArg Zsqrtd.re heq
    have him : (b₁ : ℤ) = (a₂ : ℤ) := congrArg Zsqrtd.im heq
    have : a₁ = b₂ := by exact_mod_cast hre
    have : b₁ = a₂ := by exact_mod_cast him
    omega

/-- Chosen canonical larger leg `a(p)` for split prime `p ≡ 1 (mod 4)`. -/
def splitLegA (p : ℕ) : ℕ :=
  if h : p.Prime ∧ p % 4 = 1 then (exists_two_squares_ordered h.1 h.2).choose else 1

/-- Chosen canonical smaller leg `b(p)` for split prime `p ≡ 1 (mod 4)`. -/
def splitLegB (p : ℕ) : ℕ :=
  if h : p.Prime ∧ p % 4 = 1 then (exists_two_squares_ordered h.1 h.2).choose_spec.choose else 0

/-- Canonical prime angle `θ_p = arctan(b(p) / a(p)) ∈ (0, π/4)`. -/
def primeAngle (p : ℕ) : ℝ :=
  Real.arctan ((splitLegB p : ℝ) / (splitLegA p : ℝ))

lemma splitLegs_spec {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    1 ≤ splitLegB p ∧ splitLegB p < splitLegA p ∧ splitLegA p ≤ p ∧
      splitLegA p ^ 2 + splitLegB p ^ 2 = p := by
  have h : p.Prime ∧ p % 4 = 1 := ⟨hp, hmod⟩
  simp only [splitLegA, splitLegB, dite_eq_left h]
  exact (exists_two_squares_ordered hp hmod).choose_spec.choose_spec

lemma primeAngle_mem_Ioo {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    0 < primeAngle p ∧ primeAngle p < Real.pi / 4 := by
  obtain ⟨hb1, hba, _, _⟩ := splitLegs_spec hp hmod
  have ha_pos : (0 : ℝ) < (splitLegA p : ℝ) := by exact_mod_cast (by omega : 0 < splitLegA p)
  have hb_pos : (0 : ℝ) < (splitLegB p : ℝ) := by exact_mod_cast (by omega : 0 < splitLegB p)
  have hratio_pos : 0 < (splitLegB p : ℝ) / (splitLegA p : ℝ) := div_pos hb_pos ha_pos
  have hratio_lt1 : (splitLegB p : ℝ) / (splitLegA p : ℝ) < 1 := by
    rw [div_lt_one ha_pos]
    exact_mod_cast hba
  unfold primeAngle
  constructor
  · rw [← Real.arctan_zero]
    exact Real.arctan_strictMono hratio_pos
  · rw [← Real.arctan_one]
    exact Real.arctan_strictMono hratio_lt1

/-- Exact simplification of `aWeight X p` for split primes `p ≡ 1 (mod 4)`. -/
lemma aWeight_eq_bump_primeAngle (X : ℕ) {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    aWeight X p = bump ((primeAngle p - Real.pi / 8) / delta X) := by
  obtain ⟨hb1, hba, hap, hsq⟩ := splitLegs_spec hp hmod
  set a0 := splitLegA p
  set b0 := splitLegB p
  have ha0_mem : a0 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, hap⟩
  unfold aWeight
  rw [Finset.sum_eq_single a0]
  · have hfilt : (Finset.Icc 1 a0).filter (fun b => b < a0 ∧ a0 ^ 2 + b ^ 2 = p) = {b0} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hb_ge, _⟩, hlt, heq⟩
        exact (unique_two_squares_ordered hp ⟨hb_ge, hlt, heq⟩ ⟨hb1, hba, hsq⟩).2
      · rintro rfl
        exact ⟨⟨hb1, hba.le⟩, hba, hsq⟩
    rw [hfilt, Finset.sum_singleton]
    rfl
  · intro a ha hne
    have hfilt : (Finset.Icc 1 a).filter (fun b => b < a ∧ a ^ 2 + b ^ 2 = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb
      rintro ⟨hlt, heq⟩
      have hb_ge : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      exact hne (unique_two_squares_ordered hp ⟨hb_ge, hlt, heq⟩ ⟨hb1, hba, hsq⟩).1
    rw [hfilt, Finset.sum_empty]
  · intro hnot
    exact absurd ha0_mem hnot

/-- Exact identification of the two primary Gaussian primes of norm `p` (`p` prime, `p ≡ 1 (mod 4)`). -/
lemma gPrimaryPrimes_filter_gnorm_eq {X p : ℕ} (hp : p ∈ PSet X) :
    (gPrimaryPrimes (2 * X)).filter (fun z => gnorm z = p) =
      {⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩, ⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩} := by
  have hp_mem := Finset.mem_filter.mp hp
  have hp_le : p ≤ 2 * X := (Finset.mem_Icc.mp hp_mem.1).2
  have hp_prime : p.Prime := hp_mem.2.1
  have hp_mod : p % 4 = 1 := hp_mem.2.2
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp_prime hp_mod
  set a0 := splitLegA p
  set b0 := splitLegB p
  ext z
  simp only [Finset.mem_filter, mem_gPrimaryPrimes, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨hprim, _⟩, _⟩, hgn⟩
    have hre_pos : 0 < z.re := hprim.1
    have him_nn : 0 ≤ z.im := hprim.2
    let u := z.re.toNat
    let v := z.im.toNat
    have hu : (u : ℤ) = z.re := Int.toNat_of_nonneg hre_pos.le
    have hv : (v : ℤ) = z.im := Int.toNat_of_nonneg him_nn
    have huv_sq : u ^ 2 + v ^ 2 = p := by
      have h1 : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
      rw [hgn, ← hu, ← hv] at h1
      exact_mod_cast h1.symm
    have hv_pos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      rw [hvz] at huv_sq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at huv_sq
      have hsq_u : u * u = p := by simpa [sq] using huv_sq
      rcases hp_prime.eq_one_or_self_of_dvd u ⟨u, hsq_u.symm⟩ with hu1 | hup
      · rw [hu1] at hsq_u; exact hp_prime.ne_one (by simpa using hsq_u.symm)
      · have hp1 : 1 < p := hp_prime.one_lt
        rw [hup] at hsq_u; nlinarith
    have huv_ne : u ≠ v := by
      intro heq
      rw [heq] at huv_sq
      have h2 : 2 * v ^ 2 = p := by linarith
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp ⟨v ^ 2, h2.symm⟩ |>.symm
      omega
    rcases lt_or_gt_of_ne huv_ne with hlt | hgt
    · right
      obtain ⟨hva, hub⟩ := unique_two_squares_ordered hp_prime ⟨by omega, hlt, by linarith⟩ ⟨hb1, hba, hsq⟩
      apply Zsqrtd.ext
      · rw [← hu, hub]
      · rw [← hv, hva]
    · left
      obtain ⟨hua, hvb⟩ := unique_two_squares_ordered hp_prime ⟨hv_pos, hgt, huv_sq⟩ ⟨hb1, hba, hsq⟩
      apply Zsqrtd.ext
      · rw [← hu, hua]
      · rw [← hv, hvb]
  · rintro (rfl | rfl)
    · have hgn : gnorm (⟨(a0 : ℤ), (b0 : ℤ)⟩ : GaussianInt) = p := by
        have : (gnorm (⟨(a0 : ℤ), (b0 : ℤ)⟩ : GaussianInt) : ℤ) = (p : ℤ) := by
          rw [gnorm_eq_int]; dsimp only; exact_mod_cast hsq
        exact_mod_cast this
      exact ⟨⟨⟨⟨by show (0 : ℤ) < (a0 : ℤ); exact_mod_cast (by omega : 0 < a0),
        by show (0 : ℤ) ≤ (b0 : ℤ); exact_mod_cast (by omega : 0 ≤ b0)⟩,
        gaussianInt_prime_of_sq_add_sq hp_prime hsq⟩, by omega⟩, hgn⟩
    · have hgn : gnorm (⟨(b0 : ℤ), (a0 : ℤ)⟩ : GaussianInt) = p := by
        have : (gnorm (⟨(b0 : ℤ), (a0 : ℤ)⟩ : GaussianInt) : ℤ) = (p : ℤ) := by
          rw [gnorm_eq_int]; dsimp only; exact_mod_cast (by linarith : b0 ^ 2 + a0 ^ 2 = p)
        exact_mod_cast this
      exact ⟨⟨⟨⟨by show (0 : ℤ) < (b0 : ℤ); exact_mod_cast (by omega : 0 < b0),
        by show (0 : ℤ) ≤ (a0 : ℤ); exact_mod_cast (by omega : 0 ≤ a0)⟩,
        gaussianInt_prime_of_sq_add_sq hp_prime (by linarith)⟩, by omega⟩, hgn⟩

/-- Polar angle representation of `z / |z|` for positive-quadrant `⟨a, b⟩`. -/
lemma unit_dir_eq_exp_arctan {a b : ℝ} (ha : 0 < a) :
    ((a : ℂ) + (b : ℂ) * Complex.I) / (‖(a : ℂ) + (b : ℂ) * Complex.I‖ : ℂ) =
      Complex.exp (((Real.arctan (b / a) : ℝ) : ℂ) * Complex.I) := by
  set θ := Real.arctan (b / a)
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos (b / a)
  have hcos_eq : Real.cos θ = 1 / Real.sqrt (1 + (b / a) ^ 2) := Real.cos_arctan (b / a)
  have hsin_eq : Real.sin θ = (b / a) / Real.sqrt (1 + (b / a) ^ 2) := Real.sin_arctan (b / a)
  have hnorm : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring_nf
  have hsqrt_rel : a * Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) := by
    have hsq : a ^ 2 * (1 + (b / a) ^ 2) = a ^ 2 + b ^ 2 := by field_simp [ha.ne']
    calc a * Real.sqrt (1 + (b / a) ^ 2)
        = Real.sqrt (a ^ 2) * Real.sqrt (1 + (b / a) ^ 2) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (a ^ 2 * (1 + (b / a) ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = Real.sqrt (a ^ 2 + b ^ 2) := by rw [hsq]
  have hr_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos_ab : Real.cos θ = a / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [hcos_eq, ← hsqrt_rel]
    have hs : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ha.ne', hs.ne']
  have hsin_ab : Real.sin θ = b / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [hsin_eq, ← hsqrt_rel]
    have hs : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ha.ne', hs.ne']
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_ab, hsin_ab, hnorm]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']

/-- Sum of `gAngChar (2 k)` over the two primary Gaussian primes of norm `p` equals `2 cos(8 k θ_p)`. -/
lemma sum_gAngChar_two_primes (k : ℕ) {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    gAngChar (2 * (k : ℤ)) ⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩ +
      gAngChar (2 * (k : ℤ)) ⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩ =
      ((2 * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) := by
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp hmod
  set a0 := splitLegA p
  set b0 := splitLegB p
  set z₁ : GaussianInt := ⟨(a0 : ℤ), (b0 : ℤ)⟩
  set z₂ : GaussianInt := ⟨(b0 : ℤ), (a0 : ℤ)⟩
  have ha_pos : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast (by omega : 0 < a0)
  have hz1_c : (z₁ : ℂ) = ((a0 : ℝ) : ℂ) + ((b0 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z₁]
  have hz2_c : (z₂ : ℂ) = Complex.I * (((a0 : ℝ) : ℂ) - ((b0 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [z₂]
  have hz1_ne : (z₁ : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [hz1_c] at hre
    linarith
  have hz2_ne : (z₂ : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [z₂] at him
    linarith
  have h1 : gAngChar (2 * (k : ℤ)) z₁ =
      Complex.exp (((8 * (k : ℝ) * primeAngle p : ℝ) : ℂ) * Complex.I) := by
    unfold gAngChar gAngCharM gComplexAngCharM
    rw [ite_eq_right hz1_ne, hz1_c, unit_dir_eq_exp_arctan ha_pos]
    rw [show (4 * (2 * (k : ℤ)) : ℤ) = ((8 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      ← Complex.exp_nat_mul]
    congr 1
    unfold primeAngle
    push_cast
    ring
  have h2 : gAngChar (2 * (k : ℤ)) z₂ =
      Complex.exp (-(((8 * (k : ℝ) * primeAngle p : ℝ) : ℂ) * Complex.I)) := by
    have hsub : ((a0 : ℝ) : ℂ) - ((b0 : ℝ) : ℂ) * Complex.I =
        ((a0 : ℝ) : ℂ) + (((- (b0 : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2_dir : (z₂ : ℂ) / (‖(z₂ : ℂ)‖ : ℂ) =
        Complex.I * Complex.exp (((Real.arctan (-(b0 : ℝ) / (a0 : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      rw [hz2_c, norm_mul, Complex.norm_I, one_mul, mul_div_assoc, hsub, unit_dir_eq_exp_arctan ha_pos]
    unfold gAngChar gAngCharM gComplexAngCharM
    rw [ite_eq_right hz2_ne, h2_dir,
      show (4 * (2 * (k : ℤ)) : ℤ) = ((8 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, mul_pow]
    have hI8 : (Complex.I : ℂ) ^ (8 * k) = 1 := by
      rw [pow_mul, show (Complex.I : ℂ) ^ 8 = ((Complex.I ^ 2) ^ 2) ^ 2 by ring, Complex.I_sq]
      norm_num
    rw [hI8, one_mul, ← Complex.exp_nat_mul, neg_div, Real.arctan_neg]
    congr 1
    unfold primeAngle
    push_cast
    ring
  rw [h1, h2]
  set x : ℝ := 8 * (k : ℝ) * primeAngle p
  rw [show -((x : ℂ) * Complex.I) = (((-x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Exact bridge identity: `heckePrimeSum k X α = ∑ p ∈ PSet X, log p * cos(8 k θ_p) * phase α p`. -/
theorem heckePrimeSum_eq_cos_sum (k X : ℕ) (α : ℝ) :
    heckePrimeSum k X α =
      ∑ p ∈ PSet X,
        ((pWeight p * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p := by
  unfold heckePrimeSum
  rw [Finset.mul_sum]
  have hmaps : ∀ z ∈ (gPrimaryPrimes (2 * X)).filter (fun z => gnorm z ∈ PSet X),
      gnorm z ∈ PSet X := fun z hz => (Finset.mem_filter.mp hz).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hfib : ((gPrimaryPrimes (2 * X)).filter (fun z => gnorm z ∈ PSet X)).filter
      (fun z => gnorm z = p) = (gPrimaryPrimes (2 * X)).filter (fun z => gnorm z = p) := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hp⟩, h.2⟩⟩
  rw [hfib, gPrimaryPrimes_filter_gnorm_eq hp]
  have hp_mem := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := hp_mem.2.1
  have hp_mod : p % 4 = 1 := hp_mem.2.2
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp_prime hp_mod
  have hne : (⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩ : GaussianInt) ≠
      ⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩ := by
    intro heq
    have hre : (splitLegA p : ℤ) = (splitLegB p : ℤ) := congrArg Zsqrtd.re heq
    have : splitLegA p = splitLegB p := by exact_mod_cast hre
    omega
  rw [Finset.sum_pair hne]
  have hgn1 : gnorm (⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩ : GaussianInt) = p := by
    have : (gnorm (⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩ : GaussianInt) : ℤ) = (p : ℤ) := by
      rw [gnorm_eq_int]; dsimp only; exact_mod_cast hsq
    exact_mod_cast this
  have hgn2 : gnorm (⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩ : GaussianInt) = p := by
    have : (gnorm (⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩ : GaussianInt) : ℤ) = (p : ℤ) := by
      rw [gnorm_eq_int]; dsimp only; exact_mod_cast (by linarith : splitLegB p ^ 2 + splitLegA p ^ 2 = p)
    exact_mod_cast this
  rw [hgn1, hgn2]
  have hsum := sum_gAngChar_two_primes k hp_prime hp_mod
  calc ((1 / 2 : ℝ) : ℂ) * (((Real.log (p : ℝ) : ℝ) : ℂ) *
          gAngChar (2 * (k : ℤ)) ⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩ * phase α p) +
        ((1 / 2 : ℝ) : ℂ) * (((Real.log (p : ℝ) : ℝ) : ℂ) *
          gAngChar (2 * (k : ℤ)) ⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩ * phase α p)
      = ((1 / 2 : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) *
          (gAngChar (2 * (k : ℤ)) ⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩ +
           gAngChar (2 * (k : ℤ)) ⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩) * phase α p := by ring
    _ = ((1 / 2 : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) *
          ((2 * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p := by rw [hsum]
    _ = ((pWeight p * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * phase α p := by
          unfold pWeight; push_cast; ring

end

end GaussianNormMinor
