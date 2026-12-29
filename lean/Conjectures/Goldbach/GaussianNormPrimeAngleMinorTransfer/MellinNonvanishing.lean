import Mathlib
import Conjectures.Goldbach.Ogp01Holomorphic.Start
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.TwoSquaresUnique
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenLFuncFI
-- SPDX-License-Identifier: Apache-2.0

/-!
# Dirichlet-to-Gaussian Character Lift and Mellin Holomorphic Logarithm

1. Defines `liftDirichletToGaussian q χ : GaussianChar (q : GaussianInt)` via
   `z ↦ χ (gnorm z)` and proves its basic properties (`IsEvenChar`, evaluation on split
   and inert primes, prime-power support of `gGrossenLogCoeffM`).
2. Self-contained Mellin analytic continuation: given `Sums.Mild` for the prime-supported
   sequence `p ↦ p^(4k) * χ(p) * 2 cos(8 k θ_p)` (`p ≥ P₀, p ≡ 1 (mod 4)`), constructs an
   explicit holomorphic logarithm `G : ℂ → ℂ` on `{s : ℂ | 1 / 2 < s.re}` such that
   `gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k) s = Complex.exp (G s)` for ALL
   `1 / 2 < s.re` and `G s = LSeries (gGrossenLogCoeffM ...) s` for `1 < s.re`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical Topology
open Finset Filter Set Real MeasureTheory GaussianChen
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
open CurveBSD.BSDSpec.Trace.Sums

noncomputable section

/-! ### Part 1: Lifting a rational Dirichlet character to `GaussianInt` via the norm -/

/-- The norm induces a multiplicative homomorphism `ℤ[i] / (q) →* ZMod q`. -/
def gModNormHom (q : ℕ) : GMod (q : GaussianInt) →* ZMod q where
  toFun := Quotient.lift (fun z : GaussianInt => (gnorm z : ZMod q)) (by
    intro z₁ z₂ hrel
    have hq : (q : GaussianInt) ∣ z₁ - z₂ := gModMk_eq_iff.mp (Quotient.sound hrel)
    rcases hq with ⟨w, hw⟩
    have hz1 : z₁ = z₂ + (q : GaussianInt) * w := by linear_combination hw
    have hre : z₁.re = z₂.re + (q : ℤ) * w.re := by
      have := congrArg Zsqrtd.re hz1
      simpa [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] using this
    have him : z₁.im = z₂.im + (q : ℤ) * w.im := by
      have := congrArg Zsqrtd.im hz1
      simpa [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] using this
    have hdiff : (gnorm z₁ : ℤ) - (gnorm z₂ : ℤ) =
        (q : ℤ) * (2 * z₂.re * w.re + (q : ℤ) * w.re ^ 2 +
          2 * z₂.im * w.im + (q : ℤ) * w.im ^ 2) := by
      rw [gnorm_eq_int, gnorm_eq_int, hre, him]
      ring
    have hzmod : ((gnorm z₁ : ℤ) : ZMod q) = ((gnorm z₂ : ℤ) : ZMod q) := by
      rw [← sub_eq_zero, ← Int.cast_sub, hdiff, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul]
    simpa only [Int.cast_natCast] using hzmod)
  map_one' := by
    change (gnorm (1 : GaussianInt) : ZMod q) = 1
    simp [gnorm_one]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := gModMk_surjective (q : GaussianInt) x
    obtain ⟨b, rfl⟩ := gModMk_surjective (q : GaussianInt) y
    change (gnorm (a * b) : ZMod q) = (gnorm a : ZMod q) * (gnorm b : ZMod q)
    rw [gnorm_mul, Nat.cast_mul]

lemma gModNormHom_mk (q : ℕ) (z : GaussianInt) :
    gModNormHom q (gModMk (q : GaussianInt) z) = (gnorm z : ZMod q) := rfl

lemma isCoprime_natCast_iff_coprime_gnorm (q : ℕ) (z : GaussianInt) :
    IsCoprime z (q : GaussianInt) ↔ Nat.Coprime (gnorm z) q := by
  constructor
  · rintro ⟨u, v, huv⟩
    have hu : IsUnit (gModMk (q : GaussianInt) z) := isUnit_gModMk_iff.mpr ⟨u, v, huv⟩
    have hu' : IsUnit (gModNormHom q (gModMk (q : GaussianInt) z)) := hu.map (gModNormHom q)
    rw [gModNormHom_mk] at hu'
    by_cases hq0 : q = 0
    · subst hq0
      have h1 : (gnorm z : ℤ) = 1 ∨ (gnorm z : ℤ) = -1 := Int.isUnit_iff.mp hu'
      rcases h1 with h | h
      · have : gnorm z = 1 := by exact_mod_cast h
        simp [this]
      · omega
    · have : NeZero q := ⟨hq0⟩
      exact (ZMod.isUnit_iff_coprime (gnorm z) q).mp hu'
  · intro hcop
    have hbez : (Nat.gcd (gnorm z) q : ℤ) =
        (gnorm z : ℤ) * Nat.gcdA (gnorm z) q + (q : ℤ) * Nat.gcdB (gnorm z) q :=
      Nat.gcd_eq_gcd_ab (gnorm z) q
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let zbar : GaussianInt := ⟨z.re, -z.im⟩
    have hmul : zbar * z = ((gnorm z : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [zbar, Zsqrtd.re_mul, Zsqrtd.re_intCast]
        rw [gnorm_eq_int]; ring
      · simp only [zbar, Zsqrtd.im_mul, Zsqrtd.im_intCast]
        ring
    refine ⟨(Nat.gcdA (gnorm z) q : GaussianInt) * zbar, (Nat.gcdB (gnorm z) q : GaussianInt), ?_⟩
    calc (Nat.gcdA (gnorm z) q : GaussianInt) * zbar * z +
          (Nat.gcdB (gnorm z) q : GaussianInt) * (q : GaussianInt)
        = (Nat.gcdA (gnorm z) q : GaussianInt) * ((gnorm z : ℤ) : GaussianInt) +
          (Nat.gcdB (gnorm z) q : GaussianInt) * ((q : ℤ) : GaussianInt) := by
            rw [mul_assoc, hmul]; simp
      _ = (((gnorm z : ℤ) * Nat.gcdA (gnorm z) q + (q : ℤ) * Nat.gcdB (gnorm z) q : ℤ) : GaussianInt) := by
            push_cast; ring
      _ = (1 : GaussianInt) := by rw [← hbez]; simp

lemma isUnit_gModNormHom_iff (q : ℕ) [NeZero q] (x : GMod (q : GaussianInt)) :
    IsUnit (gModNormHom q x) ↔ IsUnit x := by
  obtain ⟨z, rfl⟩ := gModMk_surjective (q : GaussianInt) x
  rw [gModNormHom_mk, ZMod.isUnit_iff_coprime, isUnit_gModMk_iff,
    isCoprime_natCast_iff_coprime_gnorm]

/-- Lift a rational Dirichlet character `χ` mod `q` to a Gaussian character mod `(q)` via `z ↦ χ (gnorm z)`. -/
def liftDirichletToGaussian (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    GaussianChar (q : GaussianInt) where
  toFun x := χ (gModNormHom q x)
  map_one' := by simp [map_one]
  map_mul' x y := by simp [map_mul]
  map_nonunit' x hx := by
    apply MulChar.map_nonunit χ
    rwa [isUnit_gModNormHom_iff]

lemma gCharEval_liftDirichletToGaussian (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (z : GaussianInt) :
    gCharEval (liftDirichletToGaussian q χ) z = χ (gnorm z) := rfl

lemma isEvenChar_liftDirichletToGaussian (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    IsEvenChar (liftDirichletToGaussian q χ) := by
  unfold IsEvenChar
  rw [gCharEval_liftDirichletToGaussian]
  have hgn : gnorm gi = 1 := by
    have : (gnorm gi : ℤ) = 1 := by rw [gnorm_eq_int]; simp [gi]
    exact_mod_cast this
  rw [hgn, Nat.cast_one, map_one]

lemma isCompatibleGrossenChar_liftDirichletToGaussian (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (k : ℕ) :
    IsCompatibleGrossenChar (liftDirichletToGaussian q χ) (8 * (k : ℤ)) := by
  have h8 : (8 * (k : ℤ)) = 4 * (2 * (k : ℤ)) := by ring
  rw [h8]
  exact (isCompatibleGrossenChar_mul_four_iff _ _).mpr (isEvenChar_liftDirichletToGaussian q χ)

lemma natCast_gaussianInt_ne_zero (q : ℕ) [NeZero q] : (q : GaussianInt) ≠ 0 := by
  intro h0
  have hre : (q : ℤ) = 0 := by
    have := congrArg Zsqrtd.re h0
    simpa [Zsqrtd.re_natCast] using this
  have : q = 0 := by exact_mod_cast hre
  exact NeZero.ne q this

lemma gnorm_natCast_eq_sq (q : ℕ) : gnorm (q : GaussianInt) = q ^ 2 := by
  have h : (gnorm (q : GaussianInt) : ℤ) = (q : ℤ) ^ 2 := by
    rw [gnorm_eq_int]
    simp [Zsqrtd.re_natCast, Zsqrtd.im_natCast]
  exact_mod_cast h

/-- On a split prime `p ≡ 1 (mod 4)`, `gGrossenLogCoeffM (lift χ) (8k) p = χ p * 2 cos(8k θ_p)`. -/
lemma gGrossenLogCoeffM_lift_split_prime (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) p =
      χ p * ((2 * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hnotle : ¬ p ≤ 1 := by omega
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  unfold gGrossenLogCoeffM gGrossenPrimeCoeffM
  rw [ite_eq_right hnotle]
  have hp_mem : p ∈ PSet p := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, by omega⟩, hp, hmod⟩
  have hset : gPrimaryNormSet p =
      {⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩, ⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩} := by
    rw [← gPrimaryPrimes_filter_gnorm_eq hp_mem]
    ext z
    simp only [mem_gPrimaryNormSet, Finset.mem_filter, mem_gPrimaryPrimes]
    constructor
    · rintro ⟨hprim, hgn⟩
      refine ⟨⟨⟨hprim, ?_⟩, by omega⟩, hgn⟩
      have hirr : Irreducible z := by
        refine ⟨?_, ?_⟩
        · rw [isUnit_iff_gnorm_eq_one, hgn]; exact hp.ne_one
        · intro x y hxy
          have hm : gnorm x * gnorm y = p := by rw [← gnorm_mul, ← hxy, hgn]
          rcases hp.eq_one_or_self_of_dvd (gnorm x) ⟨gnorm y, hm.symm⟩ with hx1 | hxp
          · exact Or.inl ((isUnit_iff_gnorm_eq_one x).mpr hx1)
          · have hy1 : gnorm y = 1 := by
              rw [hxp] at hm
              have hp0 : 0 < p := hp.pos
              nlinarith
            exact Or.inr ((isUnit_iff_gnorm_eq_one y).mpr hy1)
      exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    · rintro ⟨⟨⟨hprim, _⟩, _⟩, hgn⟩
      exact ⟨hprim, hgn⟩
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp hmod
  set z₁ : GaussianInt := ⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩
  set z₂ : GaussianInt := ⟨(splitLegB p : ℤ), (splitLegA p : ℤ)⟩
  have hne : z₁ ≠ z₂ := by
    intro heq
    have hre : (splitLegA p : ℤ) = (splitLegB p : ℤ) := congrArg Zsqrtd.re heq
    have : splitLegA p = splitLegB p := by exact_mod_cast hre
    omega
  have hgn1 : gnorm z₁ = p := by
    have : (gnorm z₁ : ℤ) = (p : ℤ) := by rw [gnorm_eq_int]; dsimp only [z₁]; exact_mod_cast hsq
    exact_mod_cast this
  have hgn2 : gnorm z₂ = p := by
    have : (gnorm z₂ : ℤ) = (p : ℤ) := by
      rw [gnorm_eq_int]; dsimp only [z₂]; exact_mod_cast (by linarith : splitLegB p ^ 2 + splitLegA p ^ 2 = p)
    exact_mod_cast this
  have hpp1 : IsPrimaryPrime z₁ :=
    ⟨⟨by show (0 : ℤ) < (splitLegA p : ℤ); exact_mod_cast (by omega : 0 < splitLegA p),
      by show (0 : ℤ) ≤ (splitLegB p : ℤ); exact_mod_cast (by omega : 0 ≤ splitLegB p)⟩,
     gaussianInt_prime_of_sq_add_sq hp hsq⟩
  have hpp2 : IsPrimaryPrime z₂ :=
    ⟨⟨by show (0 : ℤ) < (splitLegB p : ℤ); exact_mod_cast (by omega : 0 < splitLegB p),
      by show (0 : ℤ) ≤ (splitLegA p : ℤ); exact_mod_cast (by omega : 0 ≤ splitLegA p)⟩,
     gaussianInt_prime_of_sq_add_sq hp (by linarith)⟩
  have hlam1 : gLambda z₁ = Real.log (p : ℝ) := by
    have h := gLambda_prime_pow hpp1 (le_refl 1)
    simpa [primary_eq_self hpp1.1, hgn1] using h
  have hlam2 : gLambda z₂ = Real.log (p : ℝ) := by
    have h := gLambda_prime_pow hpp2 (le_refl 1)
    simpa [primary_eq_self hpp2.1, hgn2] using h
  rw [hset, Finset.sum_pair hne, hlam1, hlam2]
  have hgc1 : gGrossenCharM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) z₁ =
      χ p * gAngChar (2 * (k : ℤ)) z₁ := by
    unfold gGrossenCharM gAngChar
    rw [gCharEval_liftDirichletToGaussian, hgn1]
    congr 2; ring
  have hgc2 : gGrossenCharM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) z₂ =
      χ p * gAngChar (2 * (k : ℤ)) z₂ := by
    unfold gGrossenCharM gAngChar
    rw [gCharEval_liftDirichletToGaussian, hgn2]
    congr 2; ring
  rw [hgc1, hgc2]
  have hsum := sum_gAngChar_two_primes k hp hmod
  calc ((Real.log (p : ℝ) : ℂ) * (χ p * gAngChar (2 * (k : ℤ)) z₁) +
        (Real.log (p : ℝ) : ℂ) * (χ p * gAngChar (2 * (k : ℤ)) z₂)) / (Real.log (p : ℝ) : ℂ)
      = ((Real.log (p : ℝ) : ℂ) * (χ p * (gAngChar (2 * (k : ℤ)) z₁ + gAngChar (2 * (k : ℤ)) z₂))) /
          (Real.log (p : ℝ) : ℂ) := by ring
    _ = χ p * (gAngChar (2 * (k : ℤ)) z₁ + gAngChar (2 * (k : ℤ)) z₂) :=
          mul_div_cancel_left₀ _ hlog_ne
    _ = χ p * ((2 * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) := by rw [hsum]

/-- On an odd prime `p ≡ 3 (mod 4)`, `gPrimaryNormSet p = ∅` and `gGrossenLogCoeffM ... p = 0`. -/
lemma gGrossenLogCoeffM_inert_prime {d : GaussianInt} (χ : GaussianChar d) (m : ℤ)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmod : p % 4 ≠ 1) :
    gGrossenLogCoeffM χ m p = 0 := by
  have hmod3 : p % 4 = 3 := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hempty : gPrimaryNormSet p = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have hgn : gnorm z = p := (mem_gPrimaryNormSet.mp hz).2
    have heq : z.re ^ 2 + z.im ^ 2 = (p : ℤ) := by
      rw [← gnorm_eq_int, hgn]
    have hmod_z : (z.re ^ 2 + z.im ^ 2) % 4 = (p : ℤ) % 4 := congrArg (· % 4) heq
    have hp4 : (p : ℤ) % 4 = 3 := by omega
    have hr1 : z.re ^ 2 % 4 = 0 ∨ z.re ^ 2 % 4 = 1 := by
      have : z.re % 4 = 0 ∨ z.re % 4 = 1 ∨ z.re % 4 = 2 ∨ z.re % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [sq, Int.mul_emod, h]
    have hr2 : z.im ^ 2 % 4 = 0 ∨ z.im ^ 2 % 4 = 1 := by
      have : z.im % 4 = 0 ∨ z.im % 4 = 1 ∨ z.im % 4 = 2 ∨ z.im % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [sq, Int.mul_emod, h]
    omega
  unfold gGrossenLogCoeffM gGrossenPrimeCoeffM
  rw [hempty, Finset.sum_empty]
  split_ifs <;> simp

/-- For any Gaussian prime `ϖ`, `gnorm ϖ` is either a rational prime `p` or `p ^ 2`. -/
lemma gnorm_gaussianPrime_eq_prime_or_sq {ϖ : GaussianInt} (hϖ : Prime ϖ) :
    ∃ p : ℕ, p.Prime ∧ (gnorm ϖ = p ∨ gnorm ϖ = p ^ 2) := by
  have hgn_ge2 : 2 ≤ gnorm ϖ := gnorm_prime_ge_two hϖ
  have hϖ_dvd_gn : ϖ ∣ (gnorm ϖ : GaussianInt) := by
    refine ⟨⟨ϖ.re, -ϖ.im⟩, ?_⟩
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_natCast, Zsqrtd.re_mul]
      have : (gnorm ϖ : ℤ) = ϖ.re ^ 2 + ϖ.im ^ 2 := gnorm_eq_int ϖ
      linarith
    · simp only [Zsqrtd.im_natCast, Zsqrtd.im_mul]; ring
  have hlist_prod : ((gnorm ϖ).primeFactorsList.map (Nat.cast : ℕ → GaussianInt)).prod =
      (gnorm ϖ : GaussianInt) := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList (by omega)]
  rw [← hlist_prod] at hϖ_dvd_gn
  have hdvd_list : ∀ L : List GaussianInt, ϖ ∣ L.prod → ∃ x ∈ L, ϖ ∣ x := by
    intro L
    induction L with
    | nil => intro h; exact absurd (isUnit_of_dvd_one h) hϖ.not_isUnit
    | cons a t ih =>
      rw [List.prod_cons]
      intro h
      rcases hϖ.dvd_or_dvd h with ha | ht
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨x, hx, hϖx⟩ := ih ht
        exact ⟨x, List.mem_cons_of_mem a hx, hϖx⟩
  obtain ⟨x, hx_mem, hϖ_dvd_x⟩ := hdvd_list _ hϖ_dvd_gn
  rcases List.mem_map.mp hx_mem with ⟨p, hp_mem, rfl⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have hgn_dvd : gnorm ϖ ∣ p ^ 2 := by
    have := gnorm_dvd_of_dvd hϖ_dvd_x
    rwa [gnorm_natCast_eq_sq] at this
  obtain ⟨k, hk_le, hgn_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp hgn_dvd
  have hk_ne0 : k ≠ 0 := by
    intro h0; subst h0; simp at hgn_eq; omega
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · exact ⟨p, hp_prime, Or.inl (by simpa using hgn_eq)⟩
  · exact ⟨p, hp_prime, Or.inr hgn_eq⟩

/-- Every composite `n ≥ 2` where `gGrossenLogCoeffM χ m n ≠ 0` is a prime power `p ^ r` with `r ≥ 2`. -/
lemma exists_prime_pow_ge_two_of_gGrossenLogCoeffM_ne_zero {d : GaussianInt}
    (χ : GaussianChar d) (m : ℤ) {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬ n.Prime)
    (hne : gGrossenLogCoeffM χ m n ≠ 0) :
    ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r := by
  unfold gGrossenLogCoeffM gGrossenPrimeCoeffM at hne
  have hnotle : ¬ n ≤ 1 := by omega
  rw [ite_eq_right hnotle] at hne
  have hsum_ne : (∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gGrossenCharM χ m z) ≠ 0 :=
    left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hne)
  obtain ⟨z, hz_mem, hz_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hlam_ne : gLambda z ≠ 0 := by intro h0; apply hz_term; simp [h0]
  rcases mem_gPrimaryNormSet.mp hz_mem with ⟨hzp, hzn⟩
  obtain ⟨ϖ, hϖ_mem, hϖ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlam_ne
  have hz_eq : z = primary (ϖ ^ gVal z ϖ) := by
    by_contra hneq; exact hϖ_ne (by simp [hneq])
  have hϖpp := (mem_gPrimeFactors.mp hϖ_mem).2.1
  have hϖdvd := (mem_gPrimeFactors.mp hϖ_mem).2.2
  have hv_pos : 1 ≤ gVal z ϖ := (gVal_pos_iff (isPrimary_ne_zero hzp) hϖpp.2).mpr hϖdvd
  have hgn_z : n = gnorm ϖ ^ gVal z ϖ := by
    calc n = gnorm z := hzn.symm
      _ = gnorm (primary (ϖ ^ gVal z ϖ)) := congrArg gnorm hz_eq
      _ = gnorm ϖ ^ gVal z ϖ := by rw [gnorm_primary, gnorm_pow]
  obtain ⟨p, hp_prime, hgp | hgp⟩ := gnorm_gaussianPrime_eq_prime_or_sq hϖpp.2
  · rw [hgp] at hgn_z
    have hv_ne1 : gVal z ϖ ≠ 1 := by
      intro h1; rw [h1, pow_one] at hgn_z; exact hnp (hgn_z ▸ hp_prime)
    exact ⟨p, gVal z ϖ, hp_prime, by omega, hgn_z⟩
  · rw [hgp, ← pow_mul] at hgn_z
    exact ⟨p, 2 * gVal z ϖ, hp_prime, by omega, hgn_z⟩

/-! ### Part 2: Self-contained Mellin analytic continuation from `Sums.Mild` -/

namespace MellinLocal

def window : Set ℝ := Set.Icc (-3 / 4 : ℝ) (1 / 2)
lemma compact_window : IsCompact window := isCompact_Icc

def step (x : ℝ) : ℝ := Real.smoothTransition (4 * x - 1)
def cut (x : ℝ) : ℝ := step (x + 1) - step x

lemma cut_nonneg (x : ℝ) : 0 ≤ cut x :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

lemma cut_eq_zero {x : ℝ} (hx : x ∉ window) : cut x = 0 := by
  simp only [window, Set.mem_Icc, not_and_or, not_le] at hx
  unfold cut step
  rcases hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma cut_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cut :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

def Xm (m : ℕ) : ℝ := Real.exp (m + 1)
def um (m : ℕ) : ℝ := (m + 1 : ℝ)⁻¹

lemma Xm_ge (m : ℕ) : 2 ≤ Xm m := by
  unfold Xm
  have h := Real.add_one_le_exp ((m : ℝ) + 1)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma one_le_Xm (m : ℕ) : 1 ≤ Xm m := (by norm_num : (1 : ℝ) ≤ 2).trans (Xm_ge m)
lemma Xm_pos (m : ℕ) : 0 < Xm m := Real.exp_pos _
lemma um_pos (m : ℕ) : 0 < um m := by unfold um; positivity
lemma um_le (m : ℕ) : um m ≤ 1 := inv_le_one_of_one_le₀ (by simp)

def wt (n m : ℕ) : ℝ := cut (logAt (Xm m) n)

lemma logAt_Xm (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    logAt (Xm m) n = Real.log n - (m + 1) := by
  rw [logAt, Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) (Xm_pos m).ne', Xm, Real.log_exp]

lemma hasSum_wt {n : ℕ} (hn : 2 ≤ n) : HasSum (wt n) 1 := by
  let f : ℕ → ℝ := fun m => step (Real.log n - m)
  have h₀ : f 0 = 1 := by
    have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    exact Real.smoothTransition.one_of_one_le (by push_cast; linarith)
  have hwt : ∀ m : ℕ, wt n m = f m - f (m + 1) := by
    intro m
    rw [wt, logAt_Xm m hn, cut]
    dsimp only [f]
    push_cast
    congr 2; ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun m => show 0 ≤ wt n m from cut_nonneg _) _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (Real.log n))]
    with m hm
  have hm' : f m = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [hwt, Finset.sum_range_sub', hm', h₀, sub_zero]

lemma finite_points {X : ℝ} (hX : 0 < X) :
    ({n : ℕ | 2 ≤ n ∧ logAt X n ∈ window}).Finite := by
  refine (Set.finite_le_nat ⌈X * Real.exp (1 / 2)⌉₊).subset fun n hn => ?_
  have hn2 : 2 ≤ n := hn.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log ((n : ℝ) / X) ≤ 1 / 2 := hn.2.2
  have hle : (n : ℝ) / X ≤ Real.exp (1 / 2) := by
    rw [← Real.exp_log (div_pos hn_pos hX)]
    exact Real.exp_le_exp.mpr hlog
  have hn_le : (n : ℝ) ≤ X * Real.exp (1 / 2) := by
    have := (div_le_iff₀ hX).mp hle
    linarith
  exact Nat.le_ceil _ |> fun h => by exact_mod_cast hn_le.trans h

lemma test_eq_sum (d : ℕ → ℂ) {X : ℝ} (hX : 0 < X) {ψ : ℝ → ℂ}
    (hsupp : Function.support ψ ⊆ window) :
    test d X ψ = ∑ n ∈ (finite_points hX).toFinset,
      (CurveBSD.BSDSpec.Trace.Sums.weight n : ℂ) * d n * ψ (logAt X n) := by
  have hrew : test d X ψ = ∑ᶠ n : ℕ, if 2 ≤ n then
      (CurveBSD.BSDSpec.Trace.Sums.weight n : ℂ) * d n * ψ (logAt X n) else 0 := by
    unfold test
    refine finsum_congr fun n => ?_
    by_cases h : 2 ≤ n <;> simp [h]
  rw [hrew, finsum_eq_sum_of_support_subset _ (s := (finite_points hX).toFinset)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [ite_eq_left ((Set.Finite.mem_toFinset _).mp hn).1]
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_cases h2 : 2 ≤ n
    · rw [ite_eq_left h2] at hn
      exact ⟨h2, hsupp fun h0 => hn (by simp [h0])⟩
    · rw [ite_eq_right h2] at hn
      exact absurd rfl hn

def height (s : ℂ) : ℝ := 2 + |s.im|
lemma one_le_height (s : ℂ) : 1 ≤ height s := by unfold height; linarith [abs_nonneg s.im]
lemma height_pos (s : ℂ) : 0 < height s := by unfold height; positivity

def amp (p : ℝ × ℝ) (x : ℝ) : ℂ :=
  ↑(cut x / (1 + p.1 * x) * Real.exp ((1 - p.2) * x))

lemma amp_zero (p : ℝ × ℝ) {x : ℝ} (hx : x ∉ window) : amp p x = 0 := by
  simp [amp, cut_eq_zero hx]

lemma amp_joint {p : ℝ × ℝ} (hp : p.1 ∈ Set.Icc 0 1) (x : ℝ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry amp) (p, x) := by
  by_cases hx : x ∈ window
  · have hd : 0 < 1 + p.1 * x := by
      have hx1 : -3 / 4 ≤ x := hx.1
      nlinarith [hp.1, hp.2, hx1]
    unfold amp Function.uncurry
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    exact ((cut_contDiff.comp contDiff_snd).contDiffAt.div (by fun_prop) hd.ne').mul (by fun_prop)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt
      (compact_window.isClosed.isOpen_compl.mem_nhds hx)] with z hz using amp_zero _ hz

lemma amp_smooth {p : ℝ × ℝ} (hp : p.1 ∈ Set.Icc 0 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (amp p) :=
  contDiff_iff_contDiffAt.mpr fun x => (amp_joint hp x).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma amp_iter {p : ℝ × ℝ} (hp : p.1 ∈ Set.Icc 0 1) (x : ℝ) (j : ℕ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (ℝ × ℝ) × ℝ => iteratedDeriv j (amp z.1) z.2) (p, x) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using! (amp_joint hp x)
  | succ j ih =>
    simp_rw [iteratedDeriv_succ]
    apply ContDiffAt.clm_apply _ contDiffAt_const
    apply ContDiffAt.fderiv (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) _ contDiffAt_snd (by simp)
    exact ContDiffAt.comp (f := fun z => (z.1.1, z.2)) ((p, x), x) ih
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma amp_bound (a b : ℝ) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b),
      ∀ x, ‖iteratedDeriv j (amp p) x‖ ≤ C := by
  have h : IsCompact (((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc a b) ×ˢ window) :=
    (isCompact_Icc.prod isCompact_Icc).prod compact_window
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn
    (fun z hz => (amp_iter hz.1.1 z.2 j).continuousAt.continuousWithinAt)
  refine ⟨max C 1, by positivity, fun p hp x => ?_⟩
  by_cases hx : x ∈ window
  · exact (hC (p, x) ⟨hp, hx⟩).trans (le_max_left _ _)
  · have hf : amp p =ᶠ[𝓝 x] 0 := by
      filter_upwards [compact_window.isClosed.isOpen_compl.mem_nhds hx] with y hy using amp_zero p hy
    rw [hf.iteratedDeriv_eq, iteratedDeriv_const_zero, norm_zero]
    positivity

def osc (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-Complex.I * s.im * x)

lemma osc_smooth (s : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (osc s) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma osc_iter (s : ℂ) (j : ℕ) :
    iteratedDeriv j (osc s) = fun x => (-Complex.I * s.im) ^ j * osc s x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    let z := -Complex.I * s.im
    have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z).cexp.const_mul (z ^ j)).deriv
    simpa [osc, z, pow_succ, mul_comm, mul_left_comm, mul_assoc] using h

lemma osc_bound (s : ℂ) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (osc s) x‖ ≤ height s ^ j := by
  rw [osc_iter]
  simp only [osc, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-Complex.I * (s.im : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hexp, mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (by unfold height; linarith) _

def ψ (m : ℕ) (s : ℂ) : ℝ → ℂ := amp (um m, s.re) * osc s

lemma ψ_smooth (m : ℕ) (s : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ m s) :=
  (amp_smooth ⟨(um_pos m).le, um_le m⟩).mul (osc_smooth s)

lemma ψ_support (m : ℕ) (s : ℂ) : Function.support (ψ m s) ⊆ window :=
  fun _ hx => by_contra fun hn => hx (by simp [ψ, amp_zero _ hn])

lemma ψ_bound (a b : ℝ) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (s : ℂ), s.re ∈ Set.Icc a b →
      ∀ j ≤ k, ∀ x, ‖iteratedDeriv j (ψ m s) x‖ ≤ height s ^ j * C := by
  choose C hC hb using amp_bound a b
  let D : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i
  have hd : ∀ j, 0 ≤ D j := fun j => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hC _).le
  refine ⟨max (∑ j ∈ Finset.range (k + 1), D j) 1, by positivity, fun m s hs j hj x => ?_⟩
  have h := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _))
    (pow_nonneg (height_pos s).le _))
  have hu : (um m, s.re) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b := ⟨⟨(um_pos m).le, um_le m⟩, hs⟩
  have hle : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  dsimp only [D]
  rw [ψ, iteratedDeriv_mul ((amp_smooth hu.1).contDiffAt.of_le hle)
    ((osc_smooth s).contDiffAt.of_le hle), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have := hC i
  gcongr
  · exact hb _ _ hu x
  · exact (osc_bound _ _ _).trans (pow_le_pow_right₀ (one_le_height s) (Nat.sub_le _ _))

lemma ψ_eq (m : ℕ) (s : ℂ) (x : ℝ) :
    ψ m s x = (cut x : ℂ) / (1 + um m * x) * Complex.exp ((1 - s) * x) := by
  unfold ψ amp osc
  rw [Pi.mul_apply]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  linear_combination (-(x : ℂ)) * Complex.re_add_im s

lemma ψ_identity (m : ℕ) (s : ℂ) {n : ℕ} (hn : 2 ≤ n) (c : ℂ) :
    (wt n m : ℂ) * (c * (n : ℂ) ^ (-s)) =
      (Xm m : ℂ) ^ (1 - s) * um m *
        ((CurveBSD.BSDSpec.Trace.Sums.weight n : ℂ) * c * ψ m s (logAt (Xm m) n)) := by
  let x := logAt (Xm m) n
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : ((Real.log n : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact_mod_cast this.ne'
  have hu : (um m : ℂ) ≠ 0 := by exact_mod_cast (um_pos m).ne'
  have hden : (1 : ℂ) + um m * x = um m * (Real.log n : ℝ) := by
    norm_cast
    rw [show x = Real.log n - (m + 1) from logAt_Xm m hn, um]
    field_simp
    ring
  have hex : (Xm m : ℂ) ^ (1 - s) * Complex.exp ((1 - s) * x) = (n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [show (n : ℂ) * (n : ℂ) ^ (-s) = (n : ℂ) ^ (1 - s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hn0, Complex.cpow_one]]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Xm_pos m).ne'),
      ← Complex.ofReal_log (Xm_pos m).le, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hn0]
    congr 1
    have he := Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)
    rw [Complex.ofReal_natCast] at he
    rw [show x = Real.log n - (m + 1) from logAt_Xm m hn, Xm, Real.log_exp,
      Complex.ofReal_sub, he]
    ring
  rw [ψ_eq, wt, CurveBSD.BSDSpec.Trace.Sums.weight, Complex.ofReal_div, Complex.ofReal_natCast, hden]
  field_simp
  linear_combination -(cut x : ℂ) * c * hex

def block (d : ℕ → ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ (finite_points (Xm_pos m)).toFinset, (wt n m : ℂ) * (d n * (n : ℂ) ^ (-s))

lemma diff_block (d : ℕ → ℂ) (m : ℕ) : Differentiable ℂ (block d m) := by
  intro s
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn' : 2 ≤ n := ((Set.Finite.mem_toFinset _).mp hn).1
  apply DifferentiableAt.const_mul
  exact ((differentiableAt_id.neg).const_cpow (.inl (by
    exact_mod_cast (show n ≠ 0 by omega)))).const_mul _

lemma block_eq (d : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    block d m s = (Xm m : ℂ) ^ (1 - s) * um m * test d (Xm m) (ψ m s) := by
  rw [test_eq_sum _ (Xm_pos m) (ψ_support m s), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn => ψ_identity m s (((Set.Finite.mem_toFinset _).mp hn).1) _

def first (d : ℕ → ℂ) (s : ℂ) : ℂ := ∑' m, block d m s

lemma agree {d : ℕ → ℂ} (hd : ∀ n, n < 2 → d n = 0) {s A : ℂ}
    (hs : HasSum (fun n => d n * (n : ℂ) ^ (-s)) A) : first d s = A := by
  let f : ℕ → ℂ := fun n => d n * (n : ℂ) ^ (-s)
  let g : ℕ → ℕ → ℂ := fun n m => (wt n m : ℂ) * f n
  have hrow : ∀ n, HasSum (g n) (f n) ∧ HasSum (fun m => ‖g n m‖) ‖f n‖ := by
    intro n
    rcases lt_or_ge n 2 with h | h
    · simp [g, f, hd _ h, hasSum_zero]
    · constructor
      · simpa [g] using (Complex.hasSum_ofReal.mpr (hasSum_wt h)).mul_right (f n)
      · simpa only [g, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ wt n _ from cut_nonneg _), one_mul]
          using (hasSum_wt h).mul_right ‖f n‖
  have habs : Summable (Function.uncurry g) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun n => (hrow n).2.summable,
        hs.summable.norm.congr (fun n => (hrow n).2.tsum_eq.symm)⟩
  have hb : ∀ m, block d m s = ∑' n, g n m := by
    intro m
    symm
    refine tsum_eq_sum fun n hn => ?_
    rcases lt_or_ge n 2 with h | h
    · simp [g, f, hd _ h]
    · have hw : wt n m = 0 :=
        cut_eq_zero fun hw => hn ((Set.Finite.mem_toFinset _).mpr ⟨h, hw⟩)
      simp [g, hw]
  rw [first, tsum_congr hb, habs.tsum_comm, tsum_congr (fun n => (hrow n).1.tsum_eq)]
  exact hs.tsum_eq

lemma summable_Xm {ε : ℝ} (hε : 0 < ε) : Summable (fun m => Xm m ^ (-ε)) := by
  refine ((summable_geometric_of_lt_one (Real.exp_pos (-ε)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))).mul_right (Real.exp (-ε))).congr fun m => ?_
  rw [← Real.exp_nat_mul, Xm, ← Real.exp_add, ← Real.exp_mul]
  ring_nf

lemma analytic_first {d : ℕ → ℂ} {α : ℝ} (h : Mild d α) :
    AnalyticOnNhd ℂ (first d) {s : ℂ | α + 1 / 2 < s.re} := by
  intro s hs
  change α + 1 / 2 < s.re at hs
  obtain ⟨A, hA, hAs⟩ := exists_between hs
  obtain ⟨B, hB⟩ := exists_gt s.re
  obtain ⟨R, hR⟩ := exists_gt (height s)
  let ε : ℝ := (A - (α + 1 / 2)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hA)
  obtain ⟨k, C, hC, hmild⟩ := h window compact_window ε hε
  obtain ⟨D, hD, hψ⟩ := ψ_bound A B k
  have hblk : ∀ m (z : ℂ), z.re ∈ Set.Icc A B →
      ‖block d m z‖ ≤ (C * D * Xm m ^ (-ε)) * height z ^ k := by
    intro m z hz
    rw [block_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Xm_pos m),
      Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (um_pos m).le]
    have ht := hmild (Xm m) (Xm_ge m) (ψ m z) (ψ_smooth m z) (ψ_support m z)
      (height z ^ k * D) (by have := height_pos z; positivity) (fun j hj y =>
        (hψ m z hz j hj y).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_height z) hj) hD.le))
    have hx := Xm_pos m
    have h1 : Xm m ^ (1 - z.re) * um m * ‖test d (Xm m) (ψ m z)‖ ≤
        (C * D * Xm m ^ ((α - 1 / 2 + ε) + 1 - z.re)) * height z ^ k := by
      have hmul_le : Xm m ^ (1 - z.re) * um m * ‖test d (Xm m) (ψ m z)‖ ≤
          (Xm m ^ (1 - z.re) * 1) * (C * Xm m ^ (α - 1 / 2 + ε) * (height z ^ k * D)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (um_le m) (by positivity)) ht (norm_nonneg _) (by positivity)
      refine hmul_le.trans_eq ?_
      have hpow_comb : Xm m ^ (1 - z.re) * Xm m ^ (α - 1 / 2 + ε) =
          Xm m ^ ((α - 1 / 2 + ε) + 1 - z.re) := by
        rw [← Real.rpow_add hx]
        congr 1; ring
      calc (Xm m ^ (1 - z.re) * 1) * (C * Xm m ^ (α - 1 / 2 + ε) * (height z ^ k * D))
          = (C * D * (Xm m ^ (1 - z.re) * Xm m ^ (α - 1 / 2 + ε))) * height z ^ k := by ring
        _ = (C * D * Xm m ^ ((α - 1 / 2 + ε) + 1 - z.re)) * height z ^ k := by rw [hpow_comb]
    refine h1.trans ?_
    have hle_exp : (α - 1 / 2 + ε) + 1 - z.re ≤ -ε := by dsimp only [ε]; linarith [hz.1]
    have hpow : Xm m ^ ((α - 1 / 2 + ε) + 1 - z.re) ≤ Xm m ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_Xm m) hle_exp
    have := height_pos z
    gcongr
  have ho : IsOpen (Complex.re ⁻¹' Set.Ioo A B ∩ {z : ℂ | height z < R}) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_const.add Complex.continuous_im.abs) continuous_const)
  have hw : Summable (fun m => (C * D * Xm m ^ (-ε)) * R ^ k) :=
    ((summable_Xm hε).mul_left (C * D)).mul_right (R ^ k)
  refine (Complex.differentiableOn_tsum_of_summable_norm hw
    (fun m => (diff_block d m).differentiableOn) ho ?_).analyticAt
    (ho.mem_nhds ⟨⟨hAs, hB⟩, hR⟩)
  intro m z hz
  refine (hblk m z (Set.Ioo_subset_Icc_self hz.1)).trans ?_
  have hpos_m : 0 ≤ C * D * Xm m ^ (-ε) := by have := Xm_pos m; positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos z).le hz.2.le k) hpos_m

/-- Shifted Mellin continuation matching `LSeries b s` on `Re(s) > 1`. -/
def extended (α : ℝ) (b : ℕ → ℂ) (s : ℂ) : ℂ :=
  first (fun n => b n * ((Real.rpow (n : ℝ) α : ℝ) : ℂ)) (s + α)

lemma extended_analytic {α : ℝ} {b : ℕ → ℂ}
    (h : Mild (fun n => b n * ((Real.rpow (n : ℝ) α : ℝ) : ℂ)) α) :
    AnalyticOnNhd ℂ (extended α b) {s : ℂ | 1 / 2 < s.re} := by
  intro z hz
  change 1 / 2 < z.re at hz
  have hu := analytic_first h (z + α)
    (by change α + 1 / 2 < (z + (α : ℂ)).re; rw [Complex.add_re, Complex.ofReal_re]; linarith)
  have hu' : AnalyticAt ℂ (fun w : ℂ => w + (α : ℂ)) z := analyticAt_id.add analyticAt_const
  exact hu.comp (f := fun w : ℂ => w + (α : ℂ)) hu'

lemma extended_eq_LSeries {α B : ℝ} {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ B)
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) {s : ℂ} (hs : 1 < s.re) :
    extended α b s = LSeries b s := by
  refine agree (fun n hn => ?_) ?_
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [hb0, hb1]
  have hs_sum : LSeriesSummable b s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := B) (fun n _ => hb n) hs
  refine hs_sum.hasSum.congr_fun fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [hb0]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc]
  congr 1
  change (((n : ℝ) ^ α : ℝ) : ℂ) * (n : ℂ) ^ (-(s + (α : ℂ))) = (n : ℂ) ^ (-s)
  rw [Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hn_c]
  congr 1; ring

end MellinLocal

/-! ### Part 3: Prime-power remainder analyticity on `Re(s) > 1/2` and main theorem -/

/-- Any bounded sequence supported on `< P₀` and prime powers `p^r` (`r ≥ 2`) has an L-series
analytic on `{s : ℂ | 1 / 2 < s.re}`. -/
lemma analyticOnNhd_LSeries_primePow_rem {f : ℕ → ℂ} {P₀ : ℕ}
    (hb : ∀ n, ‖f n‖ ≤ 2)
    (hsupp : ∀ n, P₀ ≤ n → f n ≠ 0 → ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r) :
    AnalyticOnNhd ℂ (LSeries f) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  change 1 / 2 < s.re at hs
  obtain ⟨σ, hσ_half, hσ_lt⟩ := exists_between hs
  have h2σ : 1 < 2 * σ := by linarith
  -- Bound `∑' n, ‖LSeries.term f z n‖` uniformly on `{z | σ < z.re}` by a summable majorant `M n`
  let M : ℕ → ℝ := fun n =>
    if n = 0 then 0
    else if n < P₀ then 2 / (n : ℝ) ^ σ
    else if (∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r) then 2 / (n : ℝ) ^ σ
    else 0
  have hM_summ : Summable M := by
    let M₁ : ℕ → ℝ := fun n => if n ≠ 0 ∧ n < P₀ then 2 / (n : ℝ) ^ σ else 0
    let M₂ : ℕ → ℝ := fun n =>
      if ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r then 2 / (n : ℝ) ^ σ else 0
    have hM₁ : Summable M₁ := summable_of_ne_finset_zero (s := Finset.range P₀) fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      simp [M₁, not_lt.mpr hn]
    have hM₂ : Summable M₂ := by
      -- Map `(p, j) : Nat.Primes × ℕ ↦ p.val ^ (j + 2)` injectively onto prime powers `p^r (r ≥ 2)`
      let φ : Nat.Primes × ℕ → ℕ := fun pj => pj.1.val ^ (pj.2 + 2)
      have hφ_inj : Function.Injective φ := by
        rintro ⟨⟨p₁, hp₁⟩, j₁⟩ ⟨⟨p₂, hp₂⟩, j₂⟩ heq
        dsimp only [φ] at heq
        have hp_eq : p₁ = p₂ := by
          have hdvd : p₁ ∣ p₂ ^ (j₂ + 2) := heq ▸ dvd_pow_self p₁ (by omega)
          exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
        subst hp_eq
        have hj_eq : j₁ + 2 = j₂ + 2 := Nat.pow_right_injective hp₁.one_lt heq
        exact Prod.ext rfl (by omega)
      have hφ_supp : ∀ n, n ∉ Set.range φ → M₂ n = 0 := by
        intro n hn
        dsimp only [M₂]
        split_ifs with hex
        · exfalso
          rcases hex with ⟨p, r, hp, hr, rfl⟩
          exact hn ⟨(⟨p, hp⟩, r - 2), by dsimp only [φ]; congr 1; omega⟩
        · rfl
      rw [← hφ_inj.summable_iff hφ_supp]
      -- Bound `(M₂ ∘ φ) (p, j) ≤ 2 * ((p : ℝ)^(-σ))^(j + 2)` and sum over `j` then `p`
      have hprod_summ : Summable (fun pj : Nat.Primes × ℕ =>
          (2 : ℝ) * ((pj.1.val : ℝ) ^ (-σ)) ^ (pj.2 + 2)) := by
        rw [summable_prod_of_nonneg (fun pj => by positivity)]
        constructor
        · intro p
          have hlt1 : (p.val : ℝ) ^ (-σ) < 1 := by
            have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
            simpa using Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith : -σ < 0)
          have hgeom := (summable_geometric_of_lt_one (by positivity) hlt1).mul_left
            (2 * ((p.val : ℝ) ^ (-σ)) ^ 2)
          refine hgeom.congr fun j => ?_
          rw [pow_add]; ring
        · have hrow : ∀ p : Nat.Primes,
              ∑' j : ℕ, (2 : ℝ) * ((p.val : ℝ) ^ (-σ)) ^ (j + 2) ≤ 8 / (p.val : ℝ) ^ (2 * σ) := by
            intro p
            have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
            have hp0 : (0 : ℝ) < p.val := by linarith
            have hlt1 : (p.val : ℝ) ^ (-σ) < 1 := by
              simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < p.val) (by linarith : -σ < 0)
            have hle34 : (p.val : ℝ) ^ (-σ) ≤ 3 / 4 := by
              have h1 : (p.val : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
                calc (p.val : ℝ) ^ (-σ)
                    ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
                  _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                norm_num
              have hnn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
              nlinarith
            have hts : ∑' j : ℕ, (2 : ℝ) * ((p.val : ℝ) ^ (-σ)) ^ (j + 2) =
                2 * ((p.val : ℝ) ^ (-σ)) ^ 2 * (1 - (p.val : ℝ) ^ (-σ))⁻¹ := by
              have hrew : (fun j : ℕ => (2 : ℝ) * ((p.val : ℝ) ^ (-σ)) ^ (j + 2)) =
                  fun j => (2 * ((p.val : ℝ) ^ (-σ)) ^ 2) * ((p.val : ℝ) ^ (-σ)) ^ j := by
                funext j; rw [pow_add]; ring
              rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
            rw [hts]
            have hinv : (1 - (p.val : ℝ) ^ (-σ))⁻¹ ≤ 4 := by
              rw [inv_le_iff_one_le_mul₀ (by linarith)]
              linarith
            have hsq_eq : ((p.val : ℝ) ^ (-σ)) ^ 2 = 1 / (p.val : ℝ) ^ (2 * σ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring,
                Real.rpow_neg hp0.le, one_div]
            rw [hsq_eq]
            have hnn : 0 ≤ 2 * (1 / (p.val : ℝ) ^ (2 * σ)) := by positivity
            calc 2 * (1 / (p.val : ℝ) ^ (2 * σ)) * (1 - (p.val : ℝ) ^ (-σ))⁻¹
                ≤ 2 * (1 / (p.val : ℝ) ^ (2 * σ)) * 4 := mul_le_mul_of_nonneg_left hinv hnn
              _ = 8 / (p.val : ℝ) ^ (2 * σ) := by ring
          have hdom : Summable (fun p : Nat.Primes => (8 : ℝ) / (p.val : ℝ) ^ (2 * σ)) := by
            have hnat : Summable (fun n : ℕ => (8 : ℝ) / (n : ℝ) ^ (2 * σ)) := by
              have h := (Real.summable_one_div_nat_rpow.mpr h2σ).mul_left 8
              exact h.congr fun n => by ring
            exact hnat.comp_injective Subtype.val_injective
          exact Summable.of_nonneg_of_le (fun p => tsum_nonneg fun _ => by positivity) hrow hdom
      refine Summable.of_nonneg_of_le (fun pj => by dsimp only [Function.comp_apply, M₂]; split_ifs <;> positivity)
        (fun pj => ?_) hprod_summ
      dsimp only [Function.comp_apply, M₂, φ]
      split_ifs
      · have hp0 : (0 : ℝ) < pj.1.val := by exact_mod_cast pj.1.prop.pos
        rw [Nat.cast_pow, ← Real.rpow_natCast ((pj.1.val : ℝ) ^ (-σ)),
          ← Real.rpow_mul hp0.le, ← Real.rpow_natCast (pj.1.val : ℝ),
          ← Real.rpow_mul hp0.le, div_eq_mul_inv, ← Real.rpow_neg hp0.le]
        have he : -σ * ((pj.2 + 2 : ℕ) : ℝ) = -(((pj.2 + 2 : ℕ) : ℝ) * σ) := by ring
        rw [he]
      · positivity
    refine Summable.of_nonneg_of_le (fun n => by dsimp only [M]; split_ifs <;> positivity)
      (fun n => ?_) (hM₁.add hM₂)
    dsimp only [M, M₁, M₂]
    split_ifs <;> first | tauto | linarith [show (0 : ℝ) ≤ 2 / (n : ℝ) ^ σ by positivity]
  have ho : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (LSeries f) {z : ℂ | σ < z.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hM_summ (fun n => ?_) ho (fun n z hz => ?_)
    · intro z _
      by_cases hn : n = 0
      · subst hn
        simp only [LSeries.term_zero]
        exact differentiableWithinAt_const 0
      · have hfn : (fun w : ℂ => LSeries.term f w n) = fun w => f n / (n : ℂ) ^ w :=
          funext fun w => LSeries.term_of_ne_zero hn f w
        rw [hfn]
        refine (differentiableAt_const _).div ?_ ?_ |>.differentiableWithinAt
        · exact differentiableAt_id.const_cpow (.inl (by exact_mod_cast hn))
        · exact Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
    · by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero, M]
      · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        by_cases hfn0 : f n = 0
        · rw [LSeries.term_of_ne_zero hn, hfn0, zero_div, norm_zero]
          dsimp only [M]; split_ifs <;> positivity
        · rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          have hpow : (n : ℝ) ^ σ ≤ (n : ℝ) ^ z.re :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_of_lt hz)
          have hbd : ‖f n‖ / (n : ℝ) ^ z.re ≤ 2 / (n : ℝ) ^ σ :=
            calc ‖f n‖ / (n : ℝ) ^ z.re
                ≤ 2 / (n : ℝ) ^ z.re := div_le_div_of_nonneg_right (hb n) (by positivity)
              _ ≤ 2 / (n : ℝ) ^ σ := div_le_div_of_nonneg_left zero_le_two (by positivity) hpow
          dsimp only [M]
          rw [ite_eq_right hn]
          by_cases hlt : n < P₀
          · rw [ite_eq_left hlt]; exact hbd
          · rw [ite_eq_right hlt, ite_eq_left (hsupp n (not_lt.mp hlt) hfn0)]
            exact hbd
  exact hdiff.analyticAt (ho.mem_nhds hσ_lt)

/-- **Main Bridge Theorem of `MellinNonvanishing`**:
Given `Sums.Mild` for the prime-supported split-prime sequence `p ↦ p^(4k) * χ(p) * 2 cos(8k θ_p)`
(`p ≥ P₀, p ≡ 1 (mod 4)`), there exists a holomorphic function `G : ℂ → ℂ` on `{s | 1 / 2 < s.re}`
such that:
1. `gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k) s = Complex.exp (G s)` for ALL `1 / 2 < s.re`,
2. `G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * k)) s` for ALL `1 < s.re`. -/
theorem exists_holomorphic_log_of_mild {q k P₀ : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q)
    (hMild : Mild
      (fun n => (if P₀ ≤ n ∧ n.Prime ∧ n % 4 = 1 then
        χ n * ((2 * Real.cos (8 * (k : ℝ) * primeAngle n) : ℝ) : ℂ) else 0) *
        ((Real.rpow (n : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ))
      ((4 * k : ℕ) : ℝ)) :
    ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s)) ∧
      (∀ s : ℂ, 1 < s.re →
        G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s) := by
  let χG := liftDirichletToGaussian q χ
  let m : ℤ := 8 * (k : ℤ)
  have hd : (q : GaussianInt) ≠ 0 := natCast_gaussianInt_ne_zero q
  have hc : IsCompatibleGrossenChar χG m := isCompatibleGrossenChar_liftDirichletToGaussian q χ k
  have hnt : χG ≠ 1 ∨ m ≠ 0 := Or.inr (by dsimp only [m]; omega)
  let P₁ : ℕ := max P₀ 3
  -- Define main prime sequence `b` (matching `hMild`) and remainder `rem = gGrossenLogCoeffM - b`
  let b : ℕ → ℂ := fun n =>
    if P₀ ≤ n ∧ n.Prime ∧ n % 4 = 1 then
      χ n * ((2 * Real.cos (8 * (k : ℝ) * primeAngle n) : ℝ) : ℂ)
    else 0
  let rem : ℕ → ℂ := fun n => gGrossenLogCoeffM χG m n - b n
  have hb_bd : ∀ n, ‖b n‖ ≤ 2 := by
    intro n
    dsimp only [b]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      have hχ1 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
      have hcos : |Real.cos (8 * (k : ℝ) * primeAngle n)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [norm_nonneg (χ n), abs_nonneg (Real.cos (8 * (k : ℝ) * primeAngle n))]
    · simp
  have hrem_bd : ∀ n, ‖rem n‖ ≤ 2 := by
    intro n
    dsimp only [rem, b]
    by_cases hcond : P₀ ≤ n ∧ n.Prime ∧ n % 4 = 1
    · rw [ite_eq_left hcond, gGrossenLogCoeffM_lift_split_prime q χ k hcond.2.1 hcond.2.2, sub_self, norm_zero]
      norm_num
    · rw [ite_eq_right hcond, sub_zero]
      exact norm_gGrossenLogCoeffM_le hd χG m n
  have hrem_supp : ∀ n, P₁ ≤ n → rem n ≠ 0 → ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r := by
    intro n hn hne
    have hnP0 : P₀ ≤ n := (le_max_left P₀ 3).trans hn
    have hn3 : 3 ≤ n := (le_max_right P₀ 3).trans hn
    by_cases hnp : n.Prime
    · exfalso
      apply hne
      dsimp only [rem, b]
      by_cases hmod : n % 4 = 1
      · rw [ite_eq_left ⟨hnP0, hnp, hmod⟩, gGrossenLogCoeffM_lift_split_prime q χ k hnp hmod, sub_self]
      · rw [ite_eq_right (fun h => hmod h.2.2), sub_zero]
        exact gGrossenLogCoeffM_inert_prime χG m hnp (by omega) hmod
    · have hne' : gGrossenLogCoeffM χG m n ≠ 0 := by
        dsimp only [rem, b] at hne
        rwa [ite_eq_right (fun h => hnp h.2.1), sub_zero] at hne
      exact exists_prime_pow_ge_two_of_gGrossenLogCoeffM_ne_zero χG m (by omega) hnp hne'
  have hG1_an : AnalyticOnNhd ℂ (MellinLocal.extended ((4 * k : ℕ) : ℝ) b) {s : ℂ | 1 / 2 < s.re} :=
    MellinLocal.extended_analytic hMild
  have hG2_an : AnalyticOnNhd ℂ (LSeries rem) {s : ℂ | 1 / 2 < s.re} :=
    analyticOnNhd_LSeries_primePow_rem hrem_bd hrem_supp
  let G : ℂ → ℂ := fun s => MellinLocal.extended ((4 * k : ℕ) : ℝ) b s + LSeries rem s
  have hG_an : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re} := hG1_an.add hG2_an
  have hG_eq : ∀ s : ℂ, 1 < s.re → G s = LSeries (gGrossenLogCoeffM χG m) s := by
    intro s hs
    have h1 : MellinLocal.extended ((4 * k : ℕ) : ℝ) b s = LSeries b s :=
      MellinLocal.extended_eq_LSeries hb_bd (by simp [b, Nat.not_prime_zero])
        (by simp [b, Nat.not_prime_one]) hs
    have hs_b : LSeriesSummable b s :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ => hb_bd n) hs
    have hs_rem : LSeriesSummable rem s :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ => hrem_bd n) hs
    dsimp only [G]
    rw [h1, ← LSeries_add hs_b hs_rem]
    refine LSeries_congr (fun {n} _ => ?_) s
    simp only [Pi.add_apply, rem]; ring
  -- Identity theorem on `{s : ℂ | 1 / 2 < s.re}` comparing `gGrossenLFunctionM` and `exp ∘ G`
  have hL_an : AnalyticOnNhd ℂ (gGrossenLFunctionM χG m) {s : ℂ | 1 / 2 < s.re} :=
    fun s hs => gGrossenLFunctionM_analyticAt hd hc hnt hs
  have hexpG_an : AnalyticOnNhd ℂ (fun s => Complex.exp (G s)) {s : ℂ | 1 / 2 < s.re} :=
    fun s hs => (hG_an s hs).cexp
  have heq_open : gGrossenLFunctionM χG m =ᶠ[𝓝 (2 : ℂ)] (fun s => Complex.exp (G s)) := by
    have hmem : {s : ℂ | (1 : ℝ) < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    rw [gGrossenLFunctionM_eq_LSeries hd hs,
      LSeries_gGrossenDirCoeffM_eq_exp_gGrossenLogCoeffM hd hc hs, hG_eq s hs]
  have hconn : IsPreconnected {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    (convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
  have heq_all : Set.EqOn (gGrossenLFunctionM χG m) (fun s => Complex.exp (G s))
      {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hexpG_an hconn (by norm_num : (2 : ℂ) ∈ {s : ℂ | (1 / 2 : ℝ) < s.re}) heq_open
  exact ⟨G, hG_an, fun s hs => heq_all hs, hG_eq⟩

end

end GaussianNormMinor
