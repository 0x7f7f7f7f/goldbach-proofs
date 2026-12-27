import Conjectures.GaussianBeal.CubeLargePair.PairMeasure

/- The splitting argument is adapted from GaussianBeal.CubeLargePair.PairD.
   For a rational ratio of two Gaussian powers only the negative triple
   of a square can force a rational quadratic code. -/
noncomputable section

namespace G347D
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open PairN

open GaussDSharp (pair_split Estimate)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma rat_add_i_eq_zero {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : (u : K) + (v : K) * i = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hne
    have hneK : (v : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_eq : i = -((u / v : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK, div_eq_zero_iff]
      left; linear_combination h
    have hq : (u / v) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      have := congrArg (fun z : K => z ^ 2) hi_eq
      rw [hi, neg_sq] at this
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact this.symm
    nlinarith [sq_nonneg (u / v)]
  subst hv
  rw [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_injective (α := K) (by simpa using h), rfl⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma gauss_div_rat {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    (X Y : GaussianInt) (hY : Y ≠ 0) :
    ∃ q₀ q₁ : ℚ, embG i hi X / embG i hi Y = (q₀ : K) + (q₁ : K) * i := by
  let q₀ : ℚ := (X.re * Y.re + X.im * Y.im : ℤ) / (gN Y : ℚ)
  let q₁ : ℚ := (X.im * Y.re - X.re * Y.im : ℤ) / (gN Y : ℚ)
  refine ⟨q₀, q₁, ?_⟩
  have hYne := embG_ne_zero i hi hY
  have hNpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY
  have hNne : ((gN Y : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hNpos.ne'
  have hmul := embG_mul_conj i hi Y
  rw [div_eq_iff hYne]
  dsimp only [q₀, q₁]
  push_cast
  have hNeq : (gN Y : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
    have : ((gN Y : ℤ) : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
      rw [gN_eq_sq]; push_cast; ring
    simpa using this
  field_simp [show (gN Y : K) ≠ 0 by simpa using hNne]
  simp only [embG_apply]
  linear_combination ((X.re : K) * (Y.im : K) ^ 2 - (X.im : K) * (Y.re : K) * (Y.im : K)) * hi +
    ((X.re : K) + (X.im : K) * i) * hNeq

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma pair_split347 {w i x y u : Qbar} {a b c : GaussianInt} {l m n : ℕ}
    (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (heqn : a ^ l + b ^ m = c ^ n)
    (hno_neg : ¬ ∃ q : ℚ, embG i hi (c ^ n) = -3*(q : Qbar)^2 * embG i hi (b ^ m))
    (hx : x ^ 2 = embG i hi (b ^ m)) (hy : y ^ 2 = embG i hi (c ^ n))
    (hv : u ^ 3 * (x - y) = x + y) :
    Nonrational w u ∧ CanSplit i w (Quadratic.slope w u) := by
  let X := b ^ m
  let Y := c ^ n
  have hX0 : X ≠ 0 := pow_ne_zero m hb0
  have hY0 : Y ≠ 0 := pow_ne_zero n hc0
  have hdiff_eq : X - Y = -(a ^ l) := by dsimp [X, Y]; linear_combination heqn
  have hXY_ne : X - Y ≠ 0 := by rw [hdiff_eq]; exact neg_ne_zero.mpr (pow_ne_zero l ha0)
  have hXY_emb : embG i hi X - embG i hi Y ≠ 0 := by
    rw [← map_sub]; exact embG_ne_zero i hi hXY_ne
  have hxy_ne : x - y ≠ 0 := by
    intro h0
    apply hXY_emb
    rw [← hx, ← hy, sq_sub_sq, h0, mul_zero]
  have hu : u ^ 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hv
    have hxy : x = -y := eq_neg_of_add_eq_zero_left hv.symm
    apply hXY_emb
    rw [← hx, ← hy, hxy, neg_sq, sub_self]
  obtain ⟨u₀, u₁, hz_rat⟩ := gauss_div_rat hi X Y hY0
  have hz_ne1 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 1 := by
    intro h1
    rw [← hz_rat, div_eq_one_iff_eq (embG_ne_zero i hi hY0)] at h1
    exact hXY_emb (sub_eq_zero.mpr h1)
  have hz_ne0 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 0 := by
    rw [← hz_rat]; exact div_ne_zero (embG_ne_zero i hi hX0) (embG_ne_zero i hi hY0)
  have hrel (ρ r : Qbar) (hρ : ρ ^ 2 = -3) (he : (u ^ 3) ^ 2 - 1 = ρ * r * u ^ 3) :
      r ^ 2 = (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) := by
    have hv' : ((u ^ 3) ^ 2 - 1) * (x - y) ^ 2 = 4 * x * y := by
      rw [sub_mul, ← mul_pow, hv]; ring
    have ht : 4 * x * y = ρ * r * (embG i hi X - embG i hi Y) := by
      rw [← hv', he, ← hx, ← hy, sq_sub_sq, show (x - y) ^ 2 = (x - y) * (x - y) by ring]
      linear_combination ρ * r * (x - y) * hv
    have hh := congrArg (fun z : Qbar => z ^ 2) ht
    simp only [mul_pow, hx, hy, hρ] at hh
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))]
    linear_combination hh
  obtain ⟨q₀, q₁, hq_rat⟩ := gauss_div_rat hi (-16 * X * Y) (3 * (X - Y) ^ 2)
    (mul_ne_zero (by decide) (pow_ne_zero 2 hXY_ne))
  have hq_eq : (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) =
      (q₀ : Qbar) + (q₁ : Qbar) * i := by
    simpa [map_mul, map_neg, map_sub, map_pow, map_ofNat] using hq_rat
  by_cases hq1 : q₁ = 0
  · have hnsq : ¬ IsSquare q₀ := by
      have hz_inv : ∃ s : ℚ, ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 /
          ((u₀ : Qbar) + (u₁ : Qbar) * i) = (s : Qbar) := by
        have hq0_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
          have hnum := (div_eq_zero_iff.mp hq_eq).resolve_right
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))
          exact mul_ne_zero (mul_ne_zero (by norm_num) (embG_ne_zero i hi hX0))
            (embG_ne_zero i hi hY0) hnum
        refine ⟨-16 / (3 * q₀), ?_⟩
        rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
        rw [← hz_rat]
        have hY_ne := embG_ne_zero i hi hY0
        have hX_ne := embG_ne_zero i hi hX0
        have hq0K : (q₀ : Qbar) ≠ 0 := Rat.cast_ne_zero.mpr hq0_ne
        push_cast
        rw [eq_div_iff (mul_ne_zero (by norm_num) hq0K)]
        have hq' := (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))).mp hq_eq
        field_simp [hY_ne, hX_ne]
        linear_combination -hq'
      obtain ⟨s, hs⟩ := hz_inv
      have hnorm_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := by
        by_contra! hle
        have h0 : u₀ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        have h1 : u₁ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        apply hz_ne0
        simp [h0, h1]
      have him_eq : u₁ * (u₀ ^ 2 + u₁ ^ 2 - 1) = 0 := by
        have hclear : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 =
            (s : Qbar) * ((u₀ : Qbar) + (u₁ : Qbar) * i) :=
          (div_eq_iff hz_ne0).mp hs
        have hpair := rat_add_i_eq_zero hi
          (u := u₀ ^ 2 - u₁ ^ 2 - 2 * u₀ + 1 - s * u₀)
          (v := 2 * u₀ * u₁ - 2 * u₁ - s * u₁) (by
            push_cast; linear_combination hclear - (u₁ : Qbar) ^ 2 * hi)
        by_cases hu1 : u₁ = 0
        · simp [hu1]
        · have hs_eq : s = 2 * u₀ - 2 := by
            have := hpair.2
            have : u₁ * (2 * u₀ - 2 - s) = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_left hu1
            linarith
          rw [hs_eq] at hpair
          have hu01 : u₀ ^ 2 + u₁ ^ 2 - 1 = 0 := by linarith [hpair.1]
          rw [hu01, mul_zero]
      rcases mul_eq_zero.mp him_eq with hu1 | hunit
      · have hXeq : embG i hi X = (u₀ : Qbar) * embG i hi Y := by
          rw [hu1, Rat.cast_zero, zero_mul, add_zero] at hz_rat
          exact (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
        have hu0_ne : u₀ ≠ 0 := by
          rintro rfl; rw [Rat.cast_zero, zero_mul] at hXeq
          exact embG_ne_zero i hi hX0 hXeq
        have hq0_eq : q₀ = -16 * u₀ / (3 * (u₀ - 1) ^ 2) := by
          rw [hq1, Rat.cast_zero, zero_mul, add_zero, hXeq] at hq_eq
          have hY_ne := embG_ne_zero i hi hY0
          have hu1_ne : (u₀ : Qbar) - 1 ≠ 0 := by
            intro h0; apply hXY_emb; rw [hXeq]; linear_combination embG i hi Y * h0
          have h1 : (q₀ : Qbar) = ((-16 * u₀ / (3 * (u₀ - 1) ^ 2) : ℚ) : Qbar) := by
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hu1_ne]
          exact Rat.cast_injective (α := Qbar) h1
        rintro ⟨r, hr⟩
        have hden : 0 < 3 * (u₀ - 1) ^ 2 := by
          have : u₀ ≠ 1 := by
            rintro rfl; apply hz_ne1; simp [hu1]
          positivity
        apply hno_neg
        let q := r * (u₀-1) / (4*u₀)
        have hdisc := (div_eq_iff hden.ne').mp (hq0_eq.symm.trans hr)
        have hrat : -3*q^2*u₀ = 1 := by
          dsimp [q]
          field_simp [hu0_ne]
          nlinarith only [hdisc]
        have he : -3*(q:Qbar)^2*(u₀:Qbar) = 1 := by exact_mod_cast hrat
        refine ⟨q, ?_⟩
        change embG i hi Y = -3*(q:Qbar)^2 * embG i hi X
        rw [hXeq, ← mul_assoc, he, one_mul]
      · have hN_ratio : ((gN X : ℚ) / (gN Y : ℚ)) = u₀ ^ 2 + u₁ ^ 2 := by
          have hXeq : embG i hi X = ((u₀ : Qbar) + (u₁ : Qbar) * i) * embG i hi Y :=
            (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hXeq
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ ((u₀ : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 = ((u₀ ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hNX_eq_NY : gN X = gN Y := by
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          have : (gN X : ℚ) = (gN Y : ℚ) := by
            rw [← div_eq_one_iff_eq hYpos.ne', hN_ratio]; linarith
          exact_mod_cast this
        have hNa_ratio : ((gN (X - Y) : ℚ) / (gN Y : ℚ)) = (u₀ - 1) ^ 2 + u₁ ^ 2 := by
          have hsub : embG i hi (X - Y) = (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i) * embG i hi Y := by
            have hXeq := (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
            rw [map_sub, hXeq]; push_cast; ring
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hsub
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 =
              (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hq0_val : q₀ = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
          have h1 : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 / ((u₀ : Qbar) + (u₁ : Qbar) * i) =
              -(((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) := by
            rw [div_eq_iff hz_ne0]
            push_cast
            have hunit' : (u₀ : Qbar) ^ 2 + (u₁ : Qbar) ^ 2 - 1 = 0 := by exact_mod_cast hunit
            linear_combination ((u₁ : Qbar) ^ 2) * hi + ((u₀ : Qbar) - 1 + (u₁ : Qbar) * i) * hunit'
          have h2 : (q₀ : Qbar) = ((16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) : ℚ) : Qbar) := by
            rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
            rw [← hz_rat] at h1
            have hY_ne := embG_ne_zero i hi hY0
            have hX_ne := embG_ne_zero i hi hX0
            have hNa_ne : (gN (X - Y) : Qbar) ≠ 0 := by
              exact_mod_cast (gN_pos_iff.mpr hXY_ne).ne'
            have hNa_eq : (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) = (gN (X - Y) : Qbar) / (gN Y : Qbar) := by
              rw [← hNa_ratio]; push_cast; rfl
            rw [hNa_eq] at h1
            have hYpos' : (gN Y : Qbar) ≠ 0 := by exact_mod_cast (gN_pos_iff.mpr hY0).ne'
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hX_ne, hXY_emb, hNa_ne, hYpos'] at h1 ⊢
            linear_combination -h1
          exact Rat.cast_injective (α := Qbar) h2
        rintro ⟨r, hr⟩
        rw [← sq] at hr
        have hr_eq : (r.num : ℚ) ^ 2 * (3 * (gN (X - Y) : ℚ)) =
            (r.den : ℚ) ^ 2 * (16 * (gN Y : ℚ)) := by
          have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
          have hna : (gN (X - Y) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gN_pos_iff.mpr hXY_ne).ne'
          have h1 : (r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2 = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
            rw [← div_pow, Rat.num_div_den, ← hr, hq0_val]
          field_simp [hden, hna] at h1
          linarith
        have hnat : r.num.natAbs ^ 2 * (3 * gN (X - Y)) = r.den ^ 2 * (16 * gN Y) := by
          have hint : (r.num ^ 2 : ℤ) * (3 * gN (X - Y) : ℤ) = (r.den ^ 2 : ℤ) * (16 * gN Y : ℤ) := by
            exact_mod_cast hr_eq
          have h := congrArg Int.natAbs hint
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h
        have hr_num_ne : r.num.natAbs ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide), zero_mul] at hnat
          have : 0 < r.den ^ 2 * (16 * gN Y) := by
            have := r.pos
            have := gN_pos_iff.mpr hY0
            positivity
          omega
        have hfac := congrArg (fun m : ℕ => m.factorization 3) hnat
        rw [Nat.factorization_mul (pow_ne_zero 2 hr_num_ne) (mul_ne_zero (by decide) (gN_pos_iff.mpr hXY_ne).ne'),
            Nat.factorization_mul (pow_ne_zero 2 r.den_ne_zero) (mul_ne_zero (by decide) (gN_pos_iff.mpr hY0).ne'),
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hXY_ne).ne',
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hY0).ne',
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 16)] at hfac
        obtain ⟨k1, hk1⟩ := three_val_even (X - Y) hXY_ne
        obtain ⟨k2, hk2⟩ := three_val_even Y hY0
        omega
    have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
      have hrq : r ^ 2 = q₀ := Rat.cast_injective (α := Qbar) (by push_cast; exact hsq)
      exact hnsq ⟨r, by rw [← sq]; exact hrq.symm⟩
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inr (Or.inr ?_)⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    have hsq := hrel (w - w ^ 2) (Quadratic.code (Quadratic.slope w u)) hρ hcode
    rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
    exact ⟨none, q₀, hnsq, hsq⟩
  · have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq] at hsq
      have h0 := rat_add_i_eq_zero hi (u := q₀ - r ^ 2) (v := q₁) (by push_cast; linear_combination -hsq)
      exact hq1 h0.2
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inl ?_⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    let t := Quadratic.slope w u
    have hsq := hrel (w - w ^ 2) (Quadratic.code t) hρ hcode
    rw [hq_eq] at hsq
    intro σ τ hst
    have hcm (η : Qbar →+* ℂ) : η (Quadratic.code t) = Quadratic.code (η t) := by
      simpa [Quadratic.value] using Quadratic.value_map none η t
    have hσ := congrArg σ hsq
    have hτ := congrArg τ hsq
    simp only [map_pow, map_add, map_mul, map_ratCast, hcm] at hσ hτ
    rw [hst] at hσ
    have hdiff : (q₁ : ℂ) * σ i = (q₁ : ℂ) * τ i := by linear_combination hσ.symm.trans hτ
    exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr hq1) hdiff

end G347D
end
