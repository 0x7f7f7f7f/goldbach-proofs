import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.VaughanTypeI
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Contract: Large-`q` Minor-Arc Bound via Gaussian Vaughan Decomposition

Combines:
1. Prime-to-`gLambda` comparison (`heckePrimeSum_sub_gLambda_sum_le`).
2. Pointwise Gaussian Vaughan identity (`gaussian_vaughan_identity`) with `U = V = ⌊X^(1/6)⌋₊`.
3. Exact divisor-pair bijections rewriting the Type I₁, Type I₂, and Type II divisor sums as
   `vaughanTypeISum` and `vaughanTypeIISum` (up to small-norm `gnorm z ≤ U` terms of size
   `O(X^(1/5))`).
4. `vaughanTypeISum_bound` (`O(k * X^(96/100))`) and `vaughanTypeIISum_bound` (`O(X^(49/50))`).

Exports `stage4_large_q_bound`, matching the exact Stage 1 / Stage 5 contract.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Finset GaussianChen Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-- Bijection rewriting a Type I divisor sum over `z ∈ gPrimaryBall (2*X)` as `vaughanTypeISum`. -/
lemma sum_divisors_eq_vaughanTypeISum (D X k : ℕ) (α : ℝ)
    (c : GaussianInt → ℝ) (wt : ℕ → ℝ) :
    (∑ z ∈ gPrimaryBall (2 * X),
      (∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ D),
        ((c d * wt (gnorm (primary (z / d))) : ℝ) : ℂ)) *
        gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) =
      vaughanTypeISum D X k α c wt := by
  have hLHS : (∑ z ∈ gPrimaryBall (2 * X),
      (∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ D),
        ((c d * wt (gnorm (primary (z / d))) : ℝ) : ℂ)) *
        gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) =
      ∑ p ∈ (gPrimaryBall (2 * X)).sigma (fun z => (gDivisors z).filter (fun d => gnorm d ≤ D)),
        ((c p.2 * wt (gnorm (primary (p.1 / p.2))) : ℝ) : ℂ) *
          gAngChar (2 * (k : ℤ)) p.1 * phase α (gnorm p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  have hRHS : vaughanTypeISum D X k α c wt =
      ∑ q ∈ (gPrimaryBall D).sigma (fun d => gPrimaryBall (2 * X / gnorm d)),
        ((c q.1 * wt (gnorm q.2) : ℝ) : ℂ) *
          gAngChar (2 * (k : ℤ)) (q.1 * q.2) * phase α (gnorm (q.1 * q.2)) := by
    unfold vaughanTypeISum
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [gAngChar_mul]; push_cast; ring
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨p.2, primary (p.1 / p.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨z, d⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hz, hdf⟩
    rcases Finset.mem_filter.mp hdf with ⟨hd, hdD⟩
    have hdp : IsPrimary d := (mem_gDivisors.mp hd).2.1
    have hd_pos : 0 < gnorm d := (gnorm_pos_iff d).mpr (isPrimary_ne_zero hdp)
    have hgn_z : gnorm z = gnorm d * gnorm (primary (z / d)) := gnorm_eq_mul_cofactor hd
    have hgn_le : gnorm (primary (z / d)) ≤ 2 * X / gnorm d := by
      rw [Nat.le_div_iff_mul_le hd_pos, mul_comm, ← hgn_z]
      exact (mem_gPrimaryBall.mp hz).2
    exact Finset.mem_sigma.mpr ⟨mem_gPrimaryBall.mpr ⟨hdp, hdD⟩,
      mem_gPrimaryBall.mpr ⟨(mem_gDivisors.mp (cofactor_mem_gDivisors hd)).2.1, hgn_le⟩⟩
  · rintro ⟨z₁, d₁⟩ hp1 ⟨z₂, d₂⟩ hp2 heq
    have hd_eq : d₁ = d₂ := by simpa using congrArg Sigma.fst heq
    have hw_eq : primary (z₁ / d₁) = primary (z₂ / d₂) := by simpa using congrArg Sigma.snd heq
    rcases Finset.mem_sigma.mp hp1 with ⟨hz1, hdf1⟩
    rcases Finset.mem_sigma.mp hp2 with ⟨hz2, hdf2⟩
    have h1 := primary_mul_cofactor (Finset.mem_filter.mp hdf1).1
    have h2 := primary_mul_cofactor (Finset.mem_filter.mp hdf2).1
    rw [primary_eq_self (mem_gPrimaryBall.mp hz1).1] at h1
    rw [primary_eq_self (mem_gPrimaryBall.mp hz2).1] at h2
    dsimp only at h1 h2
    have hz_eq : z₁ = z₂ := by rw [← h1, ← h2, hw_eq, hd_eq]
    subst hz_eq; subst hd_eq; rfl
  · rintro ⟨d, w⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨hd, hw⟩
    obtain ⟨hdp, hdD⟩ := mem_gPrimaryBall.mp hd
    obtain ⟨hwp, hwle⟩ := mem_gPrimaryBall.mp hw
    have hd0 : d ≠ 0 := isPrimary_ne_zero hdp
    have hw0 : w ≠ 0 := isPrimary_ne_zero hwp
    have hd_pos : 0 < gnorm d := (gnorm_pos_iff d).mpr hd0
    let z := primary (d * w)
    have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hd0 hw0)
    have hz_gn : gnorm z ≤ 2 * X := by
      dsimp only [z]
      rw [gnorm_primary, gnorm_mul]
      have := (Nat.le_div_iff_mul_le hd_pos).mp hwle
      linarith [mul_comm (gnorm w) (gnorm d)]
    have hd_dvd_z : d ∈ gDivisors z :=
      mem_gDivisors.mpr ⟨isPrimary_ne_zero hzp, hdp, by
        dsimp only [z]; rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right d w⟩
    have hcof : primary (z / d) = w := by
      have h1 := primary_mul_cofactor hd_dvd_z
      rw [primary_eq_self hzp] at h1
      have hass : Associated (d * primary (z / d)) (d * w) := associated_iff_primary_eq.mpr h1
      rcases hass with ⟨u, hu⟩
      have hass' : Associated (primary (z / d)) w := ⟨u, mul_left_cancel₀ hd0 (by linear_combination hu)⟩
      exact primary_unique (mem_gDivisors.mp (cofactor_mem_gDivisors hd_dvd_z)).2.1 hwp hass'
    refine ⟨⟨z, d⟩, Finset.mem_sigma.mpr ⟨mem_gPrimaryBall.mpr ⟨hzp, hz_gn⟩,
      Finset.mem_filter.mpr ⟨hd_dvd_z, hdD⟩⟩, ?_⟩
    simp only [hcof]
  · rintro ⟨z, d⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hz, hdf⟩
    have hmul : primary (d * primary (z / d)) = z := by
      rw [primary_mul_cofactor (Finset.mem_filter.mp hdf).1, primary_eq_self (mem_gPrimaryBall.mp hz).1]
    have hang : gAngChar (2 * (k : ℤ)) (d * primary (z / d)) = gAngChar (2 * (k : ℤ)) z := by
      rw [← gAngChar_primary, hmul]
    have hgn : gnorm (d * primary (z / d)) = gnorm z := by
      rw [← gnorm_primary (d * primary (z / d)), hmul]
    dsimp only
    rw [hang, hgn]

/-- Exact bijection rewriting the Vaughan Type II divisor sum over `z ∈ gPrimaryBall (2*X)` with `U < gnorm z`
as `vaughanTypeIISum U U X k α`. -/
lemma sum_divisors_eq_vaughanTypeIISum (U X k : ℕ) (α : ℝ) :
    (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z),
      (∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ U < gnorm (primary (z / m))),
        ((vaughanA U m * gLambda (primary (z / m)) : ℝ) : ℂ)) *
        gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) =
      vaughanTypeIISum U U X k α := by
  have hLHS : (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z),
      (∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ U < gnorm (primary (z / m))),
        ((vaughanA U m * gLambda (primary (z / m)) : ℝ) : ℂ)) *
        gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)) =
      ∑ p ∈ ((gPrimaryBall (2 * X)).filter (fun z => U < gnorm z)).sigma
          (fun z => (gDivisors z).filter (fun m => U < gnorm m ∧ U < gnorm (primary (z / m)))),
        ((vaughanA U p.2 * gLambda (primary (p.1 / p.2)) : ℝ) : ℂ) *
          gAngChar (2 * (k : ℤ)) p.1 * phase α (gnorm p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  have hRHS : vaughanTypeIISum U U X k α =
      ∑ q ∈ ((gPrimaryBall (2 * X)).filter (fun m => U < gnorm m)).sigma
          (fun m => (gPrimaryBall (2 * X / gnorm m)).filter (fun n => U < gnorm n)),
        ((vaughanA U q.1 * gLambda q.2 : ℝ) : ℂ) *
          gAngChar (2 * (k : ℤ)) (q.1 * q.2) * phase α (gnorm (q.1 * q.2)) := by
    unfold vaughanTypeIISum
    rw [Finset.sum_sigma]
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨p.2, primary (p.1 / p.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨z, m⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hzf, hmf⟩
    have hz := (Finset.mem_filter.mp hzf).1
    rcases Finset.mem_filter.mp hmf with ⟨hm, hmU, hnU⟩
    have hmp : IsPrimary m := (mem_gDivisors.mp hm).2.1
    have hm_pos : 0 < gnorm m := (gnorm_pos_iff m).mpr (isPrimary_ne_zero hmp)
    have hgn_z : gnorm z = gnorm m * gnorm (primary (z / m)) := gnorm_eq_mul_cofactor hm
    have hm_le : gnorm m ≤ 2 * X :=
      (gnorm_le_of_dvd (isPrimary_ne_zero (mem_gPrimaryBall.mp hz).1) (mem_gDivisors.mp hm).2.2).trans
        (mem_gPrimaryBall.mp hz).2
    have hn_le : gnorm (primary (z / m)) ≤ 2 * X / gnorm m := by
      rw [Nat.le_div_iff_mul_le hm_pos, mul_comm, ← hgn_z]
      exact (mem_gPrimaryBall.mp hz).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨mem_gPrimaryBall.mpr ⟨hmp, hm_le⟩, hmU⟩,
      Finset.mem_filter.mpr ⟨mem_gPrimaryBall.mpr ⟨(mem_gDivisors.mp (cofactor_mem_gDivisors hm)).2.1, hn_le⟩, hnU⟩⟩
  · rintro ⟨z₁, m₁⟩ hp1 ⟨z₂, m₂⟩ hp2 heq
    have hm_eq : m₁ = m₂ := by simpa using congrArg Sigma.fst heq
    have hn_eq : primary (z₁ / m₁) = primary (z₂ / m₂) := by simpa using congrArg Sigma.snd heq
    rcases Finset.mem_sigma.mp hp1 with ⟨hzf1, hmf1⟩
    rcases Finset.mem_sigma.mp hp2 with ⟨hzf2, hmf2⟩
    have h1 := primary_mul_cofactor (Finset.mem_filter.mp hmf1).1
    have h2 := primary_mul_cofactor (Finset.mem_filter.mp hmf2).1
    rw [primary_eq_self (mem_gPrimaryBall.mp (Finset.mem_filter.mp hzf1).1).1] at h1
    rw [primary_eq_self (mem_gPrimaryBall.mp (Finset.mem_filter.mp hzf2).1).1] at h2
    dsimp only at h1 h2
    have hz_eq : z₁ = z₂ := by rw [← h1, ← h2, hn_eq, hm_eq]
    subst hz_eq; subst hm_eq; rfl
  · rintro ⟨m, n⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨hmf, hnf⟩
    rcases Finset.mem_filter.mp hmf with ⟨hm, hmU⟩
    rcases Finset.mem_filter.mp hnf with ⟨hn, hnU⟩
    obtain ⟨hmp, _⟩ := mem_gPrimaryBall.mp hm
    obtain ⟨hnp, hnle⟩ := mem_gPrimaryBall.mp hn
    have hm0 : m ≠ 0 := isPrimary_ne_zero hmp
    have hn0 : n ≠ 0 := isPrimary_ne_zero hnp
    have hm_pos : 0 < gnorm m := (gnorm_pos_iff m).mpr hm0
    have hn_pos : 1 ≤ gnorm n := (gnorm_pos_iff n).mpr hn0
    let z := primary (m * n)
    have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hn0)
    have hz_gn : gnorm z ≤ 2 * X := by
      dsimp only [z]
      rw [gnorm_primary, gnorm_mul]
      have := (Nat.le_div_iff_mul_le hm_pos).mp hnle
      linarith [mul_comm (gnorm n) (gnorm m)]
    have hz_gtU : U < gnorm z := by
      dsimp only [z]; rw [gnorm_primary, gnorm_mul]
      nlinarith
    have hm_dvd_z : m ∈ gDivisors z :=
      mem_gDivisors.mpr ⟨isPrimary_ne_zero hzp, hmp, by
        dsimp only [z]; rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right m n⟩
    have hcof : primary (z / m) = n := by
      have h1 := primary_mul_cofactor hm_dvd_z
      rw [primary_eq_self hzp] at h1
      have hass : Associated (m * primary (z / m)) (m * n) := associated_iff_primary_eq.mpr h1
      rcases hass with ⟨u, hu⟩
      have hass' : Associated (primary (z / m)) n := ⟨u, mul_left_cancel₀ hm0 (by linear_combination hu)⟩
      exact primary_unique (mem_gDivisors.mp (cofactor_mem_gDivisors hm_dvd_z)).2.1 hnp hass'
    refine ⟨⟨z, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨mem_gPrimaryBall.mpr ⟨hzp, hz_gn⟩, hz_gtU⟩,
      Finset.mem_filter.mpr ⟨hm_dvd_z, hmU, by rw [hcof]; exact hnU⟩⟩, ?_⟩
    simp only [hcof]
  · rintro ⟨z, m⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hzf, hmf⟩
    have hmul : primary (m * primary (z / m)) = z := by
      rw [primary_mul_cofactor (Finset.mem_filter.mp hmf).1,
        primary_eq_self (mem_gPrimaryBall.mp (Finset.mem_filter.mp hzf).1).1]
    have hang : gAngChar (2 * (k : ℤ)) (m * primary (z / m)) = gAngChar (2 * (k : ℤ)) z := by
      rw [← gAngChar_primary, hmul]
    have hgn : gnorm (m * primary (z / m)) = gnorm z := by
      rw [← gnorm_primary (m * primary (z / m)), hmul]
    dsimp only
    rw [hang, hgn]

/-- Elementary log bound: `Real.log u ≤ 50 * u ^ (1 / 50)` for `u > 0`. -/
private lemma log_le_50_rpow {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 50 * u ^ (1 / 50 : ℝ) := by
  have hpos : 0 < u ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hu _
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hu] at h1
  linarith

/-- **Stage 4 Contract**: Large-denominator (`X^(1/5) ≤ q ≤ X^(4/5)`) unconditional Vaughan bound on
`heckePrimeSum k X α` for all `k ≥ 1`. -/
theorem stage4_large_q_bound :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∃ C₅ : ℝ, 0 < C₅ ∧ ∃ X₄ : ℕ, 64 ≤ X₄ ∧
      ∀ (X : ℕ), X₄ ≤ X →
      ∀ (k : ℕ), 1 ≤ k →
      ∀ (α : ℝ) (q : ℕ) (a : ℤ),
        1 ≤ q →
        Real.rpow (X : ℝ) (1 / 5 : ℝ) ≤ (q : ℝ) →
        (q : ℝ) ≤ Real.rpow (X : ℝ) (4 / 5 : ℝ) →
        Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
        ‖heckePrimeSum k X α‖ ≤
          C₄ * Real.rpow (X : ℝ) (49 / 50 : ℝ) + C₅ * (k : ℝ) * Real.rpow (X : ℝ) (96 / 100 : ℝ) := by
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := exists_gTau_rpow_bound
  obtain ⟨C_II, hC_II_pos, X_II, hX_II, hTypeII⟩ := vaughanTypeIISum_bound
  obtain ⟨C_I, hC_I_pos, X_I, hX_I, hTypeI⟩ := vaughanTypeISum_bound
  refine ⟨C_II + 10 ^ 6 * (C_div + 1), by positivity, 10 ^ 4 * C_I, by positivity,
    max (max X_II X_I) 1024, by omega,
    fun X hX k hk α q a hq hq_lb hq_ub hcop happrox => ?_⟩
  have hX_II_le : X_II ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX_I_le : X_I ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX1024 : 1024 ≤ X := (le_max_right _ _).trans hX
  have hrpow_eq : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
  simp_rw [hrpow_eq] at hq_lb hq_ub ⊢
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1024R : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1024
  have h2X_pos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * X)
  have h2X_ge1 : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  have hlog2X_nn : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) := Real.log_nonneg h2X_ge1
  set U : ℕ := ⌊(X : ℝ) ^ (1 / 6 : ℝ)⌋₊
  have hU_ge1 : 1 ≤ U := Nat.le_floor (Real.one_le_rpow (by linarith) (by norm_num))
  have hU_le_X16 : (U : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := Nat.floor_le (by positivity)
  have hU_le_X13 : (U : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
    hU_le_X16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hUU_le_X13 : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    have hsq : ((X : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 3 : ℝ) := by
      rw [sq, ← Real.rpow_add hX_pos]; norm_num
    push_cast
    calc (U : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul hU_le_X16 hU_le_X16 (Nat.cast_nonneg U) (by positivity)
      _ = ((X : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by ring
      _ = (X : ℝ) ^ (1 / 3 : ℝ) := hsq
  -- Step 1: Prime-to-`gLambda` comparison
  have hbridge := heckePrimeSum_sub_gLambda_sum_le (by omega : 4 ≤ X) k α
  -- Step 2: Split `gPrimaryBall (2 * X)` into `gnorm z ≤ U` and `U < gnorm z`
  let F_lam : GaussianInt → ℂ := fun z =>
    ((gLambda z : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)
  let F_T1 : GaussianInt → ℂ := fun z =>
    (∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U),
      (((gMu d : ℝ) * Real.log (gnorm (primary (z / d)) : ℝ) : ℝ) : ℂ)) *
      gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)
  let F_T2 : GaussianInt → ℂ := fun z =>
    (∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U * U),
      ((vaughanC U U d * (1 : ℝ) : ℝ) : ℂ)) *
      gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)
  let F_TII : GaussianInt → ℂ := fun z =>
    (∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ U < gnorm (primary (z / m))),
      ((vaughanA U m * gLambda (primary (z / m)) : ℝ) : ℂ)) *
      gAngChar (2 * (k : ℤ)) z * phase α (gnorm z)
  have hvaughan_main : (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z), F_lam z) =
      (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z), F_T1 z) -
      (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z), F_T2 z) -
      (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z), F_TII z) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzp := (mem_gPrimaryBall.mp (Finset.mem_filter.mp hz).1).1
    have hzU := (Finset.mem_filter.mp hz).2
    have hid := gaussian_vaughan_identity hU_ge1 hzp hzU hzU
    dsimp only [F_lam, F_T1, F_T2, F_TII]
    rw [hid]
    simp only [mul_one, Complex.ofReal_sub, Complex.ofReal_sum]
    ring
  have hT1_all : (∑ z ∈ gPrimaryBall (2 * X), F_T1 z) =
      vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ)) :=
    sum_divisors_eq_vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ))
  have hT2_all : (∑ z ∈ gPrimaryBall (2 * X), F_T2 z) =
      vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1) :=
    sum_divisors_eq_vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1)
  have hTII_all : (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z), F_TII z) =
      vaughanTypeIISum U U X k α :=
    sum_divisors_eq_vaughanTypeIISum U X k α
  -- Exact decomposition of `∑_{z ∈ gPrimaryBall (2*X)} F_lam z`
  have hsplit_all : ∀ G : GaussianInt → ℂ,
      (∑ z ∈ gPrimaryBall (2 * X), G z) =
        (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => U < gnorm z), G z) +
        (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => ¬ U < gnorm z), G z) := fun G =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hmain_eq : (∑ z ∈ gPrimaryBall (2 * X), F_lam z) =
      vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ)) -
      vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1) -
      vaughanTypeIISum U U X k α +
      (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => ¬ U < gnorm z), (F_lam z - F_T1 z + F_T2 z)) := by
    rw [hsplit_all F_lam, hvaughan_main, hTII_all, ← hT1_all, ← hT2_all,
      hsplit_all F_T1, hsplit_all F_T2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  -- Step 3: Bound the small-norm remainder (`gnorm z ≤ U`)
  have hsmall_bd : ‖∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => ¬ U < gnorm z),
        (F_lam z - F_T1 z + F_T2 z)‖ ≤
      6 * (C_div + 1) * (X : ℝ) ^ (1 / 5 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    let S_sm := (gPrimaryBall (2 * X)).filter (fun z => ¬ U < gnorm z)
    have hS_sub : S_sm ⊆ gPrimaryBall U := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hb, hle⟩
      exact mem_gPrimaryBall.mpr ⟨(mem_gPrimaryBall.mp hb).1, by omega⟩
    have hS_card : (S_sm.card : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : S_sm.card ≤ 2 * U := (Finset.card_le_card hS_sub).trans (card_gPrimaryBall_le U)
      have h2 : (S_sm.card : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast h1
      linarith
    have hterm_sm : ∀ z ∈ S_sm, ‖F_lam z - F_T1 z + F_T2 z‖ ≤
        3 * (C_div + 1) * (X : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
      intro z hz
      have hzp := (mem_gPrimaryBall.mp (Finset.mem_filter.mp hz).1).1
      have hz2X := (mem_gPrimaryBall.mp (Finset.mem_filter.mp hz).1).2
      have hz0 : z ≠ 0 := isPrimary_ne_zero hzp
      have hz_gn_pos : 0 < gnorm z := (gnorm_pos_iff z).mpr hz0
      have htau_bd : (gTau z : ℝ) ≤ C_div * (X : ℝ) ^ (1 / 100 : ℝ) := by
        have h1 := hC_div z hz0
        rw [hrpow_eq] at h1
        have hzU : (gnorm z : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) :=
          (by exact_mod_cast (by have := (Finset.mem_filter.mp hz).2; omega : gnorm z ≤ U) :
            (gnorm z : ℝ) ≤ U).trans hU_le_X16
        have h2 : (gnorm z : ℝ) ^ (1 / 200 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
          calc (gnorm z : ℝ) ^ (1 / 200 : ℝ) ≤ ((X : ℝ) ^ (1 / 6 : ℝ)) ^ (1 / 200 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hzU (by norm_num)
            _ = (X : ℝ) ^ ((1 / 6 : ℝ) * (1 / 200 : ℝ)) := (Real.rpow_mul hX_pos.le _ _).symm
            _ ≤ (X : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_div_pos.le)
      have hFlam : ‖F_lam z‖ ≤ Real.log ((2 * X : ℕ) : ℝ) := by
        dsimp only [F_lam]
        rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (gLambda_nonneg z)]
        exact (mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (gLambda_nonneg z)).trans (by
          rw [mul_one]
          exact (gLambda_le_log_gnorm hz0).trans
            (Real.log_le_log (by exact_mod_cast hz_gn_pos) (by exact_mod_cast hz2X)))
      have hFT1 : ‖F_T1 z‖ ≤ (gTau z : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
        dsimp only [F_T1]
        rw [norm_mul, norm_mul, norm_phase, mul_one]
        refine (mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (norm_nonneg _)).trans ?_
        rw [mul_one]
        calc ‖∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U),
                (((gMu d : ℝ) * Real.log (gnorm (primary (z / d)) : ℝ) : ℝ) : ℂ)‖
            ≤ ∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U),
                ‖(((gMu d : ℝ) * Real.log (gnorm (primary (z / d)) : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U), Real.log ((2 * X : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_mem := (Finset.mem_filter.mp hd).1
              have hcof_p := (mem_gDivisors.mp (cofactor_mem_gDivisors hd_mem)).2.1
              have hcof_pos : 0 < gnorm (primary (z / d)) := (gnorm_pos_iff _).mpr (isPrimary_ne_zero hcof_p)
              have hcof_le : gnorm (primary (z / d)) ≤ 2 * X :=
                (gnorm_le_of_dvd hz0 (mem_gDivisors.mp (cofactor_mem_gDivisors hd_mem)).2.2).trans hz2X
              rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have hmu : |(gMu d : ℝ)| ≤ 1 := by unfold gMu; split_ifs <;> simp
              have hlog_nn : 0 ≤ Real.log (gnorm (primary (z / d)) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast hcof_pos)
              rw [abs_of_nonneg hlog_nn]
              exact (mul_le_of_le_one_left hlog_nn hmu).trans
                (Real.log_le_log (by exact_mod_cast hcof_pos) (by exact_mod_cast hcof_le))
          _ ≤ ∑ _d ∈ gDivisors z, Real.log ((2 * X : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hlog2X_nn
          _ = (gTau z : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by simp [gTau]
      have hFT2 : ‖F_T2 z‖ ≤ (gTau z : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
        dsimp only [F_T2]
        rw [norm_mul, norm_mul, norm_phase, mul_one]
        refine (mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (norm_nonneg _)).trans ?_
        rw [mul_one]
        calc ‖∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U * U), ((vaughanC U U d * (1 : ℝ) : ℝ) : ℂ)‖
            ≤ ∑ d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U * U),
                ‖((vaughanC U U d * (1 : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ (gDivisors z).filter (fun d => gnorm d ≤ U * U), Real.log ((2 * X : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_mem := (Finset.mem_filter.mp hd).1
              have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gDivisors.mp hd_mem).2.1
              have hd_pos : 0 < gnorm d := (gnorm_pos_iff d).mpr hd0
              have hd_le : gnorm d ≤ 2 * X := (gnorm_le_of_dvd hz0 (mem_gDivisors.mp hd_mem).2.2).trans hz2X
              rw [mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact (abs_vaughanC_le U U hd0).trans
                (Real.log_le_log (by exact_mod_cast hd_pos) (by exact_mod_cast hd_le))
          _ ≤ ∑ _d ∈ gDivisors z, Real.log ((2 * X : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hlog2X_nn
          _ = (gTau z : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by simp [gTau]
      have hX100 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have htri : ‖F_lam z - F_T1 z + F_T2 z‖ ≤ ‖F_lam z‖ + ‖F_T1 z‖ + ‖F_T2 z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have h1 : (gTau z : ℝ) * Real.log ((2 * X : ℕ) : ℝ) ≤ C_div * (X : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right htau_bd hlog2X_nn
      have h2 : Real.log ((2 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
        le_mul_of_one_le_left hlog2X_nn hX100
      nlinarith only [htri, hFlam, hFT1, hFT2, h1, h2, hC_div_pos, hlog2X_nn, hX100]
    have hX_pow : (X : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc ‖∑ z ∈ S_sm, (F_lam z - F_T1 z + F_T2 z)‖
        ≤ ∑ z ∈ S_sm, ‖F_lam z - F_T1 z + F_T2 z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ S_sm, (3 * (C_div + 1) * (X : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm_sm
      _ = (S_sm.card : ℝ) * (3 * (C_div + 1) * (X : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) := by simp
      _ ≤ (2 * (X : ℝ) ^ (1 / 6 : ℝ)) * (3 * (C_div + 1) * (X : ℝ) ^ (1 / 100 : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = 6 * (C_div + 1) * ((X : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ)) * Real.log ((2 * X : ℕ) : ℝ) := by ring
      _ ≤ 6 * (C_div + 1) * (X : ℝ) ^ (1 / 5 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_pow (by positivity)) hlog2X_nn
  -- Step 4: Apply `vaughanTypeISum_bound` to Type I₁ and Type I₂, and `vaughanTypeIISum_bound` to Type II
  have hT1_bd : ‖vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ))‖ ≤
      C_I * 1 * Real.log ((2 * X : ℕ) : ℝ) * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) := by
    have h := hTypeI X U k α q a (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ)) 1 (Real.log ((2 * X : ℕ) : ℝ))
      hX_I_le hk hU_le_X13 hq hq_lb hq_ub hcop happrox zero_le_one
      (fun d _ => by unfold gMu; split_ifs <;> simp)
      hlog2X_nn
      (fun n hn1 hnle => ⟨Real.log_nonneg (by exact_mod_cast hn1),
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnle)⟩)
      (fun n₁ n₂ h1 h12 _ => Real.log_le_log (by exact_mod_cast (by omega : 0 < n₁)) (by exact_mod_cast h12))
    simpa only [hrpow_eq] using h
  have hT2_bd : ‖vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1)‖ ≤
      C_I * Real.log ((2 * X : ℕ) : ℝ) * 1 * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) := by
    have h := hTypeI X (U * U) k α q a (vaughanC U U) (fun _ => 1) (Real.log ((2 * X : ℕ) : ℝ)) 1
      hX_I_le hk hUU_le_X13 hq hq_lb hq_ub hcop happrox hlog2X_nn
      (fun d hd => by
        have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.mp hd).1
        have hd_pos : 0 < gnorm d := (gnorm_pos_iff d).mpr hd0
        have hd_le2X : gnorm d ≤ 2 * X := by
          have h1 : (gnorm d : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
            (by exact_mod_cast (mem_gPrimaryBall.mp hd).2 : (gnorm d : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hUU_le_X13
          have h2 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
          have h3 : (gnorm d : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast h3
        exact (abs_vaughanC_le U U hd0).trans
          (Real.log_le_log (by exact_mod_cast hd_pos) (by exact_mod_cast hd_le2X)))
      zero_le_one (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ _ _ => le_rfl)
    simpa only [hrpow_eq] using h
  have hTII_bd : ‖vaughanTypeIISum U U X k α‖ ≤ C_II * (X : ℝ) ^ (49 / 50 : ℝ) := by
    have happrox2 : |α - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2) :=
      happrox.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    have h := hTypeII X hX_II_le k α q a hq hq_lb hq_ub hcop happrox2
    simpa only [hrpow_eq] using h
  -- Step 5: Absorb `log(2X)` powers and assemble final bound
  have hlog2X_50 : Real.log ((2 * X : ℕ) : ℝ) ≤ 100 * (X : ℝ) ^ (1 / 50 : ℝ) := by
    have h2X_le : ((2 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [this]; nlinarith
    calc Real.log ((2 * X : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (2 : ℕ)) := Real.log_le_log h2X_pos h2X_le
      _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (50 * (X : ℝ) ^ (1 / 50 : ℝ)) := mul_le_mul_of_nonneg_left (log_le_50_rpow hX_pos) (by norm_num)
      _ = 100 * (X : ℝ) ^ (1 / 50 : ℝ) := by ring
  have hT12_comb : C_I * Real.log ((2 * X : ℕ) : ℝ) * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) ≤
      100 * C_I * (k : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ) := by
    have hexp : (X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) ≤ (X : ℝ) ^ (96 / 100 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc C_I * Real.log ((2 * X : ℕ) : ℝ) * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ)
        ≤ C_I * (100 * (X : ℝ) ^ (1 / 50 : ℝ)) * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog2X_50 hC_I_pos.le) (Nat.cast_nonneg k)) (by positivity)
      _ = 100 * C_I * (k : ℝ) * ((X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ)) := by ring
      _ ≤ 100 * C_I * (k : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hbridge_le : 10 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ) + 1) ^ 2 ≤
      3 * 10 ^ 5 * (X : ℝ) ^ (49 / 50 : ℝ) := by
    have hsqrt : Real.sqrt ((2 * X : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, sq ((X : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_add hX_pos]
      have : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [this]; norm_num; linarith
    have hlog1 : Real.log ((2 * X : ℕ) : ℝ) + 1 ≤ 101 * (X : ℝ) ^ (1 / 50 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have hlog1_sq : (Real.log ((2 * X : ℕ) : ℝ) + 1) ^ 2 ≤ 101 ^ 2 * ((X : ℝ) ^ (1 / 50 : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hlog1 2
      linarith [show (101 * (X : ℝ) ^ (1 / 50 : ℝ)) ^ 2 = 101 ^ 2 * ((X : ℝ) ^ (1 / 50 : ℝ)) ^ 2 by ring]
    have hexp : (X : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 50 : ℝ)) ^ 2 ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by
      rw [sq, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc 10 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ) + 1) ^ 2
        ≤ 10 * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (101 ^ 2 * ((X : ℝ) ^ (1 / 50 : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hlog1_sq (sq_nonneg _) (by positivity)
      _ = 20 * 101 ^ 2 * ((X : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 50 : ℝ)) ^ 2) := by ring
      _ ≤ 20 * 101 ^ 2 * (X : ℝ) ^ (49 / 50 : ℝ) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 3 * 10 ^ 5 * (X : ℝ) ^ (49 / 50 : ℝ) := by
          have : 0 ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by positivity
          nlinarith only [this]
  have hsmall_le : 6 * (C_div + 1) * (X : ℝ) ^ (1 / 5 : ℝ) * Real.log ((2 * X : ℕ) : ℝ) ≤
      600 * (C_div + 1) * (X : ℝ) ^ (49 / 50 : ℝ) := by
    have hexp : (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ) ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc 6 * (C_div + 1) * (X : ℝ) ^ (1 / 5 : ℝ) * Real.log ((2 * X : ℕ) : ℝ)
        ≤ 6 * (C_div + 1) * (X : ℝ) ^ (1 / 5 : ℝ) * (100 * (X : ℝ) ^ (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2X_50 (by positivity)
      _ = 600 * (C_div + 1) * ((X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ)) := by ring
      _ ≤ 600 * (C_div + 1) * (X : ℝ) ^ (49 / 50 : ℝ) := mul_le_mul_of_nonneg_left hexp (by positivity)
  -- Final triangle inequality
  have hsum_norm : ‖∑ z ∈ gPrimaryBall (2 * X), F_lam z‖ ≤
      ‖vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ))‖ +
      ‖vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1)‖ +
      ‖vaughanTypeIISum U U X k α‖ +
      ‖∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => ¬ U < gnorm z), (F_lam z - F_T1 z + F_T2 z)‖ := by
    rw [hmain_eq]
    have h1 := norm_add_le
      (vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ)) -
       vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1) -
       vaughanTypeIISum U U X k α)
      (∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => ¬ U < gnorm z), (F_lam z - F_T1 z + F_T2 z))
    have h2 := norm_sub_le
      (vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ)) -
       vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1))
      (vaughanTypeIISum U U X k α)
    have h3 := norm_sub_le
      (vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ)))
      (vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1))
    linarith only [h1, h2, h3]
  have hhecke_tri : ‖heckePrimeSum k X α‖ ≤
      ‖heckePrimeSum k X α - ((1 / 2 : ℝ) : ℂ) * ∑ z ∈ gPrimaryBall (2 * X), F_lam z‖ +
      (1 / 2 : ℝ) * ‖∑ z ∈ gPrimaryBall (2 * X), F_lam z‖ := by
    have h1 := norm_add_le
      (heckePrimeSum k X α - ((1 / 2 : ℝ) : ℂ) * ∑ z ∈ gPrimaryBall (2 * X), F_lam z)
      (((1 / 2 : ℝ) : ℂ) * ∑ z ∈ gPrimaryBall (2 * X), F_lam z)
    rw [sub_add_cancel, norm_mul, show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num] at h1
    exact h1
  have hX49_nn : 0 ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by positivity
  have hXk96_nn : 0 ≤ (k : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ) := by positivity
  have hT1_clean : ‖vaughanTypeISum U X k α (fun d => (gMu d : ℝ)) (fun n => Real.log (n : ℝ))‖ ≤
      100 * C_I * (k : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ) := by
    have heq : C_I * 1 * Real.log ((2 * X : ℕ) : ℝ) * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) =
        C_I * Real.log ((2 * X : ℕ) : ℝ) * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) := by ring
    linarith only [hT1_bd, hT12_comb, heq]
  have hT2_clean : ‖vaughanTypeISum (U * U) X k α (vaughanC U U) (fun _ => 1)‖ ≤
      100 * C_I * (k : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ) := by
    have heq : C_I * Real.log ((2 * X : ℕ) : ℝ) * 1 * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) =
        C_I * Real.log ((2 * X : ℕ) : ℝ) * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) := by ring
    linarith only [hT2_bd, hT12_comb, heq]
  have hcoeff1 : (3 * 10 ^ 5 + (1 / 2 : ℝ) * C_II + 300 * (C_div + 1)) * (X : ℝ) ^ (49 / 50 : ℝ) ≤
      (C_II + 10 ^ 6 * (C_div + 1)) * (X : ℝ) ^ (49 / 50 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC_II_pos, hC_div_pos]) hX49_nn
  have hcoeff2 : (100 * C_I) * ((k : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ)) ≤
      (10 ^ 4 * C_I) * ((k : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC_I_pos]) hXk96_nn
  have hbridge_full : ‖heckePrimeSum k X α - ((1 / 2 : ℝ) : ℂ) * ∑ z ∈ gPrimaryBall (2 * X), F_lam z‖ ≤
      3 * 10 ^ 5 * (X : ℝ) ^ (49 / 50 : ℝ) := hbridge.trans hbridge_le
  have hsmall_full : ‖∑ z ∈ (gPrimaryBall (2 * X)).filter (fun z => ¬ U < gnorm z), (F_lam z - F_T1 z + F_T2 z)‖ ≤
      600 * (C_div + 1) * (X : ℝ) ^ (49 / 50 : ℝ) := hsmall_bd.trans hsmall_le
  linarith only [hhecke_tri, hbridge_full, hsum_norm, hT1_clean, hT2_clean, hTII_bd, hsmall_full, hcoeff1, hcoeff2]

end

end GaussianNormMinor
