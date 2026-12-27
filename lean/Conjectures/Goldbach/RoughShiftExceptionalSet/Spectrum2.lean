import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Spectrum1

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.EmberEdisonNumberTheory.FrontierHereditaryEnergyThird.Goldbach。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.GeneralShell (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.GeneralTargets

open Finset PowerSavingShell
open scoped Classical

lemma P_pos (X : ℕ) : 0 < (P X : ℝ) := by unfold P; positivity

lemma target_lt_grid {X n : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) (hn : n ∈ A) :
    n < P X := by
  have h := (hA.1 n hn).2
  have hP := twice_Y_lt_P X
  unfold Y at hP
  omega

lemma target_fourier_eq (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    gridFourier (Aℤ A) (P X) k = ∑ n ∈ A, e ((n : ℝ) * α_k X k) := by
  simp only [gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk,
    α_k, gridPoint, mul_div_assoc]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * _) = _
  rw [Int.cast_natCast]

lemma target_fourier_le (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    ‖gridFourier (Aℤ A) (P X) k‖ ≤ m A := by
  rw [target_fourier_eq]
  exact (norm_sum_le _ _).trans_eq (by simp [Exc.norm_e, m, nsmul_eq_mul])

lemma target_parseval {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 = (P X : ℝ) * m A := by
  have hPv := Fourier.parseval_gen (P X) (Nat.cast_pos.mp (P_pos X)) A
    (fun _ => 1) (fun n => (n : ℤ)) (by
      intro n hn t ht hdvd
      have hn' := target_lt_grid hA hn
      have ht' := target_lt_grid hA ht
      have hzero : (n : ℤ) - (t : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd hdvd
        rw [abs_lt]
        constructor <;> omega
      omega)
  simpa only [target_fourier_eq, α_k, gridPoint, grid, m, one_mul, Int.cast_natCast,
    mul_div_assoc, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] using hPv

lemma spec_card_le {X : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : GTargets X A p) (hx : 0 < x X) (hm : 0 < m A) :
    ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hs : ((Spec X A p).card : ℝ) * (η X p * m A) ^ 2 ≤ (P X : ℝ) * m A := calc
    _ = ∑ k ∈ Spec X A p, (η X p * m A) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Spec X A p, ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum fun k hk =>
        pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2 2
    _ ≤ ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := target_parseval hA
  rw [div_le_div_iff₀ (P_pos X) (by positivity : 0 < η X p ^ 2 * m A), one_mul]
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = ((Spec X A p).card : ℝ) * (η X p * m A) ^ 2 := by ring
    _ ≤ (P X : ℝ) * m A := hs
    _ = _ := mul_comm _ _

lemma spec_test_mass {X : ℕ} {A : Finset ℕ} {p : PSExponents} {level : ℝ}
    (hA : GTargets X A p) (hx : 0 < x X) (hm : 0 < m A) (hgap : CoeffGap X A level) :
    level ≤ gridMean (P X) (Spec X A p) (F X) +
      η X p * gridMean (P X) (grid (P X)) (F X) := by
  let energy (k : ℕ) := ‖F X (α_k X k)‖ ^ 2
  let test (k : ℕ) := energy k * ‖gridFourier (Aℤ A) (P X) k‖
  let Z (k : ℕ) := F X (α_k X k) ^ 2 * (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hZ : ∑ k ∈ grid (P X), Z k = (P X : ℂ) * ∑ n ∈ A, addCount (f X) (f X) (Y X) n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, F X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [Z, target_fourier_eq, map_sum, Fourier.conj_e, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), F X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) :=
        sum_comm
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun n hn =>
          Fourier.addCount_inversion (f X) (Y X) (P X) n (twice_Y_lt_P X) (target_lt_grid hA hn)
  have hCoeffs : m A * level ≤ |(∑ n ∈ A, addCount (f X) (f X) (Y X) n).re| := by
    rw [Complex.re_sum]
    rcases hgap with hpos | hneg
    · refine le_trans ?_ (le_abs_self _)
      simpa only [m, sum_const, nsmul_eq_mul] using (sum_le_sum hpos)
    · refine le_trans ?_ (neg_le_abs _)
      have h := sum_le_sum hneg
      rw [sum_const, nsmul_eq_mul] at h
      change _ ≤ m A * -level at h
      linarith only [h]
  have hLower : (P X : ℝ) * m A * level ≤ ∑ k ∈ grid (P X), test k := calc
    _ ≤ |(∑ k ∈ grid (P X), Z k).re| := by
      rw [hZ, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        abs_mul, abs_of_pos (P_pos X), mul_assoc]
      exact mul_le_mul_of_nonneg_left hCoeffs (P_pos X).le
    _ ≤ ∑ k ∈ grid (P X), |(Z k).re| := by
      rw [Complex.re_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      simpa only [test, energy, Z, norm_mul, norm_pow, Complex.norm_conj] using
        Complex.abs_re_le_norm (Z k)
  have hWeighted (E : Finset ℕ) (C : ℝ)
      (h : ∀ k ∈ E, ‖gridFourier (Aℤ A) (P X) k‖ ≤ C) :
      ∑ k ∈ E, test k ≤ C * ∑ k ∈ E, energy k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (h k hk) (sq_nonneg _)
  let outside := (grid (P X)).filter fun k => ¬η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  have hOutside : ∑ k ∈ outside, test k ≤ (η X p * m A) * ∑ k ∈ grid (P X), energy k := by
    refine (hWeighted outside _ (fun k hk => (lt_of_not_ge (mem_filter.mp hk).2).le)).trans ?_
    apply mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    exact mul_nonneg (Real.rpow_nonneg hx.le _) hm.le
  have hUpper : ∑ k ∈ grid (P X), test k ≤
      m A * (∑ k ∈ Spec X A p, energy k) +
        η X p * m A * (∑ k ∈ grid (P X), energy k) := calc
    _ = (∑ k ∈ Spec X A p, test k) + ∑ k ∈ outside, test k :=
      (sum_filter_add_sum_filter_not (grid (P X))
        (fun k => η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖) test).symm
    _ ≤ _ := add_le_add (hWeighted _ _ fun k _ => target_fourier_le X A k) hOutside
  apply (mul_le_mul_iff_right₀ (mul_pos (P_pos X) hm)).mp
  calc
    _ = (P X : ℝ) * m A * level := by ring
    _ ≤ _ := hLower.trans hUpper
    _ = _ := by
      simp only [energy, α_k, gridMean]
      field_simp [(P_pos X).ne']

lemma low_arc_power {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hx : 0 < x X)
    (hA : x X ^ a p ≤ m A) :
    (1 / (η X p ^ 2 * m A)) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) ≤
      x X ^ (1 - (p.s - 4 * ξ p)) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hXa : 0 < x X ^ a p := Real.rpow_pos_of_pos hx _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hx _
  have hxb : x X * x X ^ (a p - p.s) = x X ^ (a p - p.s + 1) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
  calc
    _ ≤ (1 / (η X p ^ 2 * x X ^ a p)) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hA (sq_nonneg _)))
        (by positivity)
    _ = _ := by
      rw [η, B₀, hxb, one_div_mul_eq_div, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_sub hx]
      congr 1
      push_cast
      ring

theorem shell_mass (hLog : ps_log_budget) (hWeights : ps_model_weights) : ShellMass := by
  intro H p
  obtain ⟨Xa, hXa, hArcAt⟩ := ps_arc_bounds_of hLog hWeights H p
  obtain ⟨Xn, _, hNormAt⟩ := ps_grid_norm_of hLog hWeights p
  have hξ : 0 < ξ p / 2 - coefficientSaving p := by
    unfold coefficientSaving
    linarith only [xi_pos p]
  have hs : 0 < p.s - 4 * ξ p - coefficientSaving p := by
    unfold coefficientSaving ξ s
    linarith only [p.s_pos]
  obtain ⟨Xo, _, hOutsideAt⟩ := hLog 8 _ 0 hξ
  obtain ⟨Xt, _, hLowAt⟩ := hLog 8 _ 0 hs
  let X₁ := max Xa (max Xn (max Xo Xt))
  refine ⟨X₁, hXa.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hgap
  dsimp only [X₁] at hX
  have hX3 : 3 ≤ X := by omega
  have hx := one_le_x (show 1 ≤ X by omega)
  have hxpos : 0 < x X := zero_lt_one.trans_le hx
  have hη : 0 < η X p := Real.rpow_pos_of_pos hxpos _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hxpos _
  have hAcard := target_card_lower hA
  have hm : 0 < m A := (Real.rpow_pos_of_pos hxpos _).trans_le hAcard
  have hCount := spec_card_le hA hxpos hm
  have hTest := spec_test_mass hA hxpos hm hgap
  have hOutside : η X p * gridMean (P X) (grid (P X)) (F X) ≤ gapSize X p / 8 := by
    calc
      _ ≤ η X p * x X ^ (1 + ξ p / 2) :=
        mul_le_mul_of_nonneg_left (hNormAt X (by omega)) hη.le
      _ = x X ^ (1 - ξ p / 2) := by
        rw [η, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ _ := by
        simpa only [one_mul] using
          (mass_budget p hxpos (C := 1) (K := 8) (loss := ξ p / 2)
            (by norm_num) (by simpa using hOutsideAt X (by omega)))
  have hChosen (k : ℕ) := hArcAt X (by omega) (α_k X k) _ ((chosenArc X k).property hX3)
  let low := (Spec X A p).filter fun k => ¬B₀ X p ≤ B_k X k
  let C := (x X ^ ξ p) ^ 2 * (x X * B₀ X p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLowPoint : ∀ k ∈ low, ‖F X (α_k X k)‖ ^ 2 ≤ C := by
    intro k hk
    have hkB : B_k X k ≤ B₀ X p := (lt_of_not_ge (mem_filter.mp hk).2).le
    have hscale := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkB hxpos.le)
    have hpoint := ((hChosen k).2.2.1).trans (mul_le_mul_of_nonneg_left hscale
      (Real.rpow_nonneg hxpos.le _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x X * B₀ X p)] at hsq
    exact hsq
  have hLowCard : (low.card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (Nat.cast_nonneg (P X))).trans hCount
  have hLow : gridMean (P X) low (F X) ≤ gapSize X p / 8 := by
    unfold gridMean
    calc
      _ ≤ (∑ k ∈ low, C) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hLowPoint) (Nat.cast_nonneg _)
      _ = (low.card : ℝ) / P X * C := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
      _ ≤ (1 / (η X p ^ 2 * m A)) * C := mul_le_mul_of_nonneg_right hLowCard hC
      _ ≤ x X ^ (1 - (p.s - 4 * ξ p)) := low_arc_power hxpos hAcard
      _ ≤ _ := by
        simpa only [one_mul] using
          (mass_budget p hxpos (C := 1) (K := 8) (loss := p.s - 4 * ξ p)
            (by norm_num) (by simpa using hLowAt X (by omega)))
  have hSplit : gridMean (P X) (ℋ X A p) (F X) + gridMean (P X) low (F X) =
      gridMean (P X) (Spec X A p) (F X) :=
    gridMean_filter_add (P X) (Spec X A p) (F X) (fun k => B₀ X p ≤ B_k X k)
  refine ⟨⟨hCount, ?_⟩, by linarith only [hTest, hOutside, hLow, hSplit, gapSize_pos hxpos p]⟩
  intro k hk
  have hkB : B₀ X p ≤ B_k X k := (mem_filter.mp hk).2
  have hquot : x X / B_k X k ≤ x X ^ (1 - a p + p.s) := by
    calc
      _ ≤ x X / B₀ X p := div_le_div_of_nonneg_left hxpos.le hB₀ hkB
      _ = _ := by
        rw [B₀, show 1 - a p + p.s = 1 - (a p - p.s) by ring,
          Real.rpow_sub hxpos 1 (a p - p.s), Real.rpow_one]
  have hsqrt : Real.sqrt (x X) ≤ x X ^ (1 - a p + p.s) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold a c
    linarith only [p.c_pos, p.s_pos]
  calc
    _ ≤ x X ^ ξ p * max (Real.sqrt (x X)) (x X / B_k X k) := (hChosen k).2.2.2.2
    _ ≤ x X ^ ξ p * x X ^ (1 - a p + p.s) :=
      mul_le_mul_of_nonneg_left (max_le hsqrt hquot) (Real.rpow_nonneg hxpos.le _)
    _ = _ := by rw [← Real.rpow_add hxpos, add_comm]

lemma gridMean_le_card_mul {X : ℕ} {E : Finset ℕ} {Z : ℝ → ℂ} {C : ℝ}
    (h : ∀ k ∈ E, ‖Z (α_k X k)‖ ^ 2 ≤ C) :
    gridMean (P X) E Z ≤ (E.card : ℝ) / P X * C := by
  unfold gridMean
  calc
    _ ≤ (∑ _ ∈ E, C) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

lemma discarded_shell_mean {X : ℕ} {A E : Finset ℕ} {p : PSExponents} {Z : ℝ → ℂ}
    (hx : 0 < x X) (hA : x X ^ a p ≤ m A) (hShell : ShellBounds X A p)
    (hE : E ⊆ Spec X A p) (ell : ℝ)
    (hZ : ∀ k ∈ E, ‖Z (α_k X k)‖ ≤ 2 * x X ^ ell * V X p) :
    gridMean (P X) E Z ≤ 4 * x X ^ (1 - (2 * p.s - 2 * ξ p - 2 * ell)) := by
  have hc : (E.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) := calc
    _ ≤ ((Spec X A p).card : ℝ) / P X :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hE)) (P_pos X).le
    _ ≤ 1 / (η X p ^ 2 * m A) := hShell.1
    _ ≤ 1 / (η X p ^ 2 * x X ^ a p) :=
      one_div_le_one_div_of_le
        (mul_pos (sq_pos_of_pos (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hx _))
        (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    _ = _ := by
      rw [η, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, one_div, ← Real.rpow_neg hx.le]
      congr 1
      push_cast
      ring
  calc
    _ ≤ (E.card : ℝ) / P X * (2 * x X ^ ell * V X p) ^ 2 :=
      gridMean_le_card_mul (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hZ k hk) 2)
    _ ≤ x X ^ (2 * ξ p - a p) * (2 * x X ^ ell * V X p) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 4 * ((x X ^ (2 * ξ p - a p) * x X ^ (ell * (2 : ℕ))) *
        x X ^ (dStar p * (2 : ℕ))) := by
      rw [Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le, V]
      ring
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      unfold dStar w
      congr 2
      push_cast
      ring

end Goldbach.GeneralTargets

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingBoxesAuxModes (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace Boxes

lemma crossing {ι : Type*} [DecidableEq ι] (D : ι → ℝ) {R : ℝ} (hR : 1 < R)
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ R) (s : Finset ι) (hs : R ≤ ∏ i ∈ s, D i) :
    ∃ t ⊆ s, R ≤ ∏ i ∈ t, D i ∧ (∏ i ∈ t, D i) ≤ R * R := by
  induction s using Finset.induction_on with
  | empty => simp at hs; linarith
  | @insert a s ha ih =>
    by_cases h : R ≤ ∏ i ∈ s, D i
    · obtain ⟨t, ht, hlo, hhi⟩ := ih h
      exact ⟨t, ht.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨_, Subset.rfl, hs, ?_⟩
      rw [prod_insert ha]
      exact mul_le_mul (hD a).2 (le_of_not_ge h) (prod_nonneg fun i _ => (hD i).1)
        (by linarith)

theorem group_lengths : ps_group_lengths := by
  intro p
  refine ⟨3, le_rfl, ?_⟩
  intro X hX l D _ _ hD hfull
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
  have hmargin := p.margin
  unfold rangeGap at hmargin
  have hbu : b p < u p := by unfold b u a c; linarith [p.s_pos]
  have hr : 0 < r p := by unfold r u a c; linarith [p.c_lt, p.s_pos]
  have hR := Real.one_lt_rpow hx hr
  have hru : r p ≤ u p := by unfold r at *; linarith
  have hprod : ∃ I : Finset (Fin l), x X ^ r p ≤ ∏ i ∈ I, (D i : ℝ) ∧
      (∏ i ∈ I, (D i : ℝ)) ≤ x X ^ u p := by
    by_cases hl : ∃ i, x X ^ r p ≤ (D i : ℝ)
    · obtain ⟨i, hi⟩ := hl
      refine ⟨{i}, by simpa using hi, ?_⟩
      simpa using (hD i).2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hbu.le)
    · push Not at hl
      obtain ⟨I, _, hlo, hhi⟩ := crossing (fun i => (D i : ℝ)) hR
        (fun i => ⟨Nat.cast_nonneg _, (hl i).le⟩) univ
        ((Real.rpow_le_rpow_of_exponent_le hx.le hru).trans hfull.le)
      refine ⟨I, hlo, hhi.trans_eq ?_⟩
      rw [← Real.rpow_add (by linarith : 0 < x X)]
      congr 1
      unfold r
      ring
  obtain ⟨I, hlo, hhi⟩ := hprod
  have hp : 1 < ∏ i ∈ Iᶜ, (D i : ℝ) := by
    rw [← prod_mul_prod_compl I] at hfull
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (prod_nonneg fun (i : Fin l) (_ : i ∈ I) => Nat.cast_nonneg (D i))
    linarith
  refine ⟨I, ?_, ?_, hlo, hhi, ?_⟩
  · by_contra! h
    simp [h] at hlo
    linarith
  · by_contra! h
    simp [h] at hp
  · exact_mod_cast hp

end Boxes
end
end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingBoxesAuxResidual (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

theorem model_le_V (p : PSExponents) {X : ℕ} (hx : 1 ≤ x X) :
    x X ^ (1 - a p + p.s + ξ p) ≤ V X p := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := p.margin
  unfold rangeGap at h
  unfold dStar w a c ξ s
  linarith [p.s_pos]

end
end Goldbach.Boxes

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.GeneralBoxes (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.GeneralTargets

open Finset Boxes
open scoped Classical
noncomputable section

lemma clipped_bound {X : ℕ} (hX : 1 ≤ X) (B : Box X) (I : Finset (Fin (B.j+B.j)))
    (hi : I.Nonempty) (p : PSExponents) (d : ℂ) (hd : ‖d‖ ≤ 16)
    (hlog : 16 * L X ^ 8 ≤ x X ^ (ξ p / 2))
    (hdiv : ∀ q, 1 ≤ q → q ≤ 4*X → ∀ j, 1 ≤ j → j ≤ 8 →
      ((orderedFactorizations j q).card : ℝ) ≤ x X ^ (ξ p / 2)) (t : ℕ) :
    ‖clip (Y X) d (∏ i ∈ I, slot B i) t‖ ≤ Bcoef X p := by
  have hx : 0 < x X := by unfold x; exact_mod_cast hX
  unfold clip Bcoef
  split_ifs with ht
  · obtain ⟨ht1,htY⟩ := mem_Icc.mp ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := group_bound B I hi p hX t htY (hdiv t ht1 (by unfold Y at htY; omega))
    calc
      _ ≤ 16 * (x X ^ (ξ p / 2) * L X ^ 8) :=
        mul_le_mul hd hb (abs_nonneg _) (by norm_num)
      _ = (16 * L X ^ 8) * x X ^ (ξ p / 2) := by ring
      _ ≤ x X ^ (ξ p / 2) * x X ^ (ξ p / 2) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  · rw [norm_zero]; exact Real.rpow_nonneg hx.le _

lemma mode_log_bound {X N : ℕ} (hX : 3 ≤ X) (hN : N ≤ Y X) :
    6 * (1 + Real.log (U_N N)) ≤ 16 * L X ^ 8 := by
  have hx : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hn : (N : ℝ) ≤ 2*x X := by unfold x; unfold Y at hN; exact_mod_cast hN
  have hy : ((U_N N : ℕ) : ℝ) ≤ (2*x X)^2 := by
    unfold U_N
    push_cast
    nlinarith [sq_nonneg (x X - 1)]
  have hlog := Real.log_le_log (show (0:ℝ) < U_N N by unfold U_N; positivity) hy
  rw [Real.log_pow] at hlog
  have hL := L_one (show 1 ≤ X by omega)
  have hpow : L X ≤ L X ^ 8 := by
    simpa using pow_le_pow_right₀ hL (show 1 ≤ 8 by decide)
  calc
    _ ≤ 16 * L X := by
      unfold L at hL ⊢
      norm_num1 at hlog
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)

theorem box_rectangles (logs : ps_log_budget) (divs : ps_divisor_budget) (geom : ps_interval_geom) :
    BoxRectangles := by
  intro p
  obtain ⟨Xg, hg3, hg⟩ := group_lengths p
  obtain ⟨Xd, _, hd⟩ := divs p
  obtain ⟨Xl, _, hl⟩ := logs 16 (ξ p / 2) 8 (half_pos (xi_pos p))
  obtain ⟨Xs, _, hs⟩ := logs 256 p.s 0 p.s_pos
  refine ⟨max (max Xg Xd) (max Xl Xs), by omega, ?_⟩
  intro X hX A B hA hlarge _ hsmall
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast hX1
  have hx0 : 0 < x X := by linarith
  have hbudget : 16 * L X^8 ≤ x X ^ (ξ p/2) := by simpa using hl X (by omega)
  have hscale : (256:ℝ) ≤ x X ^ p.s := by simpa using hs X (by omega)
  have hlen := (hg X (by omega) (B.j+B.j) B.D (by dsimp [Box.j]; omega) (slot_count B)
    (fun i => ⟨side_pos B i, hsmall i⟩) (by exact_mod_cast hlarge))
  obtain ⟨I, hi, hc, hmin, hmax, hcomp⟩ := hlen
  let M := base B Iᶜ
  let N := base B I
  have hM : 2 ≤ M := hcomp
  have hN : 0 < N := base_pos B _
  have hlo : x X ^ r p ≤ (N:ℝ) := by simpa [N,base] using hmin
  have hhi : (N:ℝ) ≤ x X ^ u p := by simpa [N,base] using hmax
  let E := rectangleSet (Y X) M N
  let mlen := fun j : ℕ × ℕ => 2^j.1*M
  let nlen := fun j : ℕ × ℕ => 2^j.2*N
  have hm (j) : 2 ≤ mlen j := hM.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn (j) : N ≤ nlen j := Nat.le_mul_of_pos_left _ (by positivity)
  let f := clip (Y X) (signedBinom B) (∏ i ∈ Iᶜ, slot B i)
  let g := clip (Y X) 1 (∏ i ∈ I, slot B i)
  have hdiv := fun q hq h4 => (hd X (by omega) q hq h4).2
  have hf := clipped_bound hX1 B Iᶜ hc p _ (signedBinom_bound B) hbudget hdiv
  have hb := clipped_bound hX1 B I hi p (1:ℂ) (by norm_num) hbudget hdiv
  choose co hnorm hcut hsum using fun j => cutoff_modes geom (Y X) (nlen j) (hN.trans_le (hn j))
  let T := fun j => makePiece (mlen j) (nlen j) f g (co j)
  have had (j : ℕ × ℕ) (hj : j ∈ E) : Admissible X A (T j) p := by
    obtain ⟨hab, hprod⟩ := mem_filter.mp hj
    have hj8 : j.2 < 8 := mem_range.mp (mem_product.mp hab).2
    have hmn : mlen j * nlen j ≤ Y X := hprod
    have hnY : nlen j ≤ Y X :=
      (Nat.le_mul_of_pos_left _ (by have := hm j; omega)).trans hmn
    refine ⟨hm j, hN.trans_le (hn j), hmn, hlo.trans (by exact_mod_cast hn j), ?_,
      makePiece_bounds _ _ f g _ _ hf hb (hnorm j), ?_⟩
    · have hfac : (2:ℝ)^j.2 ≤ 256 := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj8.le : 2^j.2 ≤ 2^8)
      calc
        ((nlen j : ℕ) : ℝ) = (2:ℝ)^j.2 * N := by simp [nlen]
        _ ≤ 256 * x X ^ u p := mul_le_mul hfac hhi (Nat.cast_nonneg _) (by norm_num)
        _ ≤ x X ^ p.s * x X ^ u p := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hx0.le _)
        _ = x X ^ a p * x X ^ (-p.s) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          unfold u
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx0.le _)
    · exact (hsum j).trans ((mode_log_bound hX3 hnY).trans (hbudget.trans
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith [xi_pos p]))))
  let en : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  refine ⟨E.card, fun i => T (en i), rectangle_count _ _ _, fun i => had _ (en i).property, ?_⟩
  intro α
  rw [val_convolution B I α, convolution_grid (Y X) (signedBinom B) _ _
    (Ico M (2^8*M)) (Ico N (2^8*N)) (fun _ => group_support B Iᶜ hc)
    (fun _ => group_support B I hi) (fun m hm' => (by omega : 0 < M).trans_le (mem_Ico.mp hm').1)
    (fun n hn' => hN.trans_le (mem_Ico.mp hn').1), rect_sum]
  calc
    _ = ∑ j ∈ E, (T j).val α := sum_congr rfl fun j _ =>
      (makePiece_val _ _ _ f g (co j) (by have := hm j; omega) (hcut j) α).symm
    _ = ∑ j : E, (T j).val α := sum_subtype E (fun _ => Iff.rfl) _
    _ = _ := (Fintype.sum_equiv en _ _ fun _ => rfl).symm

theorem concatenate {ι : Type*} (R : Finset ι) (ok : Piece → Prop) (Z : ι → ℝ → ℂ)
    (rect : ∀ B : R, ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, ok (T i)) ∧ ∀ α, Z B α = ∑ i, (T i).val α) :
    ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 * R.card ∧ (∀ i, ok (T i)) ∧
      ∀ α, (∑ i, (T i).val α) = ∑ B ∈ R, Z B α := by
  choose size family hsize had hval using rect
  let Index := Σ B : R, Fin (size B)
  let en := (Fintype.equivFin Index).symm
  let T := fun i : Fin (Fintype.card Index) => family (en i).1 (en i).2
  refine ⟨_, T, ?_, fun i => had (en i).1 (en i).2, ?_⟩
  · calc
      Fintype.card Index = ∑ B : R, size B := by simp [Index]
      _ ≤ ∑ _B : R, 64 := sum_le_sum fun B _ => hsize B
      _ = 64 * R.card := by simp [Nat.mul_comm]
  · intro α
    calc
      _ = ∑ j : Index, (family j.1 j.2).val α := Fintype.sum_equiv en _ _ fun _ => rfl
      _ = ∑ B : R, ∑ j, (family B j).val α :=
        Fintype.sum_sigma' (fun (B : R) (j : Fin (size B)) => (family B j).val α)
      _ = ∑ B : R, Z B α := sum_congr rfl fun B _ => (hval B α).symm
      _ = _ := (sum_subtype R (fun _ => Iff.rfl) (fun B => Z B α)).symm

theorem box_package (logs : ps_log_budget) (divs : ps_divisor_budget)
    (geom : ps_interval_geom) (hb : ps_hb_boxes) (discard : ps_box_discard) : BoxPackage := by
  intro p
  obtain ⟨Xr, hr3, hr⟩ := box_rectangles logs divs geom p
  obtain ⟨Xd, _, hd⟩ := discard p
  obtain ⟨Xc, _, hcount⟩ := logs 65536 (ξ p) 8 (Boxes.xi_pos p)
  obtain ⟨Xz, _, hmob⟩ := logs 2 (b p - 1/4) 0 (by unfold b; linarith [p.c_pos, p.s_pos])
  have hmargin : 0 < 2 * p.s - 2 * ξ p - 2 * ξ p - coefficientSaving p := by
    unfold coefficientSaving ξ s
    linarith only [p.s_pos]
  obtain ⟨Xa, _, habs⟩ := logs 1024 _ 0 hmargin
  refine ⟨max (max Xr Xd) (max Xc (max Xz Xa)), by omega, ?_⟩
  intro X hX A hA hShell
  have hX3 : 3 ≤ X := by omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  obtain ⟨hHB,hcard⟩ := hb X hX3
  have hscale := Boxes.count_budget p hX3 hcard (by simpa using hcount X (by omega))
  have hz := Boxes.z_bound p hx0 (by simpa using hmob X (by omega))
  let R := (boxes X).filter fun B => x X^u p < (B.U:ℝ) ∧ ∀ i, (B.D i : ℝ) ≤ x X^b p
  have hsub : R ⊆ boxes X := filter_subset _ _
  have hbox (B : Box X) (hB : B ∈ boxes X) : B.U ≤ Y X := (mem_filter.mp hB).2
  have rect (B : R) : ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
      (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, B.val.val α = ∑ i, (T i).val α := by
    obtain ⟨hB, hU, hD⟩ := mem_filter.mp B.property
    exact hr X (by omega) A B hA hU (hbox _ hB) hD
  obtain ⟨l, T, hlen, had, hsum⟩ := concatenate R (fun t => Admissible X A t p) Box.val rect
  have htotal := hlen.trans (Nat.mul_le_mul_left 64 (card_le_card hsub))
  refine ⟨l, T, (by exact_mod_cast htotal : (l:ℝ) ≤ 64*((boxes X).card:ℝ)).trans hscale, had, ?_⟩
  have hres (α : ℝ) : residual X T α = (∑ B ∈ boxes X \ R, B.val α) - Sg X α := by
    rw [residual, Boxes.centered_eq, hHB, hsum, ← sum_sdiff hsub]
    abel
  refine (discarded_shell_mean (Z := residual X T) hx0 hA hShell (filter_subset _ _) (ξ p) ?_).trans ?_
  · intro k hk
    obtain ⟨hkS, hkB⟩ := mem_filter.mp hk
    have hkg : k < P X := mem_range.mp (mem_filter.mp hkS).1
    have hV := Real.rpow_nonneg hx0.le (dStar p)
    change 0 ≤ V X p at hV
    have discarded (B : Box X) (hB : B ∈ boxes X \ R) : ‖B.val (α_k X k)‖ ≤ V X p := by
      obtain ⟨hB, hNR⟩ := mem_sdiff.mp hB
      have hdis := hd X (by omega) B k (hbox _ hB) hkg hkB
      by_cases hshort : (B.U:ℝ) ≤ x X ^ u p
      · exact hdis (Or.inl hshort)
      · have hnall : ¬∀ i, (B.D i:ℝ) ≤ x X ^ b p :=
          fun h => hNR (mem_filter.mpr ⟨hB, lt_of_not_ge hshort, h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hnall
        by_cases hs : B.j ≤ i.val
        · exact hdis (Or.inr ⟨i, hs, (lt_of_not_ge hi).le⟩)
        · have hzi : (z X : ℝ) < B.D i := hz.trans_lt (lt_of_not_ge hi)
          rw [Boxes.val_zero_of_mobius B i (lt_of_not_ge hs) (by exact_mod_cast hzi),
            norm_zero]
          exact hV
    have hdc := norm_sum_le_of_le (boxes X \ R) discarded
    rw [sum_const, nsmul_eq_mul] at hdc
    have hdc' : (((boxes X \ R).card : ℕ) : ℝ) ≤ (boxes X).card := by
      exact_mod_cast card_le_card (sdiff_subset : boxes X \ R ⊆ boxes X)
    have hsize' : ((boxes X).card : ℝ) ≤ x X ^ ξ p := by
      have : (0 : ℝ) ≤ (boxes X).card := Nat.cast_nonneg _
      linarith
    have hone : 1 ≤ x X ^ ξ p := Real.one_le_rpow hx (Boxes.xi_pos p).le
    rw [hres]
    calc
      _ ≤ ‖∑ B ∈ boxes X \ R, B.val (α_k X k)‖ + ‖Sg X (α_k X k)‖ := norm_sub_le _ _
      _ ≤ (x X ^ ξ p) * V X p + V X p := add_le_add
        (hdc.trans (mul_le_mul_of_nonneg_right (hdc'.trans hsize') hV))
        ((hShell.2 k hk).trans (Boxes.model_le_V p hx))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hone hV]

  · exact mass_budget p hx0 (C := 4) (K := 256) (by norm_num)
      (by simpa [show (4 : ℝ) * 256 = 1024 by norm_num] using habs X (by omega))

end
end Goldbach.GeneralTargets

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingRankRangeAuxWindow (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

lemma torusDist_neg (y : ℝ) : torusDist (-y) = torusDist y := by
  have h (z : ℝ) : torusDist (-z) ≤ torusDist z := calc
    _ ≤ |-z - ((-round z : ℤ) : ℝ)| := round_le (-z) (-round z)
    _ = _ := by
      rw [Int.cast_neg, show -z - -(round z : ℝ) = -(z - (round z : ℝ)) by ring, abs_neg]
      rfl
  exact le_antisymm (h y) (by simpa only [neg_neg] using h (-y))

end
end Goldbach.PowerSavingRankRange

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingTypeIAuxArc (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

theorem shell_exponent_pos (p : PSExponents) : 0 < a p - p.s := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold a c
  linarith [p.c_lt]

end
end Goldbach.TypeI

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingTypeI (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

theorem ps_second_arc_of : ps_second_arc := TypeI.second_arc

theorem short_margin (p : PSExponents) : 0 < dStar p - u p := by
  simp only [dStar, w, u, a, c]
  linarith [p.c_pos, p.s_pos]

theorem long_margin (p : PSExponents) :
    max (1 - b p) (1 - (a p - p.s)) + ξ p ≤ dStar p := by
  have hm := p.margin
  rw [rangeGap] at hm
  rw [← le_sub_iff_add_le]
  apply max_le <;> simp only [b, a, c, ξ, s, dStar, w] <;> linarith [p.s_pos]

theorem multiplier_terms_le {X : ℕ} (p : PSExponents) (hX : 3 ≤ X)
    {t D : ℕ} (ht : 2 ≤ t) (hD : 0 < D) (hDlarge : x X ^ b p ≤ (D : ℝ))
    (hB : 1 ≤ B₀ X p) (htLower : 3 * B₀ X p / 4 ≤ (t : ℝ))
    (htUpper : (t : ℝ) ≤ 5 * x X / B₀ X p) :
    (t : ℝ) * (1 + Real.log t) + ((Y X / D : ℕ) : ℝ) * (1 + Real.log t) +
      ((Y X / D : ℕ) : ℝ) * D / t ≤
      30 * L X * x X ^ max (1 - b p) (1 - (a p - p.s)) := by
  let N := Y X / D
  let H := 1 + Real.log (t : ℝ)
  let M := x X ^ max (1 - b p) (1 - (a p - p.s))
  have hx3 : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hx1 : 1 ≤ x X := by linarith only [hx3]
  have hx0 : 0 < x X := by linarith only [hx3]
  have hBpos : 0 < B₀ X p := zero_lt_one.trans_le hB
  have hDt : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM : 0 < M := Real.rpow_pos_of_pos hx0 _
  have hXB : x X / B₀ X p ≤ M := by
    calc
      _ = x X ^ (1 - (a p - p.s)) := by
        rw [Real.rpow_sub hx0 (1 : ℝ) (a p - p.s), Real.rpow_one, B₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  have hXD : x X / D ≤ M := by
    calc
      _ ≤ x X / x X ^ b p :=
        div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hx0 _) hDlarge
      _ = x X ^ (1 - b p) := by rw [Real.rpow_sub hx0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have htM : (t : ℝ) ≤ 5 * M := by
    rw [mul_div_assoc] at htUpper
    exact htUpper.trans (mul_le_mul_of_nonneg_left hXB (by norm_num))
  have hND : (N : ℝ) * (D : ℝ) ≤ 2 * x X := by
    have hn : N * D ≤ Y X := Nat.div_mul_le_self _ _
    unfold x Y at *
    exact_mod_cast hn
  have hNM : (N : ℝ) ≤ 2 * M := by
    have hh := (le_div_iff₀ hDt).mpr hND
    rw [mul_div_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hXD (by norm_num))
  have hNT : (N : ℝ) * D / t ≤ 3 * M := by
    calc
      _ ≤ 2 * x X / t := div_le_div_of_nonneg_right hND htpos.le
      _ ≤ 3 * (x X / B₀ X p) := by
        rw [← mul_div_assoc, div_le_div_iff₀ htpos hBpos]
        have hh : B₀ X p ≤ (3 : ℝ) / 2 * t := by linarith only [htLower, htpos]
        have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * x X by positivity)
        linarith only [hh']
      _ ≤ _ := mul_le_mul_of_nonneg_left hXB (by norm_num)
  have htX : (t : ℝ) ≤ 5 * x X := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ 5 * x X by positivity)
      (show 0 < (1 : ℝ) by norm_num) hB
    exact htUpper.trans (by simpa using hh)
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith only [Real.log_natCast_nonneg t]
  have hHL : H ≤ 3 * L X := by
    have hsq : (t : ℝ) ≤ (2 * x X) ^ 2 := by nlinarith only [htX, hx3, sq_nonneg (x X - 3)]
    have hl := Real.log_le_log htpos hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hlog := Real.log_nonneg (show 1 ≤ 2 * x X by linarith only [hx3])
    dsimp [H, L]
    linarith only [hl, hlog]
  have htH := mul_le_mul_of_nonneg_right htM (zero_le_one.trans hH)
  have hNH := mul_le_mul_of_nonneg_right hNM (zero_le_one.trans hH)
  have hNTH := hNT.trans (show 3 * M ≤ 3 * M * H by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 3 * M))
  change (t : ℝ) * H + (N : ℝ) * H + (N : ℝ) * D / t ≤ 30 * L X * M
  calc
    _ ≤ (10 * M) * H := by linarith only [htH, hNH, hNTH]
    _ ≤ (10 * M) * (3 * L X) := mul_le_mul_of_nonneg_left hHL (by positivity)
    _ = _ := by ring

theorem ps_box_discard_of (hlog : ps_log_budget) (hdiv : ps_divisor_budget)
    (hgeom : ps_interval_geom) : ps_box_discard := by
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  intro p
  have hξ : 0 < ξ p := div_pos p.s_pos (by norm_num)
  obtain ⟨Xshort, hXshort, hshort⟩ := hlog 16 (dStar p - u p) 8 (short_margin p)
  obtain ⟨Xlong, hXlong, hlong⟩ := hlog (960 * C) (ξ p / 2) 9 (half_pos hξ)
  obtain ⟨Xbase, hXbase, hbase⟩ := hlog 4 (a p - p.s) 0 (TypeI.shell_exponent_pos p)
  obtain ⟨Xdiv, hXdiv, hdiv'⟩ := hdiv p
  obtain ⟨Xarc, hXarc, harc⟩ := ps_second_arc_of p
  refine ⟨max (max Xshort Xlong) (max Xbase (max Xdiv Xarc)), by omega, ?_⟩
  intro X hX box k _ _ hshell hcase
  have hX3 : 3 ≤ X := by omega
  have hx1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hL : 0 ≤ L X := zero_le_one.trans (TypeI.one_le_L X)
  rcases hcase with hU | ⟨i, hi, hiD⟩
  · have hbudget : 16 * L X ^ 8 ≤ x X ^ (dStar p - u p) := by
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)] using hshort X (by omega)
    calc
      _ ≤ 16 * L X ^ 8 * (box.U : ℝ) := TypeI.short_box_bound box _
      _ ≤ x X ^ (dStar p - u p) * x X ^ u p :=
        mul_le_mul hbudget hU (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = V X p := by rw [← Real.rpow_add hx0, sub_add_cancel, V]
  · let D := box.D i
    let N := Y X / D
    let α := α_k X k
    let exponent := max (1 - b p) (1 - (a p - p.s))
    let M := x X ^ exponent
    have hD : 0 < D := TypeI.box_D_pos box i
    have hM : 0 < M := Real.rpow_pos_of_pos hx0 _
    have hsize : 1 ≤ box.j + box.level.val ∧ box.j + box.level.val ≤ 8 := by
      have h := box.level.isLt
      change box.level.val < 4 at h
      change 1 ≤ box.level.val + 1 + box.level.val ∧ box.level.val + 1 + box.level.val ≤ 8
      omega
    have hfactor (n : ℕ) (hn : n ∈ Icc 1 N) :
        ((orderedFactorizations (box.j + box.level.val) n).card : ℝ) ≤ x X ^ (ξ p / 2) := by
      have hny := (mem_Icc.mp hn).2.trans (Nat.div_le_self (Y X) D)
      have h4 : n ≤ 4 * X := by unfold Y at hny; omega
      exact (hdiv' X (by omega) n (mem_Icc.mp hn).1 h4).2 _ hsize.1 hsize.2
    have hB : 4 ≤ B₀ X p := by
      simpa only [B₀, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), pow_zero, mul_one] using
        hbase X (by omega)
    obtain ⟨d', hd', htLower, htUpper, htβ⟩ := harc X (by omega) α (chosenArc X k).val
      ((chosenArc X k).property hX3) hshell
    have ht : 2 ≤ d'.q := by
      have ht' : (2 : ℝ) ≤ d'.q := by linarith only [hB, htLower]
      exact_mod_cast ht'
    obtain ⟨_, _, hcop, _, he⟩ := hd'
    have hphase : α = (d'.num : ℝ) / d'.q + d'.shift + d'.β := by rw [he]; ring
    have hsum : (∑ n ∈ Icc 1 N, geomMajorant D ((n : ℝ) * α)) ≤
        C * ((d'.q : ℝ) * (1 + Real.log d'.q) + (N : ℝ) * (1 + Real.log d'.q) +
          (N : ℝ) * D / d'.q) := by
      rw [hphase]
      exact hblocks d'.q D N d'.num d'.shift d'.β ht hD hcop htβ
    have hterms := multiplier_terms_le p hX3 ht hD hiD (by linarith only [hB]) htLower htUpper
    have hbudget : (960 * C) * L X ^ 9 ≤ x X ^ (ξ p / 2) := by
      simpa only [abs_of_pos (by positivity : 0 < 960 * C)] using hlong X (by omega)
    have hcoef : 0 ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) := by positivity
    calc
      _ ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) *
          ∑ n ∈ Icc 1 N, geomMajorant D ((n : ℝ) * α) :=
        TypeI.long_box_bound hgeom box i hi α _ hfactor
      _ ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) * (C * (30 * L X * M)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hterms hC.le)) hcoef
      _ = (960 * C * L X ^ 9) * x X ^ (ξ p / 2) * M := by ring
      _ ≤ x X ^ (ξ p / 2) * x X ^ (ξ p / 2) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx0.le _)) hM.le
      _ = x X ^ (exponent + ξ p) := by
        dsimp [M]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      _ ≤ V X p := Real.rpow_le_rpow_of_exponent_le hx1 (long_margin p)

end
end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingRowsAuxMean (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Rows

open Finset
open scoped Classical

theorem gridMean_mono (modulus : ℕ) {E G : Finset ℕ} (hEG : E ⊆ G) (Z : ℝ → ℂ) :
    gridMean modulus E Z ≤ gridMean modulus G Z :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hEG fun _ _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

theorem gridMean_sdiff_add (modulus : ℕ) {E G : Finset ℕ} (hGE : G ⊆ E) (Z : ℝ → ℂ) :
    gridMean modulus (E \ G) Z + gridMean modulus G Z = gridMean modulus E Z := by
  rw [gridMean, gridMean, gridMean, ← add_div, sum_sdiff hGE]

theorem gridMean_add_le (modulus : ℕ) (E : Finset ℕ) (Z U : ℝ → ℂ) :
    gridMean modulus E (fun α => Z α + U α) ≤
      2 * gridMean modulus E Z + 2 * gridMean modulus E U := by
  unfold gridMean
  calc
    _ ≤ (∑ k ∈ E, (2 * ‖Z (gridPoint modulus k)‖ ^ 2 +
        2 * ‖U (gridPoint modulus k)‖ ^ 2)) / (modulus : ℝ) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith only [sq_nonneg (‖Z (gridPoint modulus k)‖ - ‖U (gridPoint modulus k)‖)]
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

lemma weighted_norm_sum_sq_le {ι : Type*} (I : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ‖∑ i ∈ I, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, w i * ‖z i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ I, (w i : ℂ) * z i‖ ≤ ∑ i ∈ I, w i * ‖z i‖ :=
    norm_sum_le_of_le _ fun i hi => by rw [norm_mul, Complex.norm_of_nonneg (hw i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

theorem gridMean_weighted_sum_le {ι : Type*} (modulus : ℕ) (E : Finset ℕ) (I : Finset ι)
    (w : ι → ℝ) (Z : ι → ℝ → ℂ) (B : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hZ : ∀ i ∈ I, gridMean modulus E (Z i) ≤ B) :
    gridMean modulus E (fun α => ∑ i ∈ I, (w i : ℂ) * Z i α) ≤ (∑ i ∈ I, w i) ^ 2 * B := by
  calc
    _ ≤ (∑ k ∈ E, (∑ i ∈ I, w i) * ∑ i ∈ I, w i * ‖Z i (gridPoint modulus k)‖ ^ 2) /
        (modulus : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun k _ =>
        weighted_norm_sum_sq_le I w (fun i => Z i (gridPoint modulus k)) hw) (Nat.cast_nonneg _)
    _ = ((∑ i ∈ I, w i) * ∑ i ∈ I, w i * ∑ k ∈ E, ‖Z i (gridPoint modulus k)‖ ^ 2) /
        (modulus : ℝ) := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ = (∑ i ∈ I, w i) * ∑ i ∈ I, w i * gridMean modulus E (Z i) := by
      simp only [gridMean, mul_div_assoc, sum_div]
    _ ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, w i * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hZ i hi) (hw i hi))
        (sum_nonneg hw)
    _ = _ := by rw [← sum_mul]; ring

end Goldbach.Rows

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingRowsAuxTriples (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Rows

open Finset
open scoped Classical

lemma sum_fine_card_eq_sum_witnesses (X N : ℕ) (Z : Finset ℤ) (Θ : Finset ℕ) (width : ℝ) :
    ∑ k ∈ Θ, ((fineTriples Z N (α_k X k) width).card : ℝ) =
      ∑ t ∈ tripleSet Z N, (witnessCount (P X) Θ (tripleQuot t) width : ℝ) := by
  let close (k : ℕ) (t : (ℤ × ℤ) × ℕ) := torusDist ((tripleQuot t : ℝ) * α_k X k) ≤ width
  change (∑ k ∈ Θ, (((tripleSet Z N).filter (close k)).card : ℝ)) =
    ∑ t ∈ tripleSet Z N, ((Θ.filter (fun k => close k t)).card : ℝ)
  calc
    _ = ∑ k ∈ Θ, ∑ t ∈ tripleSet Z N, if close k t then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, close]
    _ = ∑ t ∈ tripleSet Z N, ∑ k ∈ Θ, if close k t then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun t _ => ?_
      rw [card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem commonTriples_card_lower {X N : ℕ} {A Θ : Finset ℕ} {p : PSExponents}
    (hΘ : Θ.Nonempty) (hDv : 0 < Dv X p) (hv : 0 < v X p)
    (htotal : ((tripleSet (Aℤ A) N).card : ℝ) ≤ Dv X p * (m A) ^ 2)
    (hfine : ∀ k ∈ Θ,
      v X p * (m A) ^ 2 / 2 ≤ ((fineTriples (Aℤ A) N (α_k X k) (fineWidth X N p)).card : ℝ)) :
    v X p * (m A) ^ 2 / 4 ≤ ((commonTriples X A N Θ p).card : ℝ) := by
  let triples := tripleSet (Aℤ A) N
  let R : ℝ := Θ.card
  let witnesses (t : (ℤ × ℤ) × ℕ) : ℝ := witnessCount (P X) Θ (tripleQuot t) (fineWidth X N p)
  let isCommon (t : (ℤ × ℤ) × ℕ) : Prop := ω X p * R ≤ witnesses t
  have hR : 0 < R := Nat.cast_pos.mpr (card_pos.mpr hΘ)
  have hω : 0 ≤ ω X p := div_nonneg hv.le (mul_nonneg (by norm_num) hDv.le)
  have hcount : R * (v X p * (m A) ^ 2 / 2) ≤ ∑ t ∈ triples, witnesses t := by
    calc
      _ = ∑ _ ∈ Θ, v X p * (m A) ^ 2 / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Θ, ((fineTriples (Aℤ A) N (α_k X k) (fineWidth X N p)).card : ℝ) :=
        sum_le_sum hfine
      _ = _ := sum_fine_card_eq_sum_witnesses X N (Aℤ A) Θ (fineWidth X N p)
  have hωDv : ω X p * Dv X p = v X p / 4 := by
    rw [ω]
    field_simp [hDv.ne']
  have hupper : (∑ t ∈ triples, witnesses t) ≤
      ((commonTriples X A N Θ p).card : ℝ) * R + R * (v X p * (m A) ^ 2 / 4) := by
    rw [← sum_filter_add_sum_filter_not triples isCommon witnesses]
    refine add_le_add ?_ ?_
    · calc
        ∑ t ∈ triples.filter isCommon, witnesses t ≤ ∑ _ ∈ triples.filter isCommon, R :=
          sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)
        _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl
    · calc
        ∑ t ∈ triples.filter (fun t => ¬ isCommon t), witnesses t ≤
            ∑ _ ∈ triples.filter (fun t => ¬ isCommon t), ω X p * R :=
          sum_le_sum fun _ ht => le_of_not_ge (mem_filter.mp ht).2
        _ = ((triples.filter (fun t => ¬ isCommon t)).card : ℝ) * (ω X p * R) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (triples.card : ℝ) * (ω X p * R) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (mul_nonneg hω hR.le)
        _ ≤ (Dv X p * (m A) ^ 2) * (ω X p * R) :=
          mul_le_mul_of_nonneg_right htotal (mul_nonneg hω hR.le)
        _ = (ω X p * Dv X p) * (m A) ^ 2 * R := by ring
        _ = _ := by rw [hωDv]; ring
  apply le_of_mul_le_mul_right _ hR
  linarith only [hcount, hupper]

end Goldbach.Rows

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingProgressionsAuxMultiples (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace PowerSavingProgressions

lemma eventually_rpow_gt (C exponent : ℝ) (hC : 0 ≤ C) (he : 0 < exponent) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → C < x X ^ exponent := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ exponent⁻¹)
  refine ⟨max 3 n, le_max_left _ _, fun X hX => ?_⟩
  have hle : (n : ℝ) ≤ x X := Nat.cast_le.mpr ((le_max_right 3 n).trans hX)
  exact (Real.rpow_inv_lt_iff_of_pos hC (Nat.cast_nonneg X) he).mp (hn.trans_le hle)

end PowerSavingProgressions

open PowerSavingProgressions

end
end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingRankRange (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset PowerSavingRankRange
open scoped Classical

noncomputable section

theorem ps_unit_on_shell_of : ps_unit_on_shell := by
  intro p
  obtain ⟨Xa, hXa, harc⟩ := ps_second_arc_of p
  obtain ⟨Xd, _, hdiv⟩ := ps_divisor_budget_of p
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 18 (ξ p) 1 (PowerSavingShell.xi_pos p)
  refine ⟨max Xa (max Xd Xl), le_trans hXa (le_max_left _ _), ?_⟩
  intro X hX k d _ hshell hd hdX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hB : 0 < B₀ X p := Real.rpow_pos_of_pos hx _
  have hL : 0 ≤ L X := by linarith only [PowerSavingGap.one_le_L X]
  obtain ⟨arc, ha, hlo, hhi, hβ⟩ := harc X (by omega) _ _ ((chosenArc X k).property (by omega)) hshell
  have hscale : Progression.rowScale d ≤ 3 * L X := by
    have hdx : (d : ℝ) ≤ x X := Nat.cast_le.mpr hdX
    have hd2x : (d : ℝ) ≤ 2 * x X := by linarith only [hdx, hx]
    exact (Progression.rowScale_le d hd).trans
      (mul_le_mul_of_nonneg_left (PowerSavingShell.one_add_log_le_L hd hd2x) (by norm_num))
  have hdivisors : (d.divisors.card : ℝ) ≤ x X ^ ξ p := (hdiv X (by omega) d hd (by omega)).1
  have hbudget : 18 * L X ≤ x X ^ ξ p := by simpa using hlog X (by omega)
  have hden : max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) ≤ 6 * x X / B₀ X p := by
    apply max_le
    · exact hhi.trans (div_le_div_of_nonneg_right (by linarith only [hx]) hB.le)
    · calc
        _ ≤ 2 * (Y X : ℝ) / (3 * B₀ X p / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (16 / 3) * x X / B₀ X p := by rw [PowerSavingGap.cast_Y]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hx]) hB.le
  have hquot : x X / B₀ X p = x X ^ (1 - a p + p.s) := calc
    _ = x X ^ (1 : ℝ) / x X ^ (a p - p.s) := by rw [Real.rpow_one, B₀]
    _ = _ := by rw [← Real.rpow_sub hx]; congr 1; ring
  calc
    _ ≤ Progression.rowScale d * (d.divisors.card : ℝ) * max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) :=
      unit_expSum_le ps_interval_geom_of hd (Y X) arc ha hβ
    _ ≤ (3 * L X * x X ^ ξ p) * (6 * x X / B₀ X p) := by gcongr
    _ = (18 * L X) * x X ^ ξ p * (x X / B₀ X p) := by ring
    _ ≤ x X ^ ξ p * x X ^ ξ p * (x X / B₀ X p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget (by positivity)) (by positivity)
    _ = _ := by rw [hquot, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring

end
end Goldbach

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.GeneralHighShell (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.GeneralTargets

open Finset PowerSavingRankRange
open scoped Classical

lemma shell_subset_grid (X : ℕ) (A : Finset ℕ) (p : PSExponents) : ℋ X A p ⊆ grid (P X) :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma highShell_subset_shell (X : ℕ) (A : Finset ℕ) (p : PSExponents) :
    highShell X A p ⊆ ℋ X A p := filter_subset _ _

theorem high_shell : HighShell := by
  intro p
  obtain ⟨Xu, hXu, hunit⟩ := ps_unit_on_shell_of p
  have hmargin₁ : 0 < 2 * p.s - 2 * ξ p - coefficientSaving p := by
    unfold coefficientSaving ξ s
    linarith only [p.s_pos]
  let exponent := 1 - a p + p.s + 2 * ξ p
  have hmargin₂ : 0 < dStar p - exponent := by
    have hm := p.margin
    unfold rangeGap at hm
    dsimp [exponent, dStar, w, a, c, ξ, s]
    linarith only [hm, p.s_pos]
  obtain ⟨Xl, _, hlow⟩ := ps_log_budget_of 32 _ 0 hmargin₁
  obtain ⟨Xg, _, hgap⟩ := ps_log_budget_of 2 _ 0 hmargin₂
  refine ⟨max Xu (max Xl Xg), hXu.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hShell hmass
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  have hlowMass : gridMean (P X)
      ((ℋ X A p).filter fun k => ¬2 * V X p ≤ ‖F X (α_k X k)‖) (F X) ≤ gapSize X p / 8 := by
    refine (discarded_shell_mean hx hA hShell ((filter_subset _ _).trans (filter_subset _ _)) 0
      (Z := F X) ?_).trans ?_
    · intro k hk
      rw [Real.rpow_zero, mul_one]
      exact (lt_of_not_ge (mem_filter.mp hk).2).le
    · exact mass_budget p hx (C := 4) (K := 8) (by norm_num)
        (by simpa [show (4 : ℝ) * 8 = 32 by norm_num] using hlow X (by omega))
  have hsplit := PowerSavingShell.gridMean_filter_add (P X) (ℋ X A p) (F X)
    (fun k => 2 * V X p ≤ ‖F X (α_k X k)‖)
  change gridMean (P X) (highShell X A p) (F X) + _ = _ at hsplit
  refine ⟨by linarith only [hmass, hlowMass, hsplit], ?_⟩
  intro k hk d hd hdX
  have hks := highShell_subset_shell X A p hk
  have hkgrid : k < P X := mem_range.mp (shell_subset_grid X A p hks)
  have hunitAt : ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤ x X ^ exponent :=
    hunit X (by omega) k d hkgrid (mem_filter.mp hks).2 hd hdX
  have hmodelAt : ‖Sg X (α_k X k)‖ ≤ x X ^ exponent := (hShell.2 k hks).trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp [exponent]; linarith only [PowerSavingShell.xi_pos p]))
  have htwo : 2 * x X ^ exponent ≤ V X p := calc
    _ ≤ x X ^ (dStar p - exponent) * x X ^ exponent :=
      mul_le_mul_of_nonneg_right (by simpa using hgap X (by omega)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, V]
  have hF : F X (α_k X k) =
      stepError X d (α_k X k) + expSum (unitDensity d) (Y X) (α_k X k) - Sg X (α_k X k) := by
    rw [Boxes.centered_eq]
    unfold stepError
    ring
  have hnorm : ‖F X (α_k X k)‖ ≤ ‖stepError X d (α_k X k)‖ + V X p := calc
    _ ≤ ‖stepError X d (α_k X k)‖ + ‖expSum (unitDensity d) (Y X) (α_k X k)‖ + ‖Sg X (α_k X k)‖ := by
      rw [hF]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hunitAt, hmodelAt, htwo]
  have hlarge := (mem_filter.mp hk).2
  linarith only [hlarge, hnorm]

theorem rank_occupancy (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (p : PSExponents) (E₀ : Finset ℕ) (d : ℕ) (t : ℝ),
      3 ≤ X → E₀ ⊆ grid (P X) → 1 ≤ d → d ≤ X →
      (∀ k ∈ E₀, V X p ≤ ‖stepError X d (α_k X k)‖) →
      (witnessCount (P X) E₀ (d : ℤ) t : ℝ) ≤
        C * (P X : ℝ) * x X * L X ^ 4 * max t ((d : ℝ) / x X) / V X p ^ 2 := by
  obtain ⟨C, hC, hstep⟩ := ps_step_window_of H
  refine ⟨64 * C, by positivity, ?_⟩
  intro X p E₀ d t hX hE₀ hd hdX hVAt
  let E := E₀.filter (fun k => torusDist (((d : ℤ) : ℝ) * gridPoint (P X) k) ≤ t)
  let length := rankWindowLength X d t
  let z := max t ((d : ℝ) / x X)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hV : 0 < V X p := Real.rpow_pos_of_pos hx _
  obtain ⟨hlen, hspan, hinv, hcap⟩ := rankWindowLength_bounds (by omega) hd hdX t
  have hl : 0 < (length : ℝ) := Nat.cast_pos.mpr hlen
  have hgrid : E ⊆ grid (P X) := (filter_subset _ _).trans hE₀
  let weight (k : ℕ) := ‖stepError X d (α_k X k) * negativeBlock length ((d : ℝ) * α_k X k)‖ ^ 2
  have hpoint (k : ℕ) (hk : k ∈ E) : (V X p * (length : ℝ) / 2) ^ 2 ≤ weight k := by
    obtain ⟨hkH, hknear⟩ := mem_filter.mp hk
    have ht : torusDist ((d : ℝ) * α_k X k) ≤ t := by simpa only [Int.cast_natCast, α_k] using hknear
    have hwindow := negativeBlock_norm_lower length ((d : ℝ) * α_k X k) (by
      by_cases h : length = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left ht hl.le).trans (hcap (by omega))))
    have hlarge := hVAt k hkH
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul hlarge hwindow (by positivity) (norm_nonneg _)
  have hsum : (E.card : ℝ) * (V X p * (length : ℝ) / 2) ^ 2 ≤
      (C * x X * (length : ℝ) * L X ^ 4) * (P X : ℝ) := calc
    _ = ∑ _k ∈ E, (V X p * (length : ℝ) / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ E, weight k := sum_le_sum hpoint
    _ ≤ ∑ k ∈ grid (P X), weight k := sum_le_sum_of_subset_of_nonneg hgrid (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (div_le_iff₀ hP).mp (hstep X d length (by omega) hd hlen hspan)
  have hcancel : (E.card : ℝ) * V X p ^ 2 * (length : ℝ) ≤ 4 * C * (P X : ℝ) * x X * L X ^ 4 := by
    apply le_of_mul_le_mul_right _ hl
    nlinarith only [hsum]
  change (E.card : ℝ) ≤ (64 * C) * (P X : ℝ) * x X * L X ^ 4 * z / V X p ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hV)).mpr
  calc
    _ ≤ ((E.card : ℝ) * V X p ^ 2) * (16 * z * (length : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hinv
    _ = ((E.card : ℝ) * V X p ^ 2 * (length : ℝ)) * (16 * z) := by ring
    _ ≤ (4 * C * (P X : ℝ) * x X * L X ^ 4) * (16 * z) :=
      mul_le_mul_of_nonneg_right hcancel (by positivity)
    _ = _ := by ring

end Goldbach.GeneralTargets

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.GeneralTriples (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.GeneralTargets

open Finset
open scoped Classical

lemma x_pos_of_three {X : ℕ} (hX : 3 ≤ X) : 0 < x X :=
  Nat.cast_pos.mpr (by omega)

theorem targets_support {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    Aℤ A ⊆ Icc (X : ℤ) (D X) := by
  intro i hi
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hi
  obtain ⟨hlo, hhi⟩ := hA.1 n hn
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · change (X : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlo
  · change (n : ℤ) ≤ ((2 * X : ℕ) : ℤ)
    exact_mod_cast hhi

theorem targets_support_nonneg {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    Aℤ A ⊆ Icc 0 (D X) :=
  (targets_support hA).trans (Icc_subset_Icc_left (Int.natCast_nonneg _))

theorem total_triples_le {X N : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X → (n.divisors.card : ℝ) ≤ Dv X p)
    (hDv : 0 ≤ Dv X p) :
    ((tripleSet (Aℤ A) N).card : ℝ) ≤ Dv X p * (m A) ^ 2 := by
  have hshort (h : ℤ) (hlo : 1 ≤ |h|) (hhi : |h| ≤ D X) :
      ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ∣ h).card ≤ ⌊Dv X p⌋₊ := by
    have hpos : 1 ≤ h.natAbs := by
      have hc : (1 : ℤ) ≤ (h.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact hlo
      exact_mod_cast hc
    have hupper : h.natAbs ≤ 2 * X := by
      have hc : (h.natAbs : ℤ) ≤ ((2 * X : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hhi
      exact_mod_cast hc
    refine (card_le_card (t := h.natAbs.divisors) ?_).trans
      (Nat.le_floor (hdiv h.natAbs hpos (by omega)))
    intro n hn
    obtain ⟨q, hq⟩ := (mem_filter.mp hn).2
    refine Nat.mem_divisors.mpr ⟨⟨q.natAbs, ?_⟩, by omega⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hq
  calc
    _ ≤ (⌊Dv X p⌋₊ : ℝ) * (m A) ^ 2 := by
      have ht := tripleSet_card_le (Aℤ A) (D X) N ⌊Dv X p⌋₊ (targets_support_nonneg hA) hshort
      rw [Aℤ, card_map] at ht
      unfold m
      exact_mod_cast ht
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hDv) (sq_nonneg _)

theorem triple_quot_bounds {X N : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p)
    {t : (ℤ × ℤ) × ℕ} (ht : t ∈ tripleSet (Aℤ A) N) :
    tripleQuot t ≠ 0 ∧ |tripleQuot t| * (N : ℤ) ≤ (X : ℤ) := by
  obtain ⟨ht, hne, hdvd⟩ := mem_filter.mp ht
  obtain ⟨hab, hn⟩ := mem_product.mp ht
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have ha' := mem_Icc.mp (targets_support hA ha)
  have hb' := mem_Icc.mp (targets_support hA hb)
  have hn' : (N : ℤ) ≤ t.2 := by exact_mod_cast (mem_Ico.mp hn).1
  have hmul : tripleQuot t * (t.2 : ℤ) = t.1.1 - t.1.2 := Int.ediv_mul_cancel hdvd
  refine ⟨fun he => hne (sub_eq_zero.mp ?_), ?_⟩
  · simpa only [he, zero_mul] using hmul.symm
  · calc
      |tripleQuot t| * (N : ℤ) ≤ |tripleQuot t| * (t.2 : ℤ) :=
        mul_le_mul_of_nonneg_left hn' (abs_nonneg _)
      _ = |t.1.1 - t.1.2| := by rw [← hmul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ (X : ℤ) := by
        simp only [D, Y, Nat.cast_mul, Nat.cast_ofNat] at ha' hb'
        exact abs_le.mpr ⟨by omega, by omega⟩

theorem fine_rows (hdiv : ps_divisor_budget) :
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (k : ℕ), GTargets X A p → Admissible X A T p →
      W_T X A T p ≤ pieceRow X A T k →
      let total : ℝ := (tripleSet (Aℤ A) T.N).card
      let fine : ℝ := (fineTriples (Aℤ A) T.N (α_k X k) (fineWidth X T.N p)).card
      total ≤ Dv X p * (m A) ^ 2 ∧
        v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) ∧
        v X p * (m A) ^ 2 / 2 ≤ fine := by
  intro p
  obtain ⟨X₁, hX₁, hdivs⟩ := hdiv p
  have hgap : 0 < s p - 20 * ξ p := by
    change 0 < p.s - 20 * (p.s / 10000)
    linarith only [p.s_pos]
  obtain ⟨X₂, _, hlarge⟩ := ps_log_budget_of 4 (s p - 20 * ξ p) 0 hgap
  refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A T k hA hT hrow
  have hX₁' := (le_max_left X₁ X₂).trans hX
  have hX₂' := (le_max_right X₁ X₂).trans hX
  have hx := x_pos_of_three (hX₁.trans hX₁')
  have hDv : 0 < Dv X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hΛ : 0 < Λ X p := div_pos (mul_pos (by norm_num) hDv) hv
  have hNr : 0 < (T.N : ℝ) := by exact_mod_cast hT.2.1
  let total : ℝ := (tripleSet (Aℤ A) T.N).card
  let fine : ℝ := (fineTriples (Aℤ A) T.N (α_k X k) (fineWidth X T.N p)).card
  change total ≤ Dv X p * (m A) ^ 2 ∧
    v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) ∧
    v X p * (m A) ^ 2 / 2 ≤ fine
  have htotal : total ≤ Dv X p * (m A) ^ 2 :=
    total_triples_le hA (fun n hlo hhi => (hdivs X hX₁' n hlo hhi).1) hDv.le
  have hnorm : v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) := by
    apply le_of_mul_le_mul_left _ hNr
    calc
      _ = W_T X A T p := by rw [W_T]; ring
      _ ≤ pieceRow X A T k := hrow
      _ ≤ _ := by
        simpa only [pieceRow, fine, fineWidth, total, Aℤ, card_map, m] using
          weightedRow_bound (Aℤ A) T.M T.N hT.2.1 (Λ X p) hΛ (α_k X k)
  have hsmall : x X ^ (-s p) ≤ v X p / 4 := by
    have hbound : (4 : ℝ) ≤ x X ^ (s p - 20 * ξ p) := by simpa using hlarge X hX₂'
    have hmul := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hx.le (-s p))
    rw [← Real.rpow_add hx, show s p - 20 * ξ p + -s p = -20 * ξ p by ring] at hmul
    unfold v
    linarith only [hmul]
  have hdiag : (T.N : ℝ) * m A ≤ v X p * (m A) ^ 2 / 4 := by
    calc
      _ ≤ (m A * x X ^ (-s p)) * m A :=
        mul_le_mul_of_nonneg_right hT.2.2.2.2.1 (Nat.cast_nonneg _)
      _ = x X ^ (-s p) * (m A) ^ 2 := by ring
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div₀] using mul_le_mul_of_nonneg_right hsmall (sq_nonneg (m A))
  have htail : total / (2 * Λ X p) ≤ v X p * (m A) ^ 2 / 4 := by
    calc
      _ ≤ (Dv X p * (m A) ^ 2) / (2 * Λ X p) := div_le_div_of_nonneg_right htotal (by positivity)
      _ = _ := by
        rw [Λ]
        field_simp [hDv.ne', hv.ne']
        ring
  exact ⟨htotal, hnorm, by linarith only [hnorm, hdiag, htail]⟩

theorem common_quotients (hdiv : ps_divisor_budget) :
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), GTargets X A p → Admissible X A T p →
      Θ.Nonempty → (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      v X p * (m A) ^ 2 / 4 ≤ ((commonTriples X A T.N Θ p).card : ℝ) ∧
      ∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ) := by
  intro p
  obtain ⟨X₁, hX₁, hfine⟩ := fine_rows hdiv p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A T Θ hA hT hΘ hrows
  have hx := x_pos_of_three (hX₁.trans hX)
  obtain ⟨k, hk⟩ := hΘ
  have htotal := (hfine X hX A T k hA hT (hrows k hk)).1
  refine ⟨Rows.commonTriples_card_lower ⟨k, hk⟩ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)
    htotal (fun i hi => (hfine X hX A T i hA hT (hrows i hi)).2.2), ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
  obtain ⟨htT, htGood⟩ := mem_filter.mp ht
  obtain ⟨hzero, hbound⟩ := triple_quot_bounds hA htT
  exact ⟨hzero, hbound, htGood⟩

end Goldbach.GeneralTargets

end RoughShiftExceptionalLibrary
