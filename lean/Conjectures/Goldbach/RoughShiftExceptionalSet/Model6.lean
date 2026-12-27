import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Model5

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Cuts.Taskd7633dd858178f9bdbc49612。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

/-
Five-power theorem and proof due to Andrew D. Droll and contributors. Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
Upstream notices https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
Adaptations here cover version 4.36.0, real progression endpoints, the character estimate from short intervals, and the six-to-five implication.
The short-interval result is due to the FrontierSqrtModulusArcBand contributors in CGandGameEngineLearner/goldbach-proofs.
Dirichlet GRH is provided by Levent Alpöge and Claude, with the formalization from grh-lean.
-/

section

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
lemma class_error_real {d : ℕ} (hi h s : ℕ) (z : ZMod d) :
    let W := clippedWindow hi h s
    let T := W.filter (fun n : ℕ => (n : ZMod d) = z)
    clippedClassError hi h s z =
      ((Progression.residueMass d W z - if IsUnit z then Progression.rowScale d * (T.card : ℝ)
        else 0 : ℝ) : ℂ) := by
  dsimp only
  let T := (clippedWindow hi h s).filter (fun n : ℕ => (n : ZMod d) = z)
  unfold clippedClassError
  rw [sum_sub_distrib, Complex.ofReal_sub]
  congr 1
  · simp only [Progression.residueMass, Complex.ofReal_sum, vM]
  · have hterm : ∀ n ∈ T, unitDensity d n = if IsUnit z then (d : ℂ) / d.totient else 0 := by
      intro n hn
      have hcop : n.Coprime d ↔ IsUnit z := by
        rw [← ZMod.isUnit_iff_coprime, (mem_filter.mp hn).2]
      simp only [unitDensity, hcop]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    split_ifs <;> simp [T, Progression.rowScale, mul_comm]

set_option maxHeartbeats 4000000 in
lemma unit_class_sq_le {X d h s : ℕ} [NeZero d] (hdX : d ≤ X) {z : ZMod d}
    (hz : IsUnit z) :
    ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
      2 * (Progression.residueError d (clippedWindow (Y X) h s) (clippedWindow (Y X) h s).card z) ^ 2 +
        18 * L X ^ 2 := by
  let lo := min (Y X) (s - h)
  let hi := min (Y X) s
  let W := clippedWindow (Y X) h s
  let T := W.filter (fun n : ℕ => (n : ZMod d) = z)
  let err := Progression.residueError d W W.card z
  let correction := (W.card : ℝ) / d.totient - Progression.rowScale d * (T.card : ℝ)
  have hlo : lo ≤ hi := min_le_min le_rfl (Nat.sub_le _ _)
  have hT : T = (Ioc lo hi).filter (fun n => n ≡ z.val [MOD d]) := by
    ext n
    change n ∈ (Ioc lo hi).filter (fun n : ℕ => (n : ZMod d) = z) ↔ _
    simp only [mem_filter, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have hcount : |(T.card : ℝ) - ((hi : ℝ) - lo) / d| ≤ 1 := by
    rw [hT]
    exact ModelCount.card_modEq_Ioc_sub_abs_le lo hi d z.val (NeZero.pos d) hlo
  have hscale : Progression.rowScale d ≤ 3 * L X := by
    refine (Progression.rowScale_le d (NeZero.pos d)).trans ?_
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d : ℝ))
      (show (d : ℝ) ≤ 2 * x X by unfold x; exact_mod_cast (show d ≤ 2 * X by omega))
    unfold L
    linarith only [hlog]
  have hlength : (W.card : ℝ) = (hi : ℝ) - lo := by
    change ((Ioc lo hi).card : ℝ) = _
    rw [Nat.card_Ioc, Nat.cast_sub hlo]
  have hcorrection : |correction| ≤ 3 * L X := by
    have hrewrite : correction = -Progression.rowScale d * ((T.card : ℝ) - ((hi : ℝ) - lo) / d) := by
      have hd₀ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have hφ : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      dsimp only [correction]
      rw [hlength, Progression.rowScale]
      field_simp
      ring
    rw [hrewrite, abs_mul, abs_neg, abs_of_nonneg (Progression.rowScale_nonneg d)]
    exact (mul_le_of_le_one_right (Progression.rowScale_nonneg d) hcount).trans hscale
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcorrection 2
  rw [sq_abs] at hsq
  calc
    _ = (err + correction) ^ 2 := by
      rw [class_error_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [err, correction, Progression.residueError]
      simp only [if_pos hz]
      ring
    _ ≤ 2 * (err ^ 2 + correction ^ 2) := by nlinarith only [sq_nonneg (err - correction)]
    _ ≤ 2 * err ^ 2 + 18 * L X ^ 2 := by nlinarith only [hsq]

set_option maxHeartbeats 4000000 in
lemma nonunit_sq_le {X d h s : ℕ} [NeZero d] (hX : 3 ≤ X) (hdX : d ≤ X) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
      ‖clippedClassError (Y X) h s z‖ ^ 2 ≤ 4 * L X ^ 4 := by
  let W := clippedWindow (Y X) h s
  let N := (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z)
  have hsum : (∑ z ∈ N, Progression.residueMass d W z) =
      ∑ n ∈ W.filter (fun n => ¬ n.Coprime d), ArithmeticFunction.vonMangoldt n := by
    unfold Progression.residueMass
    rw [sum_fiberwise_eq_sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp [N, ZMod.isUnit_iff_coprime]
  have hmass : ∑ z ∈ N, Progression.residueMass d W z ≤ 2 * L X ^ 2 := by
    have hsub : W.filter (fun n => ¬ n.Coprime d) ⊆ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d) := by
      intro n hn
      obtain ⟨hnW, hnc⟩ := mem_filter.mp hn
      have hmem : min (Y X) (s - h) < n ∧ n ≤ min (Y X) s := mem_Ioc.mp hnW
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hmem.2.trans (min_le_left _ _)⟩, hnc⟩
    have hlogd : Real.log (d : ℝ) ≤ L X := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d : ℝ))
        (show (d : ℝ) ≤ 2 * x X by unfold x; exact_mod_cast (show d ≤ 2 * X by omega))
      unfold L
      linarith only [hlog]
    have hY : 0 < Y X := by unfold Y; omega
    have hlogY : (Nat.log 2 (Y X) : ℝ) ≤ 2 * L X := by
      have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hnat := natLog_two_mul_log_two_le (Y X) hY
      rw [PowerSavingGap.cast_Y] at hnat
      have hhalf := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 (Y X)))
      unfold L
      linarith only [hnat, hhalf]
    rw [hsum]
    calc
      _ ≤ ∑ n ∈ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d), ArithmeticFunction.vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ (Nat.log 2 (Y X) : ℝ) * Real.log (d : ℝ) := vonMangoldt_noncoprime_le d (Y X) (NeZero.pos d)
      _ ≤ (2 * L X) * L X := mul_le_mul hlogY hlogd (Real.log_natCast_nonneg _)
        (by linarith only [PowerSavingGap.one_le_L X])
      _ = _ := by ring
  have hnonneg (z : ZMod d) : 0 ≤ Progression.residueMass d W z :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  change ∑ z ∈ N, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤ _
  calc
    _ = ∑ z ∈ N, (Progression.residueMass d W z) ^ 2 := by
      refine sum_congr rfl fun z hz => ?_
      have hz' := (mem_filter.mp hz).2
      rw [class_error_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, if_neg hz', sub_zero]
    _ ≤ (∑ z ∈ N, Progression.residueMass d W z) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun z _ => hnonneg z
    _ ≤ (2 * L X ^ 2) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun z _ => hnonneg z) hmass 2
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma classes_le_unit {X d h s : ℕ} [NeZero d] (hX : 3 ≤ X) (hdX : d ≤ X) :
    ∑ z : ZMod d, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
      2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (Progression.residueError d (clippedWindow (Y X) h s) (clippedWindow (Y X) h s).card z) ^ 2) +
        22 * (d : ℝ) * L X ^ 4 := by
  let U := (univ : Finset (ZMod d)).filter IsUnit
  let W := clippedWindow (Y X) h s
  let E (z : ZMod d) := (Progression.residueError d W W.card z) ^ 2
  have hcard : (U.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr
    ((card_filter_le _ _).trans_eq (by rw [card_univ, ZMod.card]))
  have hunit : ∑ z ∈ U, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
      2 * (∑ z ∈ U, E z) + 18 * (d : ℝ) * L X ^ 2 := by
    calc
      _ ≤ ∑ z ∈ U, (2 * E z + 18 * L X ^ 2) := sum_le_sum fun _ hz =>
        unit_class_sq_le hdX (mem_filter.mp hz).2
      _ = 2 * (∑ z ∈ U, E z) + (U.card : ℝ) * (18 * L X ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 18 * L X ^ 2)
        linarith only [h]
  have hL : L X ^ 2 ≤ L X ^ 4 := pow_le_pow_right₀ (PowerSavingGap.one_le_L X) (by norm_num)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (NeZero.pos d)
  have hcost₁ := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 18 * (d : ℝ))
  have hcost₂ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 4 * L X ^ 4)
  rw [← sum_filter_add_sum_filter_not (univ : Finset (ZMod d)) IsUnit]
  exact (add_le_add hunit (nonunit_sq_le hX hdX)).trans (by linarith only [hcost₁, hcost₂])

set_option maxHeartbeats 4000000 in
lemma clipped_variance_bound (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d h : ℕ) [NeZero d], 3 ≤ X → d ≤ h → 1 ≤ h → h ≤ X →
      ∑ s ∈ range (h + Y X), ∑ z : ZMod d, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
        C * x X * h * L X ^ 4 := by
  obtain ⟨C, hC, hchar⟩ := clipped_character_bound H
  refine ⟨2 * C + 66, by positivity, ?_⟩
  intro X d h _ hX hd hh₁ hhX
  let U := (univ : Finset (ZMod d)).filter IsUnit
  let W (s : ℕ) := clippedWindow (Y X) h s
  let E (s : ℕ) := ∑ z ∈ U, (Progression.residueError d (W s) (W s).card z) ^ 2
  have hunit : (∑ s ∈ range (h + Y X), E s) ≤ C * x X * h * L X ^ 4 := by
    have htot : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    have hcharacterCard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    let energy (χ : DirichletCharacter ℂ d) (s : ℕ) : ℝ :=
      ‖(∑ n ∈ W s, vM n * χ (n : ZMod d)) -
        (if χ = 1 then ((W s).card : ℂ) else 0)‖ ^ 2
    have hparse (s : ℕ) :
        (d.totient : ℝ) * E s = ∑ χ : DirichletCharacter ℂ d, energy χ s := by
      dsimp only [E, U, energy]
      apply (Progression.residue_error_parseval (m := d) (W s) (W s).card).trans
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hχ : χ = 1
      · simp only [if_pos hχ]
      · simp only [if_neg hχ]
    have heach (χ : DirichletCharacter ℂ d) :
        (∑ s ∈ range (h + Y X), energy χ s) ≤ C * x X * h * L X ^ 4 :=
      hchar X d h χ hX hd hh₁ hhX
    have hall : (∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (h + Y X), energy χ s) ≤
        ∑ _χ : DirichletCharacter ℂ d, C * x X * h * L X ^ 4 :=
      Finset.sum_le_sum (fun χ _ => heach χ)
    apply le_of_mul_le_mul_left _ htot
    calc
      (d.totient : ℝ) * (∑ s ∈ range (h + Y X), E s) =
          ∑ s ∈ range (h + Y X), ∑ χ : DirichletCharacter ℂ d, energy χ s := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => hparse s
      _ = ∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (h + Y X), energy χ s :=
        Finset.sum_comm
      _ ≤ ∑ _χ : DirichletCharacter ℂ d, C * x X * h * L X ^ 4 := hall
      _ = _ := by rw [sum_const, card_univ, hcharacterCard, nsmul_eq_mul]
  have hstarts : ((h + Y X : ℕ) : ℝ) ≤ 3 * x X := by
    have hy : Y X = 2 * X := rfl
    unfold x
    exact_mod_cast (show h + Y X ≤ 3 * X by omega)
  have hcost : ((h + Y X : ℕ) : ℝ) * (22 * (d : ℝ) * L X ^ 4) ≤ 66 * x X * h * L X ^ 4 := by
    have hdr : (d : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hd
    calc
      _ ≤ (3 * x X) * (22 * (h : ℝ) * L X ^ 4) := by
        gcongr
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg X)
      _ = _ := by ring
  calc
    _ ≤ ∑ s ∈ range (h + Y X), (2 * E s + 22 * (d : ℝ) * L X ^ 4) :=
      sum_le_sum fun _ _ => classes_le_unit hX (hd.trans hhX)
    _ = 2 * (∑ s ∈ range (h + Y X), E s) + ((h + Y X : ℕ) : ℝ) * (22 * (d : ℝ) * L X ^ 4) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have hunit' := mul_le_mul_of_nonneg_left hunit (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hunit', hcost]

end
end Goldbach.PowerSavingRankRange

end

section

namespace Goldbach
open Finset PowerSavingRankRange
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem ps_step_window_of : ps_step_window := by
  intro H
  obtain ⟨C, hC, hvariance⟩ := clipped_variance_bound H
  refine ⟨C, hC, ?_⟩
  intro X d length hX hd hlength hspan
  let : NeZero d := ⟨by omega⟩
  have hspan₁ : 1 ≤ d * length := Nat.mul_pos hd hlength
  have hdspan : d ≤ d * length := by simpa using Nat.mul_le_mul_left d hlength
  apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) from Nat.cast_pos.mpr hd)
  calc
    _ ≤ ∑ s ∈ range (d * length + Y X), ∑ z : ZMod d,
        ‖clippedClassError (Y X) (d * length) s z‖ ^ 2 := step_grid_le_clipped_variance hspan
    _ ≤ C * x X * (d * length : ℕ) * L X ^ 4 := hvariance X d _ hX hdspan hspan₁ hspan
    _ = _ := by push_cast; ring

end Goldbach

end

section

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
lemma rankWindowLength_bounds {X d : ℕ} (hX : 0 < X) (hd : 0 < d) (hdX : d ≤ X) (t : ℝ) :
    let z := max t ((d : ℝ) / x X)
    let length := rankWindowLength X d t
    1 ≤ length ∧ d * length ≤ X ∧ 1 ≤ 16 * z * (length : ℝ) ∧
      (1 < length → (length : ℝ) * t ≤ 1 / 8) := by
  dsimp only
  let z := max t ((d : ℝ) / x X)
  let q := 1 / (8 * z)
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hz : 0 < z := (div_pos hdr hx).trans_le (le_max_right _ _)
  have hden : 0 < 8 * z := by positivity
  have hq : 0 ≤ q := (one_div_pos.mpr hden).le
  change 1 ≤ max 1 ⌊q⌋₊ ∧ d * max 1 ⌊q⌋₊ ≤ X ∧ 1 ≤ 16 * z * (max 1 ⌊q⌋₊ : ℕ) ∧
    (1 < max 1 ⌊q⌋₊ → (max 1 ⌊q⌋₊ : ℕ) * t ≤ 1 / 8)
  by_cases hlarge : 2 ≤ q
  · have hf : 2 ≤ ⌊q⌋₊ := (Nat.le_floor_iff hq).mpr (by simpa using hlarge)
    rw [max_eq_right (show 1 ≤ ⌊q⌋₊ by omega)]
    have hcap : (⌊q⌋₊ : ℝ) * z ≤ 1 / 8 := by
      have h := (le_div_iff₀ hden).mp (Nat.floor_le hq)
      linarith only [h]
    have hmul : d * ⌊q⌋₊ ≤ X := by
      have h := mul_le_mul_of_nonneg_left (show (d : ℝ) / x X ≤ z from le_max_right _ _)
        (Nat.cast_nonneg ⌊q⌋₊)
      have hdiv : (⌊q⌋₊ : ℝ) * (d : ℝ) / x X ≤ 1 := by
        rw [mul_div_assoc]
        exact h.trans (hcap.trans (by norm_num))
      have hprod := (div_le_iff₀ hx).mp hdiv
      simpa only [one_mul, x, mul_comm (⌊q⌋₊ : ℝ) (d : ℝ), ← Nat.cast_mul, Nat.cast_le] using hprod
    have hhalf : q ≤ 2 * (⌊q⌋₊ : ℝ) := by
      have hf' := Nat.lt_floor_add_one q
      linarith only [hlarge, hf']
    have hscale := (div_le_iff₀ hden).mp hhalf
    refine ⟨by omega, hmul, by linarith only [hscale], fun _ => ?_⟩
    exact (mul_le_mul_of_nonneg_left (show t ≤ z from le_max_left _ _) (Nat.cast_nonneg _)).trans hcap
  · have hf : ⌊q⌋₊ < 2 := by
      have h : (⌊q⌋₊ : ℝ) < 2 := (Nat.floor_le hq).trans_lt (lt_of_not_ge hlarge)
      exact_mod_cast h
    rw [max_eq_left (show ⌊q⌋₊ ≤ 1 by omega)]
    have hscale := (div_lt_iff₀ hden).mp (lt_of_not_ge hlarge)
    refine ⟨le_rfl, by simpa using hdX, ?_, by omega⟩
    push_cast
    linarith only [hscale]

set_option maxHeartbeats 4000000 in
lemma negativeBlock_norm_lower (length : ℕ) (y : ℝ)
    (hwidth : length = 1 ∨ (length : ℝ) * torusDist y ≤ 1 / 8) :
    (length : ℝ) / 2 ≤ ‖negativeBlock length y‖ := by
  rcases hwidth with rfl | hy
  · have he : e 0 = 1 := (Fourier.e_eq_one_iff 0).mpr ⟨0, by simp⟩
    norm_num [negativeBlock, range_one, he]
  let z : ℝ := y - (round y : ℝ)
  have hphase (j : ℕ) : e (-(j : ℝ) * y) = e (-(j : ℝ) * z) := by
    let m : ℤ := -(j : ℤ) * round y
    have he : e (m : ℝ) = 1 := (Fourier.e_eq_one_iff _).mpr ⟨m, rfl⟩
    have hshift : -(j : ℝ) * y = -(j : ℝ) * z + (m : ℝ) := by
      dsimp [z, m]
      push_cast
      ring
    rw [hshift, Fourier.e_add, he, mul_one]
  have hre (j : ℕ) (hj : j ∈ range length) : 1 / 2 ≤ (e (-(j : ℝ) * y)).re := by
    have hjr : (j : ℝ) ≤ length := Nat.cast_le.mpr (mem_range.mp hj).le
    have hz : (j : ℝ) * |z| ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hjr (abs_nonneg z)).trans hy
    have hangle : |2 * Real.pi * (-(j : ℝ) * z)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg j)]
      have h := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * Real.pi)
      linarith only [h, Real.pi_pos]
    rw [hphase, ModelMajor.e_eq_exp_I_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      ← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) hangle
  calc
    _ = ∑ _j ∈ range length, (1 / 2 : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ j ∈ range length, (e (-(j : ℝ) * y)).re := sum_le_sum hre
    _ = (negativeBlock length y).re := by
      change (∑ j ∈ range length, Complex.reCLM (e (-(j : ℝ) * y))) =
        Complex.reCLM (∑ j ∈ range length, e (-(j : ℝ) * y))
      rw [map_sum]
    _ ≤ _ := Complex.re_le_norm _

end
end Goldbach.PowerSavingRankRange

end

end RoughShiftExceptionalLibrary
