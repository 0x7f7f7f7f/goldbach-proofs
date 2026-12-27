import Conjectures.Goldbach.RoughShiftExceptionalSet.Spectrum3

/-
本模块改写自 Andrew D. Droll 等的 Goldbach Frontier v0.2.0。
版权 2026 Goldbach Frontier 作者，按 Apache License 2.0 授权。
来源为研究台 f2c997a6 的适配版，保留的上游声明和许可证见
tools/rough_shift/NOTICE-Frontier.txt 及 tools/rough_shift/LICENSE-GOLDBACH.txt。
对 GeneralShell 的修改是把输入放宽到大谱上的能量和补集的平凡界之和。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets RoughShiftExceptionalLibrary.Goldbach.PowerSavingShell
open scoped Classical
noncomputable section



/-- 只依赖目标集的频谱量，下游可自由更换卷积的另一个因子。 -/
def spectrumCost (X : ℕ) (A : Finset ℕ) (p : PSExponents) : ℝ :=
  gridMean (P X) (Spec X A p) (F X) + η X p * gridMean (P X) (grid (P X)) (F X)

set_option maxHeartbeats 4000000 in
theorem shell_from_cost (hLog : ps_log_budget) (hWeights : ps_model_weights)
    (H : DirichletLZerosOnLine) (p : PSExponents) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, GTargets X A p →
      gapSize X p ≤ spectrumCost X A p →
      ShellBounds X A p ∧ gapSize X p / 4 ≤ gridMean (P X) (ℋ X A p) (F X) := by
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
  have hCount := RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.spec_card_le hA hxpos hm
  have hTest := hgap
  unfold spectrumCost at hTest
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
      _ ≤ x X ^ (1 - (p.s - 4 * ξ p)) := RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.low_arc_power hxpos hAcard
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

end
end ExceptionalSetResearch.RoughShift

/-
本模块改写自 Andrew D. Droll 等的 Goldbach Frontier v0.2.0。
版权 2026 Goldbach Frontier 作者，按 Apache License 2.0 授权。
来源为研究台 f2c997a6 的适配版，保留的上游声明和许可证见
tools/rough_shift/NOTICE-Frontier.txt 及 tools/rough_shift/LICENSE-GOLDBACH.txt。
对 GeneralCoefficient 的修改是在选择正负号以前截取秩论证，
推出任意合格目标集的大谱能量上界。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets
open scoped Classical
noncomputable section



set_option maxHeartbeats 4000000 in
theorem spectrum_cost_lt (H : DirichletLZerosOnLine) (p : PSExponents) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, GTargets X A p →
      spectrumCost X A p < gapSize X p := by
  have hPackage := box_package ps_log_budget_of ps_divisor_budget_of ps_interval_geom_of
    ps_hb_boxes_of (ps_box_discard_of ps_log_budget_of ps_divisor_budget_of ps_interval_geom_of)
  have hGood := good_piece hPackage (ps_arc_bounds_of ps_log_budget_of ps_model_weights_of)
  obtain ⟨Xs, hXs, hshell⟩ := shell_from_cost ps_log_budget_of ps_model_weights_of H p
  obtain ⟨Xh, _, hhigh⟩ := high_shell p
  obtain ⟨Xg, _, hgood⟩ := hGood H p
  obtain ⟨Xq, _, hcommon⟩ := common_quotients ps_divisor_budget_of p
  obtain ⟨C, hC, hoccupancy⟩ := rank_occupancy H
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 1 (ξ p) 4 (PowerSavingShell.xi_pos p)
  obtain ⟨Xp, _, hpower⟩ := PowerSavingProgressions.eventually_rpow_gt (128 * C) _ (by positivity) (RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.rank_gap p)
  let X₁ := max Xs (max Xh (max Xg (max Xq (max Xl Xp))))
  refine ⟨X₁, hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  by_contra! hgap
  dsimp only [X₁] at hX
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  let E := highShell X A p
  have hEs := highShell_subset_shell X A p
  obtain ⟨hShell, hmass⟩ := hshell X (by omega) A hA hgap
  obtain ⟨hE, hlargeStep⟩ := hhigh X (by omega) A (target_card_lower hA) hShell hmass
  obtain ⟨T, hT, hcount⟩ := hgood X (by omega) A E hA hShell hEs hE
  let Θ := 𝒢_T X A T E p
  have hΘE : Θ ⊆ E := filter_subset _ _
  have hR : 0 < (Θ.card : ℝ) :=
    (show 0 < goodCount X p by unfold goodCount P; positivity).trans_le hcount
  have hΘne : Θ.Nonempty := card_pos.mp (Nat.cast_pos.mp hR)
  have hrow : ∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k := fun _ hk => (mem_filter.mp hk).2
  obtain ⟨htriples, hquotient⟩ := hcommon X (by omega) A T Θ hA hT hΘne hrow
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le (target_card_lower hA)
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have htriplesne : (commonTriples X A T.N Θ p).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((show 0 < v X p * (m A) ^ 2 / 4 by positivity).trans_le htriples))
  obtain ⟨triple, htriple⟩ := htriplesne
  let h := tripleQuot triple
  obtain ⟨hh, hhN, hwitness⟩ := hquotient h (mem_image_of_mem _ htriple)
  let d := h.natAbs
  let width := fineWidth X T.N p
  have hd : 1 ≤ d := Int.natAbs_pos.mpr hh
  have hN : 1 ≤ T.N := hT.2.1
  have hNr : 0 < (T.N : ℝ) := Nat.cast_pos.mpr hN
  have hdN : d * T.N ≤ X := by
    have hcast : (d : ℤ) * (T.N : ℤ) ≤ (X : ℤ) := by simpa only [d, Int.natCast_natAbs] using hhN
    exact_mod_cast hcast
  have hdX : d ≤ X := (show d ≤ d * T.N by simpa using Nat.mul_le_mul_left d hN).trans hdN
  obtain ⟨hΛ, hω⟩ := RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.rank_scales hx p
  have hΛ₁ : 1 ≤ Λ X p := by
    rw [hΛ]
    have h := Real.one_le_rpow hx₁ (show 0 ≤ 21 * ξ p by linarith only [PowerSavingShell.xi_pos p])
    linarith only [h]
  have hdwidth : (d : ℝ) / x X ≤ width := by
    have hdN' : (d : ℝ) * (T.N : ℝ) ≤ x X := by unfold x; exact_mod_cast hdN
    have hratio : (d : ℝ) / x X ≤ 1 / (T.N : ℝ) :=
      (div_le_div_iff₀ hx hNr).mpr (by simpa only [one_mul] using hdN')
    exact hratio.trans (div_le_div_of_nonneg_right hΛ₁ hNr.le)
  have hbig : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p - coefficientSaving p) / 64 ≤
      (witnessCount (P X) E (d : ℤ) width : ℝ) := calc
    _ = ω X p * goodCount X p := by
      rw [hω, goodCount, show -1 / 2 - 24 * ξ p - coefficientSaving p = -21 * ξ p + (-1 / 2 - 3 * ξ p - coefficientSaving p) by ring,
        Real.rpow_add hx]
      ring
    _ ≤ ω X p * (Θ.card : ℝ) := mul_le_mul_of_nonneg_left hcount (by rw [hω]; positivity)
    _ ≤ (witnessCount (P X) Θ h width : ℝ) := hwitness
    _ ≤ _ := by
      rw [← RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.witnessCount_natAbs (P X) Θ h width]
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hΘE))
  have hsmall := hoccupancy X p E d width (by omega) (hEs.trans (shell_subset_grid X A p))
    hd hdX (fun k hk => hlargeStep k hk d hd hdX)
  rw [max_eq_left hdwidth] at hsmall
  have hlogs : L X ^ 4 ≤ x X ^ ξ p := by simpa using hlog X (by omega)
  have hlength := RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.rank_length_bound p hx hNr hC hlogs hbig hsmall
  have hlarge : 128 * C * x X ^ (2 * δ p + 46 * ξ p + coefficientSaving p) < x X ^ r p := calc
    _ < x X ^ (r p - (2 * δ p + 46 * ξ p + coefficientSaving p)) * x X ^ (2 * δ p + 46 * ξ p + coefficientSaving p) :=
      mul_lt_mul_of_pos_right (hpower X (by omega)) (Real.rpow_pos_of_pos hx _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  exact (not_lt_of_ge (hT.2.2.2.1.trans hlength)) hlarge

end
end ExceptionalSetResearch.RoughShift
