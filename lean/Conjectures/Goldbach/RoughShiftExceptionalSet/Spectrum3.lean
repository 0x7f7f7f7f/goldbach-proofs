import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Spectrum2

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
Source Goldbach.GeneralRows (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.GeneralTargets

open Finset
open scoped Classical

lemma rows_x_pos_of_three {X : ℕ} (hX : 3 ≤ X) : 0 < x X :=
  Nat.cast_pos.mpr (by omega)

lemma grid_no_wrap {X M N : ℕ} (hX : 3 ≤ X) (hprod : M * N ≤ Y X) :
    D X + 4 * (M : ℤ) * (N : ℤ) < (P X : ℤ) := by
  have hMN : (M : ℤ) * (N : ℤ) ≤ 2 * (X : ℤ) := by
    unfold Y at hprod
    exact_mod_cast hprod
  have hX₁ : (1 : ℤ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold D Y P
  push_cast
  nlinarith only [hMN, hX₁, mul_nonneg (Int.natCast_nonneg X) (sub_nonneg.mpr hX₁)]

theorem piece_bad_mass {X : ℕ} {A : Finset ℕ} {T : Piece} {E : Finset ℕ}
    {p : PSExponents} (hX : 3 ≤ X) (hA : GTargets X A p) (hT : Admissible X A T p)
    (hE : E ⊆ Spec X A p) (hrow : ∀ k ∈ E, pieceRow X A T k ≤ W_T X A T p) :
    gridMean (P X) E T.val ≤ 8 * x X ^ (1 + 8 * ξ p) * v X p := by
  obtain ⟨hM, hN, hprod, _, _, hcoeff, hmodes⟩ := hT
  have hx := rows_x_pos_of_three hX
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le (target_card_lower hA)
  have hAne : (Aℤ A).Nonempty := by
    apply card_pos.mp
    simpa only [Aℤ, card_map] using (Nat.cast_pos.mp hm)
  have hgrid : E ⊆ range (P X) := fun _ hk => (mem_filter.mp (hE hk)).1
  have hspec : ∀ k ∈ E, η X p * ((Aℤ A).card : ℝ) ≤ ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k hk
    simpa only [Aℤ, card_map, m] using (mem_filter.mp (hE hk)).2
  have hprod' : (T.M : ℝ) * (T.N : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  have hcoefloss : Bcoef X p ^ 4 / η X p ^ 2 = x X ^ (6 * ξ p) := by
    unfold Bcoef η
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_sub hx]
    congr 1
    norm_num
    ring
  let Z (h : ℕ) (α : ℝ) := bilinSum (T.a h) (T.b h) T.M T.N α
  let bound : ℝ := 8 * x X ^ (1 + 6 * ξ p) * v X p
  have hmode (h : ℕ) : gridMean (P X) E (Z h) ≤ bound := by
    have hs := weighted_schur (Aℤ A) (D X) (P X) T.M T.N
      (targets_support_nonneg hA) (grid_no_wrap hX hprod) hM hN E hgrid
      (η X p) (W_T X A T p) hη (by unfold W_T; positivity) hAne hspec hrow
      (T.a h) (T.b h) (Bcoef X p) (Bcoef X p) (fun i => (hcoeff h i).1) (fun i => (hcoeff h i).2)
    calc
      _ ≤ (4 * (T.M : ℝ) * Bcoef X p ^ 2 * Bcoef X p ^ 2 * (P X : ℝ) * W_T X A T p /
          (η X p * m A) ^ 2) / (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Aℤ, card_map, m, Z, gridPoint] using hs
      _ = 4 * ((T.M : ℝ) * (T.N : ℝ)) * v X p * (Bcoef X p ^ 4 / η X p ^ 2) := by
        rw [W_T]
        field_simp [hP.ne', hη.ne', hm.ne']
      _ ≤ 4 * (2 * x X) * v X p * (Bcoef X p ^ 4 / η X p ^ 2) := by
        gcongr
      _ = bound := by
        dsimp only [bound]
        rw [hcoefloss, Real.rpow_add hx 1 (6 * ξ p), Real.rpow_one]
        ring
  have hw (h : ℕ) (hh : h ∈ range (U_N T.N)) : 0 ≤ modeWeight T.N h := by
    have hupper : (h : ℝ) ≤ (U_N T.N : ℝ) := Nat.cast_le.mpr (mem_range.mp hh).le
    unfold modeWeight
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one
      (le_min (Nat.cast_nonneg h) (sub_nonneg.mpr hupper)))
  have hbound : 0 ≤ bound :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _)) hv.le
  calc
    _ ≤ (∑ h ∈ range (U_N T.N), modeWeight T.N h) ^ 2 * bound :=
      Rows.gridMean_weighted_sum_le (P X) E (range (U_N T.N)) _ Z bound hw (fun h _ => hmode h)
    _ ≤ Bcoef X p ^ 2 * bound :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hmodes 2) hbound
    _ = _ := by
      dsimp only [Bcoef, bound]
      rw [← Real.rpow_mul_natCast hx.le]
      calc
        _ = 8 * (x X ^ (1 + 6 * ξ p) * x X ^ (ξ p * 2)) * v X p := by push_cast; ring
        _ = _ := by
          rw [← Real.rpow_add hx, show 1 + 6 * ξ p + ξ p * 2 = 1 + 8 * ξ p by ring]

lemma low_piece_family_bound {X : ℕ} {p : PSExponents} (hx : 0 < x X)
    (hlarge : 2048 ≤ x X ^ (10 * ξ p - coefficientSaving p)) :
    (x X ^ ξ p) ^ 2 * (8 * x X ^ (1 + 8 * ξ p) * v X p) ≤ gapSize X p / 256 := by
  calc
    _ = 8 * ((x X ^ (ξ p * 2) * x X ^ (1 + 8 * ξ p)) * x X ^ (-20 * ξ p)) := by
      rw [v, ← Real.rpow_mul_natCast hx.le]
      push_cast
      ring
    _ = 8 * x X ^ (1 - 10 * ξ p) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      rw [show ξ p * 2 + (1 + 8 * ξ p) + -20 * ξ p = 1 - 10 * ξ p by ring]
    _ ≤ _ := mass_budget p hx (C := 8) (K := 256) (loss := 10 * ξ p) (by norm_num)
      (by simpa only [show (8 : ℝ) * 256 = 2048 by norm_num] using hlarge)

theorem good_piece (hbox : BoxPackage) (harcs : ps_arc_bounds) : GoodPiece := by
  intro H p
  obtain ⟨X₁, hX₁, hpackage⟩ := hbox p
  obtain ⟨X₂, _, harc⟩ := harcs H p
  have hmargin : 0 < 10 * ξ p - coefficientSaving p := by
    unfold coefficientSaving
    linarith only [PowerSavingShell.xi_pos p]
  obtain ⟨X₃, _, hlarge⟩ := ps_log_budget_of 2048 _ 0 hmargin
  refine ⟨max X₁ (max X₂ X₃), hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A E hA hShell hE hmass
  simp only [max_le_iff] at hX
  obtain ⟨hX₁', hX₂', hX₃'⟩ := hX
  have hX3 : 3 ≤ X := hX₁.trans hX₁'
  have hx := rows_x_pos_of_three hX3
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  obtain ⟨l, T, hl, hT, hres⟩ := hpackage X hX₁' A (target_card_lower hA) hShell
  let G := (univ : Finset (Fin l)).biUnion fun i => 𝒢_T X A (T i) E p
  let bad := E \ G
  have hG : G ⊆ E := biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  have hbadShell : bad ⊆ ℋ X A p := sdiff_subset.trans hE
  have hbadSpec : bad ⊆ Spec X A p := hbadShell.trans (filter_subset _ _)
  have hbadRows (i : Fin l) : ∀ k ∈ bad, pieceRow X A (T i) k ≤ W_T X A (T i) p := by
    intro k hk
    obtain ⟨hkE, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge (fun hkrow => hkG (mem_biUnion.mpr
      ⟨i, mem_univ i, mem_filter.mpr ⟨hkE, hkrow⟩⟩))
  have hresid : gridMean (P X) bad (residual X T) ≤ gapSize X p / 256 :=
    (Rows.gridMean_mono (P X) hbadShell (residual X T)).trans hres
  let pieces : ℝ → ℂ := fun α => ∑ i, (T i).val α
  let B : ℝ := 8 * x X ^ (1 + 8 * ξ p) * v X p
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
    (Real.rpow_nonneg hx.le _)
  have hpieces : gridMean (P X) bad pieces ≤ gapSize X p / 256 := by
    have hsum := Rows.gridMean_weighted_sum_le (P X) bad (univ : Finset (Fin l))
      (fun _ => 1) (fun i => (T i).val) B (fun _ _ => zero_le_one)
      (fun i _ => piece_bad_mass hX3 hA (hT i) hbadSpec (hbadRows i))
    have hweight : gridMean (P X) bad pieces ≤ (l : ℝ) ^ 2 * B := by simpa [pieces] using hsum
    calc
      _ ≤ (l : ℝ) ^ 2 * B := hweight
      _ ≤ (x X ^ ξ p) ^ 2 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) hl 2) hB
      _ ≤ _ := low_piece_family_bound hx (by simpa using hlarge X hX₃')
  have hFbad : gridMean (P X) bad (F X) ≤ gapSize X p / 64 := by
    have hdecomp : F X = fun α => residual X T α + pieces α := by
      funext α
      simp only [residual, pieces, sub_add_cancel]
    calc
      _ ≤ 2 * gridMean (P X) bad (residual X T) + 2 * gridMean (P X) bad pieces := by
        rw [hdecomp]
        exact Rows.gridMean_add_le _ _ _ _
      _ ≤ _ := by linarith only [hresid, hpieces]
  have hF (k : ℕ) : ‖F X (α_k X k)‖ ^ 2 ≤ x X ^ (3 / 2 + 2 * ξ p) := by
    have hu := (harc X hX₂' (α_k X k) (chosenArc X k).val
      ((chosenArc X k).property hX3)).2.2.2.1
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  by_contra hno
  have hcard (i : Fin l) : ((𝒢_T X A (T i) E p).card : ℝ) ≤ goodCount X p :=
    le_of_not_ge (fun hi => hno ⟨T i, hT i, hi⟩)
  have hgc : 0 ≤ goodCount X p :=
    div_nonneg (mul_nonneg hP.le (Real.rpow_nonneg hx.le _)) (by norm_num)
  have hGcard : (G.card : ℝ) ≤ x X ^ ξ p * goodCount X p := by
    calc
      _ ≤ ∑ i : Fin l, ((𝒢_T X A (T i) E p).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := fun i : Fin l => 𝒢_T X A (T i) E p))
      _ ≤ ∑ _ : Fin l, goodCount X p := sum_le_sum fun i _ => hcard i
      _ = (l : ℝ) * goodCount X p := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hgc
  have hGmass : gridMean (P X) G (F X) ≤ gapSize X p / 16 := by
    calc
      _ ≤ (G.card : ℝ) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        gridMean_le_card_mul fun k _ => hF k
      _ ≤ (x X ^ ξ p * goodCount X p) / P X * x X ^ (3 / 2 + 2 * ξ p) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGcard hP.le) (by positivity)
      _ = _ := by
        unfold goodCount gapSize
        calc
          _ = ((x X ^ ξ p * x X ^ (-1 / 2 - 3 * ξ p - coefficientSaving p)) *
              x X ^ (3 / 2 + 2 * ξ p)) / 16 := by field_simp [hP.ne']
          _ = _ := by
            rw [← Real.rpow_add hx, ← Real.rpow_add hx]
            congr 2
            ring
  have hsplit := Rows.gridMean_sdiff_add (P X) hG (F X)
  change gridMean (P X) bad (F X) + gridMean (P X) G (F X) = gridMean (P X) E (F X) at hsplit
  linarith only [hsplit, hmass, hFbad, hGmass, gapSize_pos hx p]

end Goldbach.GeneralTargets

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.GeneralCoefficient (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace GeneralTargets

lemma witnessCount_natAbs (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) :
    witnessCount modulus Θ (h.natAbs : ℤ) width = witnessCount modulus Θ h width := by
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · simp only [witnessCount, abs_of_neg hh, Int.cast_neg, neg_mul, PowerSavingRankRange.torusDist_neg]

lemma rank_scales {X : ℕ} (hx : 0 < x X) (p : PSExponents) :
    Λ X p = 2 * x X ^ (21 * ξ p) ∧ ω X p = x X ^ (-21 * ξ p) / 4 := by
  constructor
  · rw [Λ, Dv, v, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  · rw [ω, Dv, v, div_mul_eq_div_div_swap, ← Real.rpow_sub hx]
    congr 2
    ring

lemma rank_gap (p : PSExponents) : 0 < r p - (2 * δ p + 46 * ξ p + coefficientSaving p) := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold coefficientSaving r u a c δ ξ s
  linarith only [hm, p.s_pos]

lemma rank_length_bound {X N : ℕ} (p : PSExponents) (hx : 0 < x X) (hN : 0 < (N : ℝ))
    {C count : ℝ} (hC : 0 < C) (hlog : L X ^ 4 ≤ x X ^ ξ p)
    (hlower : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p - coefficientSaving p) / 64 ≤ count)
    (hupper : count ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2) :
    (N : ℝ) ≤ 128 * C * x X ^ (2 * δ p + 46 * ξ p + coefficientSaving p) := by
  have hΛ := (rank_scales hx p).1
  have hV : V X p ^ 2 = x X ^ (3 / 2 - 2 * δ p) := by
    rw [V, ← Real.rpow_mul_natCast hx.le]
    congr 1
    unfold dStar w a c δ
    push_cast
    ring
  have hnum : x X * x X ^ ξ p * x X ^ (21 * ξ p) = x X ^ (1 + 22 * ξ p) := calc
    _ = x X ^ (1 : ℝ) * x X ^ ξ p * x X ^ (21 * ξ p) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hratio : x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2 =
      x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) := by
    rw [hV, hnum, ← Real.rpow_sub hx]
    congr 1
    ring
  have hb : count ≤ (2 * C) * (P X : ℝ) * x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) / (N : ℝ) := calc
    _ ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2 := hupper
    _ ≤ C * (P X : ℝ) * x X * x X ^ ξ p * (2 * x X ^ (21 * ξ p) / (N : ℝ)) / V X p ^ 2 := by
      rw [fineWidth, hΛ]
      gcongr
    _ = (2 * C) * (P X : ℝ) * (x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2) / (N : ℝ) := by ring
    _ = _ := by rw [hratio]
  have hsplit : x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) =
      x X ^ (-1 / 2 - 24 * ξ p - coefficientSaving p) * x X ^ (2 * δ p + 46 * ξ p + coefficientSaving p) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hcompare := (le_div_iff₀ hN).mp (hlower.trans hb)
  rw [hsplit] at hcompare
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  apply le_of_mul_le_mul_right _ (show 0 < (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p - coefficientSaving p) / 64 by positivity)
  convert hcompare using 1 <;> ring

theorem rank_no_targets (H : DirichletLZerosOnLine) (p : PSExponents) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ,
      GTargets X A p → ¬ CoeffGap X A (gapSize X p) := by
  have hPackage := box_package ps_log_budget_of ps_divisor_budget_of ps_interval_geom_of
    ps_hb_boxes_of (ps_box_discard_of ps_log_budget_of ps_divisor_budget_of ps_interval_geom_of)
  have hGood := good_piece hPackage (ps_arc_bounds_of ps_log_budget_of ps_model_weights_of)
  obtain ⟨Xs, hXs, hshell⟩ := shell_mass ps_log_budget_of ps_model_weights_of H p
  obtain ⟨Xh, _, hhigh⟩ := high_shell p
  obtain ⟨Xg, _, hgood⟩ := hGood H p
  obtain ⟨Xq, _, hcommon⟩ := common_quotients ps_divisor_budget_of p
  obtain ⟨C, hC, hoccupancy⟩ := rank_occupancy H
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 1 (ξ p) 4 (PowerSavingShell.xi_pos p)
  obtain ⟨Xp, _, hpower⟩ := PowerSavingProgressions.eventually_rpow_gt (128 * C) _ (by positivity) (rank_gap p)
  let X₁ := max Xs (max Xh (max Xg (max Xq (max Xl Xp))))
  refine ⟨X₁, hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hgap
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
  obtain ⟨hΛ, hω⟩ := rank_scales hx p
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
      rw [← witnessCount_natAbs (P X) Θ h width]
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hΘE))
  have hsmall := hoccupancy X p E d width (by omega) (hEs.trans (shell_subset_grid X A p))
    hd hdX (fun k hk => hlargeStep k hk d hd hdX)
  rw [max_eq_left hdwidth] at hsmall
  have hlogs : L X ^ 4 ≤ x X ^ ξ p := by simpa using hlog X (by omega)
  have hlength := rank_length_bound p hx hNr hC hlogs hbig hsmall
  have hlarge : 128 * C * x X ^ (2 * δ p + 46 * ξ p + coefficientSaving p) < x X ^ r p := calc
    _ < x X ^ (r p - (2 * δ p + 46 * ξ p + coefficientSaving p)) * x X ^ (2 * δ p + 46 * ξ p + coefficientSaving p) :=
      mul_lt_mul_of_pos_right (hpower X (by omega)) (Real.rpow_pos_of_pos hx _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  exact (not_lt_of_ge (hT.2.2.2.1.trans hlength)) hlarge

lemma card_lt_ceil_of_side {X : ℕ} {p : PSExponents} {B : Finset ℕ}
    (hNone : ∀ A : Finset ℕ, GTargets X A p → ¬ CoeffGap X A (gapSize X p))
    (hB : B ⊆ Icc X (2 * X)) (hSide : CoeffGap X B (gapSize X p)) :
    B.card < ⌈x X ^ a p⌉₊ := by
  by_contra! hge
  obtain ⟨A, hAB, hcard⟩ := exists_subset_card_eq hge
  apply hNone A ⟨fun _ hn => mem_Icc.mp (hB (hAB hn)), hcard⟩
  exact hSide.imp (fun h n hn => h n (hAB hn)) (fun h n hn => h n (hAB hn))

theorem coefficient_bound (H : DirichletLZerosOnLine) (p : PSExponents) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n =>
        gapSize X p ≤ |(addCount (f X) (f X) (Y X) n).re|).card : ℝ) ≤ C * (X : ℝ) ^ a p := by
  obtain ⟨X₁, _, hnone⟩ := rank_no_targets H p
  apply dyadic_bound_of_eventually (C := 2) (X₁ := X₁) (fun _ => filter_subset _ _)
    (by unfold a c; linarith only [p.c_lt]) (by norm_num)
  intro X _ hX
  let U := (Icc X (2 * X)).filter fun n => gapSize X p ≤ (addCount (f X) (f X) (Y X) n).re
  let D := (Icc X (2 * X)).filter fun n => (addCount (f X) (f X) (Y X) n).re ≤ -gapSize X p
  have hU : (U.card : ℝ) < x X ^ a p := Nat.lt_ceil.mp
    (card_lt_ceil_of_side (hnone X hX) (filter_subset _ _)
      (Or.inl fun _ hn => (mem_filter.mp hn).2))
  have hD : (D.card : ℝ) < x X ^ a p := Nat.lt_ceil.mp
    (card_lt_ceil_of_side (hnone X hX) (filter_subset _ _)
      (Or.inr fun _ hn => (mem_filter.mp hn).2))
  have hsub : ((Icc X (2 * X)).filter fun n =>
      gapSize X p ≤ |(addCount (f X) (f X) (Y X) n).re|) ⊆ U ∪ D := by
    intro n hn
    obtain ⟨hrange, hlarge⟩ := mem_filter.mp hn
    by_cases hsign : 0 ≤ (addCount (f X) (f X) (Y X) n).re
    · rw [abs_of_nonneg hsign] at hlarge
      exact mem_union_left _ (mem_filter.mpr ⟨hrange, hlarge⟩)
    · rw [abs_of_neg (lt_of_not_ge hsign)] at hlarge
      exact mem_union_right _ (mem_filter.mpr ⟨hrange, by linarith only [hlarge]⟩)
  calc
    _ ≤ (U.card : ℝ) + (D.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le U D)
    _ ≤ _ := by change _ ≤ 2 * x X ^ a p; linarith only [hU, hD]

def exponentsFor (θ : ℝ) (hθ : 1 / 3 < θ) : PSExponents where
  c := 1 / 2 - min θ (5 / 12)
  s := rankSlack (1 / 2 - min θ (5 / 12))
  c_pos := by linarith only [min_le_right θ (5 / 12)]
  c_lt := by linarith only [lt_min hθ (by norm_num : (1 / 3 : ℝ) < 5 / 12)]
  s_pos := by
    unfold rankSlack rangeGap
    linarith only [lt_min hθ (by norm_num : (1 / 3 : ℝ) < 5 / 12)]
  margin := by unfold rankSlack; linarith

lemma coefficientSaving_pos (p : PSExponents) : 0 < coefficientSaving p :=
  div_pos (PowerSavingShell.xi_pos p) (by norm_num)

theorem coefficient_third_at (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : 1 / 3 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n =>
        (X : ℝ) ^ (1 - coefficientSaving (exponentsFor θ hθ)) ≤
          |(addCount (f X) (f X) (Y X) n).re|).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  let p := exponentsFor θ hθ
  have ha : a p ≤ θ := by
    change 1 / 2 - (1 / 2 - min θ (5 / 12)) ≤ θ
    linarith only [min_le_left θ (5 / 12)]
  obtain ⟨C, hC, hbound⟩ := coefficient_bound H p
  refine ⟨C, hC, fun X hX => ?_⟩
  have hx : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  exact (hbound X hX).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ha) hC.le)

end GeneralTargets

theorem general_coefficient_third (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : 1 / 3 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n =>
        (X : ℝ) ^ (1 - δ) ≤ |(addCount (f X) (f X) (Y X) n).re|).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  let p := GeneralTargets.exponentsFor θ hθ
  exact ⟨GeneralTargets.coefficientSaving p, GeneralTargets.coefficientSaving_pos p,
    GeneralTargets.coefficient_third_at H θ hθ⟩

end
end Goldbach

end RoughShiftExceptionalLibrary
