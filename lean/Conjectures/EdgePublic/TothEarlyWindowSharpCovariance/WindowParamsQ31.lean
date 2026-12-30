import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsPrep

/-!
# Existence of Uniform Q31 Window Parameter Specifications

Proves `exists_window_params_spec`: for every `d ≥ 3` there is `b_0 ≥ β₀_Q5 d + 1` such that
for every `M > b_0` there exist uniform constants `(C_p, c_lam_lo, N_p)` realizing
`WindowParamsSpec d l hd a M C_p c_lam_lo` for all `l ≥ N_p` and `a ∈ [b_0, M]`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseGeometry
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDirtyTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrapBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.ArcDiscrepancy
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31

section Helpers

private lemma wp_wsq_bounds {d l : ℕ} (_hd : 3 ≤ d) {a C_arc : ℝ} (ha0 : 0 ≤ a) (hCarc_pos : 0 < C_arc)
    (hr_le : r_param d l ≤ l + 3) (hkr : k_param d l ≤ (r_param d l) ^ d)
    (h3V : 3 / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ))
    (harc_z : ∀ z : X d l, avg d l a (arcDiscrep d l (r_param d l) z) ≤
      C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k_param d l : ℝ)) :
    let r := r_param d l
    let k := k_param d l
    let C_w : ℝ := 2 * (C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2)
    ((1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => ∑ j : Fin k,
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) ≤ C_w / (k : ℝ)) ∧
    ((1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => Real.sqrt (∑ j : Fin k,
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤ Real.sqrt C_w / Real.sqrt (k : ℝ)) := by
  intro r k C_w
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk16 : 16 ≤ k := k_param_ge_16 d l
  have hr4 : 4 ≤ r := r_param_ge_4 d l
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr_le hkr)
  have hwsq_bd : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => ∑ j : Fin k,
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) ≤ C_w / (k : ℝ) := by
    have hper_z : ∀ z : X d l,
        boxInjAvg d l r k (fun t =>
          avg d l a (fun σ => ∑ j : Fin k,
            (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) ≤ C_w / (k : ℝ) := by
      intro z
      have hswap : boxInjAvg d l r k (fun t =>
            avg d l a (fun σ => ∑ j : Fin k,
              (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) =
          avg d l a (fun σ =>
            boxInjAvg d l r k (fun t => ∑ j : Fin k,
              (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := by
        unfold boxInjAvg; rw [← avg_sum, ← avg_mul_const]
      rw [hswap]
      have h1 := avg_mono d l a ha0 _ _
        (fun σ => boxInjAvg_segWeight_sq_le (by omega) (by omega) hr_le hkr σ z)
      rw [avg_mul_const, avg_add, avg_add, avg_const, avg_const] at h1
      have hz := harc_z z
      have hring : C_w / (k : ℝ) =
          2 * (C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ) + 1 / (k : ℝ) + 1 / (k : ℝ)) := by
        dsimp only [C_w]; ring
      linarith
    calc (1 / (V d l : ℝ)) * ∑ z : X d l, _
        ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, (C_w / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper_z z) (by positivity)
      _ = C_w / (k : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hV_pos.ne', one_mul]
  refine ⟨hwsq_bd, ?_⟩
  have hjen_σ : ∀ (z : X d l) (t : BoxInj d l r k),
      (avg d l a (fun σ => Real.sqrt (∑ j : Fin k,
        (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ^ 2 ≤
      avg d l a (fun σ => ∑ j : Fin k,
        (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun z t => by
    have hcs := avg_cs_sq d l (t := a) ha0
      (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))
      (fun _ => 1)
    simp only [mul_one, one_pow, avg_const] at hcs
    have hsq_eq : (fun σ => (Real.sqrt (∑ j : Fin k,
        (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) ^ 2) =
        fun σ => ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2 := by
      funext σ; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rwa [hsq_eq] at hcs
  have hcs_fin : ∀ {α : Type} [Fintype α] (hcard : 0 < Fintype.card α) (f : α → ℝ),
      ((1 / (Fintype.card α : ℝ)) * ∑ x : α, f x) ^ 2 ≤
      (1 / (Fintype.card α : ℝ)) * ∑ x : α, (f x) ^ 2 := by
    intro α _ hcard f
    have hc_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hcard
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := f)
    rw [Finset.card_univ] at h1
    rw [mul_pow, one_div, inv_pow, sq (Fintype.card α : ℝ), mul_inv, mul_assoc]
    have h2 : ((Fintype.card α : ℝ))⁻¹ * (∑ x : α, f x) ^ 2 ≤ ∑ x : α, (f x) ^ 2 := by
      rw [inv_mul_le_iff₀ hc_pos]; exact h1
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_pos.le)
  have hsq_tot : ((1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => Real.sqrt (∑ j : Fin k,
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)))) ^ 2 ≤
      C_w / (k : ℝ) := by
    have h1 := hcs_fin (α := X d l) (by rw [card_X]; exact V_pos d l) (fun z : X d l =>
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => Real.sqrt (∑ j : Fin k,
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))))
    rw [card_X] at h1
    have h2 : ∀ z : X d l,
        (boxInjAvg d l r k (fun t =>
          avg d l a (fun σ => Real.sqrt (∑ j : Fin k,
            (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)))) ^ 2 ≤
        boxInjAvg d l r k (fun t =>
          avg d l a (fun σ => ∑ j : Fin k,
            (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := fun z => by
      unfold boxInjAvg
      exact (hcs_fin (α := BoxInj d l r k) (card_boxInj_pos hr_le hkr) _).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hjen_σ z t) (by positivity))
    exact h1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h2 z) (by positivity)).trans hwsq_bd)
  have hnn : 0 ≤ (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => Real.sqrt (∑ j : Fin k,
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) := by
    apply mul_nonneg (by positivity); apply Finset.sum_nonneg; intro z _
    unfold boxInjAvg; apply mul_nonneg (by positivity); apply Finset.sum_nonneg; intro t _
    exact avg_nonneg d l ha0 fun _ => Real.sqrt_nonneg _
  have hr1 := Real.sqrt_le_sqrt hsq_tot
  rwa [Real.sqrt_sq hnn, Real.sqrt_div (by positivity)] at hr1

private lemma wp_uncut_bounds {d l : ℕ} (_hd : 3 ≤ d) {a C_arc : ℝ} (ha0 : 0 ≤ a) (_hCarc_pos : 0 < C_arc)
    (hr_le : r_param d l ≤ l + 3) (hkr : k_param d l ≤ (r_param d l) ^ d)
    (harc_z : ∀ z : X d l, avg d l a (arcDiscrep d l (r_param d l) z) ≤
      C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k_param d l : ℝ)) :
    let r := r_param d l
    let k := k_param d l
    let δ := delta_param d l
    let C_unc : ℝ := 1 + 2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2
    ((1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ =>
          (1 / (V d l : ℝ)) *
            ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) ≤
      (2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k : ℝ)) ∧
    ((1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤ C_unc / Real.sqrt (k : ℝ)) := by
  intro r k δ C_unc
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk16 : 16 ≤ k := k_param_ge_16 d l
  have hr4 : 4 ≤ r := r_param_ge_4 d l
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr_le hkr)
  have hδ_pos : 0 < δ := by unfold δ delta_param; positivity
  have hkδ_eq : (k : ℝ) * δ / 2 = Real.sqrt (k : ℝ) / 2 := by
    unfold δ delta_param
    have hdiv : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
      rw [div_eq_iff hsqrtk_pos.ne', Real.mul_self_sqrt hk_pos.le]
    rw [mul_one_div, hdiv]
  have hexp_kδ : Real.exp (-((k : ℝ) * δ / 2)) ≤ 2 / Real.sqrt (k : ℝ) := by
    rw [hkδ_eq, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hsqrtk_pos, one_mul]
    have h1 := Real.add_one_le_exp (Real.sqrt (k : ℝ) / 2)
    linarith
  have huncut_large_bd : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ =>
          (1 / (V d l : ℝ)) *
            ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) ≤
      (2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k : ℝ) := by
    have hper_z : ∀ z : X d l,
        boxInjAvg d l r k (fun t =>
          avg d l a (fun σ =>
            (1 / (V d l : ℝ)) *
              ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
                ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) ≤
        (2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k : ℝ) := by
      intro z
      have hswap : boxInjAvg d l r k (fun t => avg d l a (fun σ =>
            (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) =
          avg d l a (fun σ => boxInjAvg d l r k (fun t =>
            (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) := by
        unfold boxInjAvg; rw [← avg_sum, ← avg_mul_const]
      rw [hswap]
      have hpt : ∀ σ : Equiv.Perm (X d l),
          boxInjAvg d l r k (fun t =>
            (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ)) ≤
          (2 / δ) * arcDiscrep d l r z σ + Real.exp (-((k : ℝ) * δ / 2)) := fun σ => by
        have h1 := boxInjAvg_uncut_large_le (by omega) (by omega) hr_le hkr σ z hδ_pos
        split_ifs at h1 with hbig
        · have hmk : 1 ≤ (2 / δ) * arcDiscrep d l r z σ := by rw [div_mul_eq_mul_div, one_le_div hδ_pos]; linarith
          linarith [Real.exp_pos (-((k : ℝ) * δ / 2))]
        · have hnn : 0 ≤ (2 / δ) * arcDiscrep d l r z σ :=
            mul_nonneg (by positivity) (arcDiscrep_nonneg d l r z σ (by omega) hr_le)
          linarith
      have havg := (avg_mono d l a ha0 _ _ hpt).trans_eq (by rw [avg_add, avg_mul_const, avg_const])
      have h2δ : (2 / δ) * avg d l a (arcDiscrep d l r z) ≤ 2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / Real.sqrt (k : ℝ) := by
        have h2eq : 2 / δ = 2 * Real.sqrt (k : ℝ) := by
          change 2 / (1 / Real.sqrt (k : ℝ)) = 2 * Real.sqrt (k : ℝ)
          field_simp [hsqrtk_pos.ne']
        rw [h2eq]
        calc 2 * Real.sqrt (k : ℝ) * avg d l a (arcDiscrep d l r z)
            ≤ 2 * Real.sqrt (k : ℝ) * (C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (harc_z z) (by positivity)
          _ = 2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / Real.sqrt (k : ℝ) := by
              have hdiv : Real.sqrt (k : ℝ) / (k : ℝ) = 1 / Real.sqrt (k : ℝ) := by
                rw [div_eq_div_iff hk_pos.ne' hsqrtk_pos.ne', one_mul, Real.mul_self_sqrt hk_pos.le]
              calc 2 * Real.sqrt (k : ℝ) * (C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ))
                  = 2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) * (Real.sqrt (k : ℝ) / (k : ℝ)) := by ring
                _ = 2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) * (1 / Real.sqrt (k : ℝ)) := by rw [hdiv]
                _ = _ := by ring
      have hring : (2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k : ℝ) =
          2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / Real.sqrt (k : ℝ) + 2 / Real.sqrt (k : ℝ) := by ring
      linarith [havg, h2δ, hexp_kδ, hring]
    calc (1 / (V d l : ℝ)) * ∑ z : X d l, _
        ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, ((2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper_z z) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hV_pos.ne', one_mul]
  refine ⟨huncut_large_bd, ?_⟩
  · have hpt : ∀ (z : X d l) (t : BoxInj d l r k) (σ : Equiv.Perm (X d l)), maxUncut σ (shiftedCut t z) ≤ δ +
        (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
          ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ) :=
      fun z t σ => maxUncut_le_delta_add_uncutLarge σ (shiftedCut t z) hδ_pos.le
    have h1 : (1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤
        δ + (1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => avg d l a (fun σ =>
          (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
            ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) := by
      have hper : ∀ z : X d l,
          boxInjAvg d l r k (fun t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤
          δ + boxInjAvg d l r k (fun t => avg d l a (fun σ =>
            (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) := fun z => by
        unfold boxInjAvg
        calc (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k, _
            ≤ (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k,
                (δ + avg d l a (fun σ => (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l =>
                  δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
                  ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) := by
              apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
              exact (avg_mono d l a ha0 _ _ (hpt z t)).trans_eq (by rw [avg_add, avg_const])
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
                ← mul_assoc, one_div_mul_cancel hBI_pos.ne', one_mul]
      calc (1 / (V d l : ℝ)) * ∑ z : X d l, _
          ≤ (1 / (V d l : ℝ)) * ∑ z : X d l, (δ + boxInjAvg d l r k (fun t => avg d l a (fun σ =>
              (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
                ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper z) (by positivity)
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_add,
              ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
    have hδ_eq : δ = 1 / Real.sqrt (k : ℝ) := rfl
    have hring : C_unc / Real.sqrt (k : ℝ) =
        1 / Real.sqrt (k : ℝ) + (2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k : ℝ) := by
      dsimp only [C_unc]; ring
    linarith [h1, huncut_large_bd, hδ_eq, hring]

private lemma wp_phi_cmp {d l : ℕ} (hd : 3 ≤ d)
    (hV_ge_ee : Real.exp (Real.exp 1) ≤ (V d l : ℝ))
    (hZV_ge100 : 100 ≤ Z_fn (V d l : ℝ))
    (hsqrt_k_le : Real.sqrt (k_param d l : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d))
    {x γ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1)
    (hVe : Real.exp 1 ≤ (V d l : ℝ) ^ γ) (hx_lo : (V d l : ℝ) ^ γ ≤ x) (hx_hi : x ≤ (V d l : ℝ)) :
    Φ_fn d x ≤ (2 / γ) ^ (d - 2) / Real.sqrt (k_param d l : ℝ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk_pos : (0 : ℝ) < (k_param d l : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k_param d l : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hZ_x : (γ / 2) * Z_fn (V d l : ℝ) ≤ Z_fn x := by
    have hnum_ge : (γ / 2) * Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Real.log (Real.exp 1 + x) := by
      have he_le : Real.exp 1 + (V d l : ℝ) ≤ (V d l : ℝ) ^ 2 := by
        have h27 : 2.7 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have heV : Real.exp 1 ≤ (V d l : ℝ) :=
          (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1)).trans hV_ge_ee
        nlinarith
      have h1 : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ 2 * Real.log (V d l : ℝ) := by
        calc Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Real.log ((V d l : ℝ) ^ 2) := Real.log_le_log (by positivity) he_le
          _ = 2 * Real.log (V d l : ℝ) := by rw [Real.log_pow]; norm_num
      have h2 : γ * Real.log (V d l : ℝ) ≤ Real.log (Real.exp 1 + x) := by
        rw [← Real.log_rpow hV_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hV_pos γ) (by linarith [Real.exp_pos 1])
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ γ / 2)
      linarith
    have hx_nn : 0 ≤ x := le_trans (Real.rpow_nonneg hV_pos.le γ) hx_lo
    have hden_pos1 : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + x)) := by
      have hin : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + x) := by
        calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
          _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
      have h1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + x)) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hin
      linarith
    have hden_le : Real.log (Real.log (Real.exp (Real.exp 1) + x)) ≤
        Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) := by
      apply Real.log_le_log
      · calc (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
          _ = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
          _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    have hden_pos2 : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) := lt_of_lt_of_le hden_pos1 hden_le
    unfold Z_fn
    calc (γ / 2) * (Real.log (Real.exp 1 + (V d l : ℝ)) / Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))))
        = ((γ / 2) * Real.log (Real.exp 1 + (V d l : ℝ))) / Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) := by ring
      _ ≤ Real.log (Real.exp 1 + x) / Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos2.le
      _ ≤ Real.log (Real.exp 1 + x) / Real.log (Real.log (Real.exp (Real.exp 1) + x)) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by linarith [Real.exp_one_gt_d9])) hden_pos1 hden_le
  have hZx_pos : 0 < Z_fn x := Z_fn_pos (le_trans (Real.rpow_nonneg hV_pos.le γ) hx_lo)
  have hΦ_eq : Φ_fn d x = ((Z_fn x) ^ (d - 2))⁻¹ := by
    unfold Φ_fn; rw [← Real.rpow_natCast (Z_fn x) (d - 2), ← Real.rpow_neg hZx_pos.le]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
  have hZV_ge_sqrtk : Real.sqrt (k_param d l : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (d - 2) := by
    have hchi_le : chi_exp d ≤ ((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; unfold chi_exp
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc Real.sqrt (k_param d l : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d) := hsqrt_k_le
      _ ≤ (Z_fn (V d l : ℝ)) ^ ((d - 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hchi_le
      _ = (Z_fn (V d l : ℝ)) ^ (d - 2) := Real.rpow_natCast _ (d - 2)
  rw [hΦ_eq]
  have hpow_ge : ((γ / 2) ^ (d - 2)) * Real.sqrt (k_param d l : ℝ) ≤ (Z_fn x) ^ (d - 2) := by
    calc ((γ / 2) ^ (d - 2)) * Real.sqrt (k_param d l : ℝ)
        ≤ ((γ / 2) ^ (d - 2)) * (Z_fn (V d l : ℝ)) ^ (d - 2) := mul_le_mul_of_nonneg_left hZV_ge_sqrtk (by positivity)
      _ = ((γ / 2) * Z_fn (V d l : ℝ)) ^ (d - 2) := (mul_pow _ _ _).symm
      _ ≤ (Z_fn x) ^ (d - 2) := pow_le_pow_left₀ (by positivity) hZ_x (d - 2)
  calc ((Z_fn x) ^ (d - 2))⁻¹
      ≤ (((γ / 2) ^ (d - 2)) * Real.sqrt (k_param d l : ℝ))⁻¹ := inv_anti₀ (by positivity) hpow_ge
    _ = (2 / γ) ^ (d - 2) / Real.sqrt (k_param d l : ℝ) := by
        rw [mul_inv, ← inv_pow, inv_div, ← div_eq_mul_inv]

private structure GeomBallFacts (d l : ℕ) (hd : 3 ≤ d) (a c_lam : ℝ) : Prop where
  hLr18_ge4 : (4 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 8 : ℝ)
  hLr12_ge256 : (256 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  ha_loc_le : (a_loc l : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 8 : ℝ)
  hR_le : (R_ball_param l : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  hfit : 1 + (a_loc l + 1) * K_hop_param l < R_ball_param l
  hball_err : ((2 * R_ball_param l + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ (K_hop_param l) ≤
      1 / (k_param d l : ℝ)
  hlam_bounds : c_lam / 2 ≤ lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a ∧
      lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a ≤ 1
  heta_bounds : (1 / 4 : ℝ) ≤ eta_L d l a ∧ eta_L d l a ≤ 1

private lemma wp_geom_ball {d l : ℕ} (hd : 3 ≤ d) {a M c_lam : ℝ}
    (ha_Q5 : β₀_Q5 d ≤ a) (ha_hi : a ≤ M) (hclam_pos : 0 < c_lam)
    (hl_10000 : 1000000 ≤ l)
    (hl_L0 : L₀_Q5 d M ≤ l + 3)
    (hl_Bk : Nat.ceil ((4 * B_boot d M * (k_boot d M : ℝ) + 100) ^ 2) + 1 ≤ l)
    (hk_le_log : (k_param d l : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)))
    (hk_ge_half : (1 / 2 : ℝ) * (c_rk d * Z_fn (V d l : ℝ)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) ≤ (k_param d l : ℝ))
    (hk_pow_ge_clam : 4 / c_lam ≤ (c_rk d * Z_fn (V d l : ℝ)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)))
    (hlog_le_Lr : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ ((l + 3 : ℕ) : ℝ))
    (hN3_bd : ((5 : ℝ) ^ d * Real.exp (2 * (d : ℝ) * M) * (2 * (d : ℝ) + 1)) * ((l + 3 : ℕ) : ℝ) ^ (d + 1) ≤
        (2 : ℝ) ^ (K_hop_param l))
    (hlam_L : c_lam ≤ lambda_L d l (by omega) a ∧ lambda_L d l (by omega) a ≤ 1) :
    GeomBallFacts d l hd a c_lam := by
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  set k := k_param d l
  set Lr : ℝ := ((l + 3 : ℕ) : ℝ)
  change (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) at hk_le_log
  change Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Lr at hlog_le_Lr
  change ((5 : ℝ) ^ d * Real.exp (2 * (d : ℝ) * M) * (2 * (d : ℝ) + 1)) * Lr ^ (d + 1) ≤ (2 : ℝ) ^ (K_hop_param l) at hN3_bd
  have hLr_ge : (1000000 : ℝ) ≤ Lr := by dsimp only [Lr]; exact_mod_cast (show 1000000 ≤ l + 3 by omega)
  have hLr_pos : 0 < Lr := by linarith only [hLr_ge]
  have hV_eq : (V d l : ℝ) = Lr ^ d := by unfold V; rw [Nat.cast_pow]
  have hV_ge_L3 : Lr ^ 3 ≤ (V d l : ℝ) := by rw [hV_eq]; exact pow_le_pow_right₀ (by linarith only [hLr_ge]) hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hLr18_ge4 : (4 : ℝ) ≤ Lr ^ (1 / 8 : ℝ) := by
    have h4_8 : (4 : ℝ) ^ (8 : ℕ) ≤ Lr := by norm_num; linarith only [hLr_ge]
    have hr1 := Real.rpow_le_rpow (by positivity) h4_8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (4 : ℝ) 8, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hr1
    exact hr1
  have hLr14_ge16 : (16 : ℝ) ≤ Lr ^ (1 / 4 : ℝ) := by
    have h1 : (4 : ℝ) ^ 2 ≤ (Lr ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hLr18_ge4 2
    rw [← Real.rpow_natCast (Lr ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hLr_pos.le, show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num] at h1
    linarith only [h1]
  have hLr12_ge256 : (256 : ℝ) ≤ Lr ^ (1 / 2 : ℝ) := by
    have h1 : (16 : ℝ) ^ 2 ≤ (Lr ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hLr14_ge16 2
    rw [← Real.rpow_natCast (Lr ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hLr_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num] at h1
    linarith only [h1]
  have hLr_cast : ((l : ℝ) + 3) = Lr := by dsimp only [Lr]; push_cast; rfl
  have ha_loc_le : (a_loc l : ℝ) ≤ Lr ^ (1 / 8 : ℝ) := by
    unfold a_loc; rw [Nat.cast_max, Nat.cast_ofNat, hLr_cast]
    exact max_le hLr18_ge4 (Nat.floor_le (Real.rpow_nonneg hLr_pos.le _))
  have hK_le : (K_hop_param l : ℝ) ≤ Lr ^ (1 / 4 : ℝ) := by
    unfold K_hop_param; rw [Nat.cast_max, Nat.cast_one, hLr_cast]
    exact max_le (by linarith only [hLr14_ge16]) (Nat.floor_le (Real.rpow_nonneg hLr_pos.le _))
  have hR_le : (R_ball_param l : ℝ) ≤ Lr ^ (1 / 2 : ℝ) := by
    unfold R_ball_param; rw [Nat.cast_max, Nat.cast_ofNat, hLr_cast]
    exact max_le (by linarith only [hLr12_ge256]) (Nat.floor_le (Real.rpow_nonneg hLr_pos.le _))
  have hR_ge_half : (1 / 2 : ℝ) * Lr ^ (1 / 2 : ℝ) ≤ (R_ball_param l : ℝ) := by
    have hfl : Lr ^ (1 / 2 : ℝ) - 1 ≤ (Nat.floor (Lr ^ (1 / 2 : ℝ)) : ℝ) := by
      linarith only [Nat.lt_floor_add_one (Lr ^ (1 / 2 : ℝ))]
    have hge : (Nat.floor (Lr ^ (1 / 2 : ℝ)) : ℝ) ≤ (R_ball_param l : ℝ) := by
      unfold R_ball_param; rw [← hLr_cast]; exact_mod_cast le_max_right 8 _
    linarith only [hfl, hge, hLr12_ge256]
  have hfit : 1 + (a_loc l + 1) * K_hop_param l < R_ball_param l := by
    have hR : (1 + ((a_loc l : ℝ) + 1) * (K_hop_param l : ℝ)) < (R_ball_param l : ℝ) := by
      have hprod : ((a_loc l : ℝ) + 1) * (K_hop_param l : ℝ) ≤ (5 / 4 : ℝ) * Lr ^ (3 / 8 : ℝ) := by
        have ha2 : (a_loc l : ℝ) + 1 ≤ (5 / 4 : ℝ) * Lr ^ (1 / 8 : ℝ) := by linarith only [ha_loc_le, hLr18_ge4]
        calc ((a_loc l : ℝ) + 1) * (K_hop_param l : ℝ)
            ≤ ((5 / 4 : ℝ) * Lr ^ (1 / 8 : ℝ)) * Lr ^ (1 / 4 : ℝ) := mul_le_mul ha2 hK_le (Nat.cast_nonneg _) (by positivity)
          _ = (5 / 4 : ℝ) * (Lr ^ (1 / 8 : ℝ) * Lr ^ (1 / 4 : ℝ)) := by ring
          _ = (5 / 4 : ℝ) * Lr ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add hLr_pos]; congr 2; norm_num
      have h38_12 : 4 * Lr ^ (3 / 8 : ℝ) ≤ Lr ^ (1 / 2 : ℝ) := by
        have hmul : Lr ^ (3 / 8 : ℝ) * Lr ^ (1 / 8 : ℝ) = Lr ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hLr_pos]; congr 1; norm_num
        rw [← hmul, mul_comm (4 : ℝ)]
        exact mul_le_mul_of_nonneg_left hLr18_ge4 (Real.rpow_nonneg hLr_pos.le _)
      have h38_ge : 4 ≤ Lr ^ (3 / 8 : ℝ) :=
        hLr18_ge4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num))
      linarith only [hprod, h38_12, h38_ge, hR_ge_half]
    exact_mod_cast (show ((1 + (a_loc l + 1) * K_hop_param l : ℕ) : ℝ) < (R_ball_param l : ℝ) by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; exact hR)
  have hball_err : ((2 * R_ball_param l + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ (K_hop_param l) ≤
      1 / (k : ℝ) := by
    have hR2 : ((2 * R_ball_param l + 1 : ℕ) : ℝ) ≤ 5 * Lr := by
      push_cast
      have hR_Lr : (R_ball_param l : ℝ) ≤ Lr :=
        hR_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num)).trans_eq (Real.rpow_one Lr))
      linarith only [hR_Lr, hLr_ge]
    have hpow : ((2 * R_ball_param l + 1 : ℕ) : ℝ) ^ d ≤ (5 : ℝ) ^ d * Lr ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hR2 d
    have hexp_a : Real.exp (2 * (d : ℝ) * a) ≤ Real.exp (2 * (d : ℝ) * M) :=
      Real.exp_le_exp.mpr (by nlinarith only [ha_hi, hd3])
    have hk_le_2dL : (k : ℝ) ≤ (2 * (d : ℝ) + 1) * Lr := by nlinarith only [hk_le_log, hlog_le_Lr, hd3, hLr_ge]
    rw [div_le_div_iff₀ (by positivity) hk_pos, one_mul]
    calc ((2 * R_ball_param l + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) * (k : ℝ)
        ≤ ((5 : ℝ) ^ d * Lr ^ d) * Real.exp (2 * (d : ℝ) * M) * ((2 * (d : ℝ) + 1) * Lr) := by
          apply mul_le_mul (mul_le_mul hpow hexp_a (Real.exp_pos _).le (by positivity)) hk_le_2dL hk_pos.le (by positivity)
      _ = ((5 : ℝ) ^ d * Real.exp (2 * (d : ℝ) * M) * (2 * (d : ℝ) + 1)) * Lr ^ (d + 1) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (K_hop_param l) := hN3_bd
  have hlam_bounds : c_lam / 2 ≤ lambda_ball d l hd1 (R_ball_param l) (a_loc l) a ∧
      lambda_ball d l hd1 (R_ball_param l) (a_loc l) a ≤ 1 := by
    have hdiff := abs_lambda_ball_sub_lambda_L_le (R := R_ball_param l) (K := K_hop_param l) hd1 (by linarith only [ha16]) hfit
    have h1k_le : 1 / (k : ℝ) ≤ c_lam / 2 := by
      have hk_ge_c : 2 / c_lam ≤ (k : ℝ) := by
        change (1 / 2 : ℝ) * (c_rk d * Z_fn (V d l : ℝ)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) ≤ (k : ℝ) at hk_ge_half
        have h24 : 2 / c_lam = (1 / 2 : ℝ) * (4 / c_lam) := by ring
        linarith only [hk_ge_half, hk_pow_ge_clam, h24]
      rw [div_le_iff₀ hk_pos]
      have h1 := (div_le_iff₀ hclam_pos).mp hk_ge_c
      linarith only [h1]
    exact ⟨by have hlo := (abs_le.mp (hdiff.trans hball_err)).1; linarith only [hlo, hlam_L.1, h1k_le],
           (lambda_ball_bounds hd1 (R_ball_param l) (a_loc l) (by linarith only [ha16])).2⟩
  have heta_bounds : (1 / 4 : ℝ) ≤ eta_L d l a ∧ eta_L d l a ≤ 1 := by
    have hV_big : (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 ≤ (V d l : ℝ) := by
      have hBk_nn : 0 ≤ B_boot d M * (k_boot d M : ℝ) := by
        have := p_boot_pos (by linarith only [ha16, ha_hi] : 0 < M)
        have := le_trans zero_le_one (C0_boot_ge_one d)
        unfold B_boot; positivity
      have h1 : (4 * B_boot d M * (k_boot d M : ℝ) + 100) ^ 2 ≤ Lr := by
        have hceil : Nat.ceil ((4 * B_boot d M * (k_boot d M : ℝ) + 100) ^ 2) ≤ l + 3 := by omega
        exact (Nat.le_ceil _).trans (by dsimp only [Lr]; exact_mod_cast hceil)
      have h2 : (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 ≤ Lr := by nlinarith only [h1, hBk_nn]
      have hLr2 : 1 ≤ Lr ^ 2 := by nlinarith only [hLr_ge]
      have h3 : Lr ≤ (V d l : ℝ) := (by nlinarith only [hLr_ge, hLr2] : Lr ≤ Lr ^ 3).trans hV_ge_L3
      linarith only [h2, h3]
    have hV16 : 16 ≤ V d l := by
      have h16R : (16 : ℝ) ≤ (V d l : ℝ) := by
        have hbig : (1000000 : ℝ) ^ 3 ≤ (V d l : ℝ) := (pow_le_pow_left₀ (by norm_num) hLr_ge 3).trans hV_ge_L3
        linarith only [hbig]
      exact_mod_cast h16R
    exact eta_L_bounds hd ha_Q5 ha_hi hl_L0 hV_big hV16
  exact ⟨hLr18_ge4, hLr12_ge256, ha_loc_le, hR_le, hfit, hball_err, hlam_bounds, heta_bounds⟩

private structure OvlQ25Facts (d l : ℕ) (a : ℝ) : Prop where
  hball_ovl : ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)
  hcut_ovl : (k_param d l : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)
  horb_ovl : 4 * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)
  hineff_shift : (a_loc l : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)
  hQ25 : ∀ (F : Equiv.Perm (X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
    |(1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
          (1 / ((k_param d l).factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin (k_param d l)),
            avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
      avg d l a F| ≤ 3 / Real.sqrt (k_param d l : ℝ)

private lemma wp_ovl_and_q25 {d l : ℕ} (hd : 3 ≤ d) {a M : ℝ}
    (ha1 : 1 ≤ a) (hl_10000 : 1000000 ≤ l)
    (hr_le : r_param d l ≤ l + 3) (hkr : k_param d l ≤ (r_param d l) ^ d)
    (hrk_Z : (r_param d l : ℝ) * (k_param d l : ℝ) ≤ c_rk d * Z_fn (V d l : ℝ))
    (hk_le_log : (k_param d l : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)))
    (hV_ge_ee : Real.exp (Real.exp 1) ≤ (V d l : ℝ))
    (hN2_bd : max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) *
        (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
    (hN4_bd : max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤
        ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (hLr12_ge256 : (256 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (ha_loc_le : (a_loc l : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 8 : ℝ))
    (hR_le : (R_ball_param l : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :
    OvlQ25Facts d l a := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith only [hd3]
  set r := r_param d l
  set k := k_param d l
  set Lr : ℝ := ((l + 3 : ℕ) : ℝ)
  change (r : ℝ) * (k : ℝ) ≤ c_rk d * Z_fn (V d l : ℝ) at hrk_Z
  change (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) at hk_le_log
  change max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) *
      (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 ≤ Lr ^ (1 / 4 : ℝ) at hN2_bd
  change max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤ Lr ^ (1 / 2 : ℝ) at hN4_bd
  change (256 : ℝ) ≤ Lr ^ (1 / 2 : ℝ) at hLr12_ge256
  change (a_loc l : ℝ) ≤ Lr ^ (1 / 8 : ℝ) at ha_loc_le
  change (R_ball_param l : ℝ) ≤ Lr ^ (1 / 2 : ℝ) at hR_le
  have hLr_ge : (1000000 : ℝ) ≤ Lr := by dsimp only [Lr]; exact_mod_cast (show 1000000 ≤ l + 3 by omega)
  have hLr_pos : 0 < Lr := by linarith only [hLr_ge]
  have hLr2 : 1 ≤ Lr ^ 2 := by nlinarith only [hLr_ge]
  have hV_eq : (V d l : ℝ) = Lr ^ d := by unfold V; rw [Nat.cast_pow]
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hV_ge_L3 : Lr ^ 3 ≤ (V d l : ℝ) := by rw [hV_eq]; exact pow_le_pow_right₀ (by linarith only [hLr_ge]) hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlogV_ge1 : 1 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith only [hV_pos])
  have hlogV_nn : 0 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by linarith only [hlogV_ge1]
  have hZV_pos : 0 < Z_fn (V d l : ℝ) := Z_fn_pos (Nat.cast_nonneg _)
  have hZV_le_log : Z_fn (V d l : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := Z_fn_le_log (Nat.cast_nonneg _)
  have hball_ovl : ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
    have h4R : ((4 * R_ball_param l + 1 : ℕ) : ℝ) ≤ 5 * Lr ^ (1 / 2 : ℝ) := by
      push_cast; linarith only [hR_le, hLr12_ge256]
    have hpow : ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d ≤ (5 : ℝ) ^ d * Lr ^ ((d : ℝ) / 2) := by
      calc ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d ≤ (5 * Lr ^ (1 / 2 : ℝ)) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h4R d
        _ = (5 : ℝ) ^ d * (Lr ^ (1 / 2 : ℝ)) ^ d := mul_pow _ _ _
        _ = (5 : ℝ) ^ d * Lr ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast (Lr ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul hLr_pos.le]; congr 2; ring
    have hV_half : Lr ^ ((d : ℝ) / 2) * Lr ^ (1 / 2 : ℝ) ≤ (V d l : ℝ) := by
      rw [← Real.rpow_add hLr_pos, hV_eq, ← Real.rpow_natCast Lr d]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by linarith only [hd3])
    have h5k : (5 : ℝ) ^ d * (k : ℝ) ≤ Lr ^ (1 / 2 : ℝ) := by
      have hC_ge : (5 : ℝ) ^ d ≤ max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) :=
        le_trans (by
          have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ d := by positivity
          linarith only [h5]) (le_max_left _ _)
      have h1 : (5 : ℝ) ^ d * Real.log (Real.exp 1 + (V d l : ℝ)) ≤
          max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 :=
        mul_le_mul hC_ge (by nlinarith only [hlogV_ge1]) hlogV_nn (by positivity)
      have h2 : (5 : ℝ) ^ d * (k : ℝ) ≤ (5 : ℝ) ^ d * Real.log (Real.exp 1 + (V d l : ℝ)) :=
        mul_le_mul_of_nonneg_left hk_le_log (by positivity)
      linarith only [h1, h2, hN4_bd]
    rw [div_le_div_iff₀ hV_pos hk_pos, one_mul]
    calc ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d * (k : ℝ)
        ≤ ((5 : ℝ) ^ d * Lr ^ ((d : ℝ) / 2)) * (k : ℝ) := mul_le_mul_of_nonneg_right hpow hk_pos.le
      _ = Lr ^ ((d : ℝ) / 2) * ((5 : ℝ) ^ d * (k : ℝ)) := by ring
      _ ≤ Lr ^ ((d : ℝ) / 2) * Lr ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h5k (Real.rpow_nonneg hLr_pos.le _)
      _ ≤ (V d l : ℝ) := hV_half
  have hcut_ovl : (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
    rw [div_le_div_iff₀ hV_pos hk_pos, one_mul]
    have ha2 : ((a_loc l + 1 : ℕ) : ℝ) ≤ 2 * Lr := by
      push_cast
      have h18 : Lr ^ (1 / 8 : ℝ) ≤ Lr :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num)).trans_eq (Real.rpow_one Lr)
      linarith only [ha_loc_le, h18, hLr_ge]
    have hk2 : 2 * (k : ℝ) ^ 2 ≤ Lr ^ (1 / 2 : ℝ) := by
      have h1 : (k : ℝ) ^ 2 ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 := pow_le_pow_left₀ hk_pos.le hk_le_log 2
      have hC_ge : (2 : ℝ) ≤ max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) :=
        le_trans (by nlinarith only [hd3]) (le_max_right _ _)
      have h2 := mul_le_mul hC_ge h1 (sq_nonneg _) (by positivity)
      linarith only [h2, hN4_bd]
    have hLr_32 : Lr ^ (1 / 2 : ℝ) * Lr ≤ (V d l : ℝ) := by
      have h12 : Lr ^ (1 / 2 : ℝ) ≤ Lr :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num)).trans_eq (Real.rpow_one Lr)
      have hsq : Lr ^ (1 / 2 : ℝ) * Lr ≤ Lr ^ 2 := by nlinarith only [h12, hLr_pos]
      have hcu : Lr ^ 2 ≤ Lr ^ 3 := by nlinarith only [hLr_ge, hLr2]
      linarith only [hsq, hcu, hV_ge_L3]
    calc (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) * (k : ℝ)
        ≤ (2 * (k : ℝ) ^ 2) * Lr := by nlinarith only [ha2, hk_pos]
      _ ≤ Lr ^ (1 / 2 : ℝ) * Lr := mul_le_mul_of_nonneg_right hk2 hLr_pos.le
      _ ≤ (V d l : ℝ) := hLr_32
  have horb_ovl : 4 * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by have := k_param_ge_16 d l; omega)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk4 (Nat.cast_nonneg _)) hV_pos.le).trans hcut_ovl
  have hineff_shift : (a_loc l : ℝ) / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
    have h1 : (a_loc l : ℝ) ≤ 4 * ((a_loc l + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (a_loc l)]
    exact (div_le_div_of_nonneg_right h1 hV_pos.le).trans horb_ovl
  have hQ25 : ∀ (F : Equiv.Perm (X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
      |(1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t =>
            (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
              avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
        avg d l a F| ≤ 3 / Real.sqrt (k : ℝ) := by
    intro F hF
    have hlog_V : 4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤ (V d l : ℝ) ^ (1 / 4 : ℝ) := by
      have hC_ge : 4 * (d : ℝ) ^ 2 ≤ max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) :=
        le_max_left _ _
      have hsq_le : (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 := by
        have h1 : 1 ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 := by nlinarith only [hlogV_ge1]
        nlinarith only [hlogV_ge1, h1]
      have hLr_le_V : Lr ^ (1 / 4 : ℝ) ≤ (V d l : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hLr_pos.le ((by nlinarith only [hLr_ge, hLr2] : Lr ≤ Lr ^ 3).trans hV_ge_L3) (by norm_num)
      have h1 := mul_le_mul hC_ge hsq_le (sq_nonneg _) (by positivity)
      linarith only [h1, hN2_bd, hLr_le_V]
    have hS_log : (2 * (d : ℝ) * (r : ℝ) * (k : ℝ)) * (4 * (d : ℝ) ^ 2 * (r : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ) ≤
        (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 := by
      have hcrk_rk : 2 * (d : ℝ) * (r : ℝ) * (k : ℝ) ≤ (1 / 12 : ℝ) * Real.log (Real.exp 1 + (V d l : ℝ)) := by
        have h1 : 2 * (d : ℝ) * ((r : ℝ) * (k : ℝ)) ≤ 2 * (d : ℝ) * (c_rk d * Z_fn (V d l : ℝ)) :=
          mul_le_mul_of_nonneg_left hrk_Z (by positivity)
        have h2 : 2 * (d : ℝ) * c_rk d = 1 / 12 := by unfold c_rk; field_simp [hd_pos.ne']; ring
        have h3 : 2 * (d : ℝ) * (c_rk d * Z_fn (V d l : ℝ)) = (1 / 12 : ℝ) * Z_fn (V d l : ℝ) := by rw [← mul_assoc, h2]
        linarith only [h1, h3, hZV_le_log]
      have h4d2 : 4 * (d : ℝ) ^ 2 * (r : ℝ) * (k : ℝ) ≤ (d : ℝ) * Real.log (Real.exp 1 + (V d l : ℝ)) := by
        rw [show 4 * (d : ℝ) ^ 2 * (r : ℝ) * (k : ℝ) = 2 * (d : ℝ) * (2 * (d : ℝ) * (r : ℝ) * (k : ℝ)) by ring]
        nlinarith only [hcrk_rk, hd_pos, hlogV_nn]
      have hrt_le : Real.sqrt (k : ℝ) ≤ (1 / (d : ℝ)) * Real.log (Real.exp 1 + (V d l : ℝ)) := by
        have hk_le_Z : (k : ℝ) ≤ c_rk d * Z_fn (V d l : ℝ) := by
          have h1 : (k : ℝ) ≤ (r : ℝ) * (k : ℝ) :=
            le_mul_of_one_le_left hk_pos.le (by exact_mod_cast (show 1 ≤ r by have := r_param_ge_4 d l; omega))
          linarith only [h1, hrk_Z]
        have hrt_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := k_param_ge_16 d l; omega)
          nlinarith only [hk1, Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
        have hcrk_inv : c_rk d ≤ 1 / (d : ℝ) := by unfold c_rk; exact div_le_div_of_nonneg_left zero_le_one hd_pos (by linarith only [hd3])
        have h1 : c_rk d * Z_fn (V d l : ℝ) ≤ (1 / (d : ℝ)) * Real.log (Real.exp 1 + (V d l : ℝ)) :=
          mul_le_mul hcrk_inv hZV_le_log hZV_pos.le (by positivity)
        linarith only [hrt_k, hk_le_Z, h1]
      calc (2 * (d : ℝ) * (r : ℝ) * (k : ℝ)) * (4 * (d : ℝ) ^ 2 * (r : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ)
          ≤ ((1 / 12 : ℝ) * Real.log (Real.exp 1 + (V d l : ℝ))) * ((d : ℝ) * Real.log (Real.exp 1 + (V d l : ℝ))) *
              ((1 / (d : ℝ)) * Real.log (Real.exp 1 + (V d l : ℝ))) :=
            mul_le_mul (mul_le_mul hcrk_rk h4d2 (by positivity) (by positivity)) hrt_le hsqrtk_pos.le (by positivity)
        _ = (1 / 12 : ℝ) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 := by field_simp [hd_pos.ne']
        _ ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 := by have h3 := pow_nonneg hlogV_nn 3; linarith only [h3]
    exact q25_error_le_three_div_sqrt_k hd ha1 hr_le hkr hrk_Z hlog_V hS_log hV_ge_ee F hF
  exact ⟨hball_ovl, hcut_ovl, horb_ovl, hineff_shift, hQ25⟩

private structure CutPhiFacts (d l : ℕ) (a : ℝ) : Prop where
  hPhi_a : Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) ≤ (16 * (d : ℝ)) ^ (d - 2) / Real.sqrt (k_param d l : ℝ)
  hPhi_neff : Φ_fn d (Nat.floor (Real.sqrt (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ)) : ℝ) ≤
      (10 : ℝ) ^ (d - 2) / Real.sqrt (k_param d l : ℝ)
  hPhi_n0 : Φ_fn d (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) ≤ (10 : ℝ) ^ (d - 2) / Real.sqrt (k_param d l : ℝ)
  hn0_ge_half : (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ)
  hn0_le : (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ)
  hm_le_δV : (m_cut_param d l : ℝ) ≤ delta_param d l * (V d l : ℝ)
  hm_ge_half : (1 / 2 : ℝ) * (delta_param d l * (V d l : ℝ)) ≤ (m_cut_param d l : ℝ)
  hm_le_V : m_cut_param d l ≤ V d l
  hn0_ge16 : 16 ≤ Nat.floor (Real.sqrt (V d l : ℝ))
  h4n0_le_V : 4 * Nat.floor (Real.sqrt (V d l : ℝ)) ≤ V d l
  hq_lo_m : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m_cut_param d l : ℝ))
  hn0_le_m : Nat.floor (Real.sqrt (V d l : ℝ)) ≤ m_cut_param d l
  ha_le_m : a_loc l + 1 ≤ m_cut_param d l
  hq_lo_n0 : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ))

private lemma wp_phi_and_cuts {d l : ℕ} (hd : 3 ≤ d) {a M : ℝ}
    (ha_Q5 : β₀_Q5 d ≤ a) (ha_hi : a ≤ M)
    (hl_10000 : 1000000 ≤ l)
    (hV_ge_ee : Real.exp (Real.exp 1) ≤ (V d l : ℝ))
    (hZV_ge100 : 100 ≤ Z_fn (V d l : ℝ))
    (hsqrt_k_le : Real.sqrt (k_param d l : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d))
    (hk_le_log : (k_param d l : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)))
    (hlog_le_Lr : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ ((l + 3 : ℕ) : ℝ))
    (hN4_bd : max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤
        ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (hk_ge_half : (1 / 2 : ℝ) * (c_rk d * Z_fn (V d l : ℝ)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) ≤ (k_param d l : ℝ))
    (hk_pow_ge_Bk : 2 * (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 ≤
        (c_rk d * Z_fn (V d l : ℝ)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)))
    (hLr18_ge4 : (4 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 8 : ℝ))
    (hLr12_ge256 : (256 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (ha_loc_le : (a_loc l : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) :
    CutPhiFacts d l a := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  set k := k_param d l
  set δ := delta_param d l
  set Lr : ℝ := ((l + 3 : ℕ) : ℝ)
  change (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) at hk_le_log
  change Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Lr at hlog_le_Lr
  change max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤ Lr ^ (1 / 2 : ℝ) at hN4_bd
  change (1 / 2 : ℝ) * (c_rk d * Z_fn (V d l : ℝ)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) ≤ (k : ℝ) at hk_ge_half
  change (4 : ℝ) ≤ Lr ^ (1 / 8 : ℝ) at hLr18_ge4
  change (256 : ℝ) ≤ Lr ^ (1 / 2 : ℝ) at hLr12_ge256
  change (a_loc l : ℝ) ≤ Lr ^ (1 / 8 : ℝ) at ha_loc_le
  have hLr_ge : (1000000 : ℝ) ≤ Lr := by dsimp only [Lr]; exact_mod_cast (show 1000000 ≤ l + 3 by omega)
  have hLr_pos : 0 < Lr := by linarith only [hLr_ge]
  have hLr2 : 4 ≤ Lr ^ 2 := by nlinarith only [hLr_ge]
  have hLr_le_L3 : 4 * Lr ≤ Lr ^ 3 := by nlinarith only [hLr_ge, hLr2]
  have hV_eq : (V d l : ℝ) = Lr ^ d := by unfold V; rw [Nat.cast_pow]
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hV1 : (1 : ℝ) ≤ (V d l : ℝ) := (Real.one_le_exp (Real.exp_pos 1).le).trans hV_ge_ee
  have hV_ge_L3 : Lr ^ 3 ≤ (V d l : ℝ) := by rw [hV_eq]; exact pow_le_pow_right₀ (by linarith only [hLr_ge]) hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hPhi_a : Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) ≤ (16 * (d : ℝ)) ^ (d - 2) / Real.sqrt (k : ℝ) := by
    have hγ0 : (0 : ℝ) < 1 / (8 * (d : ℝ)) := by positivity
    have hγ1 : (1 : ℝ) / (8 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hd3]
    have hV_pow : (V d l : ℝ) ^ (1 / (8 * (d : ℝ))) = Lr ^ (1 / 8 : ℝ) := by
      rw [hV_eq, ← Real.rpow_natCast Lr d, ← Real.rpow_mul hLr_pos.le]
      congr 1; field_simp [hd_pos.ne']
    have hVe : Real.exp 1 ≤ (V d l : ℝ) ^ (1 / (8 * (d : ℝ))) := by
      rw [hV_pow]; linarith only [hLr18_ge4, Real.exp_one_lt_d9]
    have hx_lo : (V d l : ℝ) ^ (1 / (8 * (d : ℝ))) ≤ ((a_loc l + 1 : ℕ) : ℝ) := by
      rw [hV_pow, Nat.cast_add, Nat.cast_one]
      have hLr_cast : ((l : ℝ) + 3) = Lr := by dsimp only [Lr]; push_cast; rfl
      have h1 : Lr ^ (1 / 8 : ℝ) < (Nat.floor (Lr ^ (1 / 8 : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nat.floor (Lr ^ (1 / 8 : ℝ)) : ℝ) ≤ (a_loc l : ℝ) := by
        unfold a_loc; rw [← hLr_cast]; exact_mod_cast le_max_right 4 _
      linarith only [h1, h2]
    have hx_hi : ((a_loc l + 1 : ℕ) : ℝ) ≤ (V d l : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h18 : Lr ^ (1 / 8 : ℝ) ≤ Lr :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num)).trans_eq (Real.rpow_one Lr)
      linarith only [ha_loc_le, h18, hLr_ge, hLr_le_L3, hV_ge_L3]
    have h1 := wp_phi_cmp hd hV_ge_ee hZV_ge100 hsqrt_k_le hγ0 hγ1 hVe hx_lo hx_hi
    have hcoef : (2 / (1 / (8 * (d : ℝ)))) ^ (d - 2) = (16 * (d : ℝ)) ^ (d - 2) := by
      congr 1; field_simp [hd_pos.ne']; ring
    rwa [hcoef] at h1
  set n0 : ℕ := Nat.floor (Real.sqrt (V d l : ℝ))
  set n_eff : ℕ := Nat.floor (Real.sqrt (n0 : ℝ))
  have hV_14_ge100 : (100 : ℝ) ≤ (V d l : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1000000 : ℝ) ^ 3 ≤ (V d l : ℝ) := (pow_le_pow_left₀ (by norm_num) hLr_ge 3).trans hV_ge_L3
    have h2 : (100 : ℝ) ^ (4 : ℕ) ≤ (V d l : ℝ) := by norm_num at h1 ⊢; linarith only [h1]
    have hr1 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr1
    exact hr1
  have hn0_ge_half : (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) ≤ (n0 : ℝ) := by
    have hsqrt_ge : (100 : ℝ) ≤ Real.sqrt (V d l : ℝ) := by
      have h1 : (100 : ℝ) ^ 2 ≤ (V d l : ℝ) := by
        have hbig : (1000000 : ℝ) ^ 3 ≤ (V d l : ℝ) := (pow_le_pow_left₀ (by norm_num) hLr_ge 3).trans hV_ge_L3
        norm_num at hbig ⊢; linarith only [hbig]
      have hr1 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at hr1
    rw [← Real.sqrt_eq_rpow]
    linarith only [Nat.lt_floor_add_one (Real.sqrt (V d l : ℝ)), hsqrt_ge]
  have hn0_le : (n0 : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hneff_ge_V15 : (V d l : ℝ) ^ (1 / 5 : ℝ) ≤ (n_eff : ℝ) := by
    have hrt_ge : (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (n0 : ℝ) := by
      have hsq : ((1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ (n0 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((V d l : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hV_pos.le,
          show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
        linarith only [hn0_ge_half, Real.rpow_nonneg hV_pos.le (1 / 2)]
      have hr1 := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by positivity)] at hr1
    have hfl_ge : (1 / 4 : ℝ) * (V d l : ℝ) ^ (1 / 4 : ℝ) ≤ (n_eff : ℝ) := by
      linarith only [Nat.lt_floor_add_one (Real.sqrt (n0 : ℝ)), hrt_ge, hV_14_ge100]
    have hV_120 : (4 : ℝ) ≤ (V d l : ℝ) ^ (1 / 20 : ℝ) := by
      have h4_20 : (4 : ℝ) ^ (20 : ℕ) ≤ (1000000 : ℝ) ^ 3 := by norm_num
      have hVbig : (4 : ℝ) ^ (20 : ℕ) ≤ (V d l : ℝ) :=
        h4_20.trans ((pow_le_pow_left₀ (by norm_num) hLr_ge 3).trans hV_ge_L3)
      have hr1 := Real.rpow_le_rpow (by positivity) hVbig (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (4 : ℝ) 20, ← Real.rpow_mul (by norm_num),
        show ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at hr1
      exact hr1
    have hmul : (V d l : ℝ) ^ (1 / 5 : ℝ) * (V d l : ℝ) ^ (1 / 20 : ℝ) = (V d l : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hV_pos]; congr 1; norm_num
    have h1 := mul_le_mul_of_nonneg_left hV_120 (Real.rpow_nonneg hV_pos.le (1 / 5))
    linarith only [h1, hmul, hfl_ge]
  have hVe15 : Real.exp 1 ≤ (V d l : ℝ) ^ (1 / 5 : ℝ) := by
    have h4_5 : (4 : ℝ) ^ (5 : ℕ) ≤ (1000000 : ℝ) ^ 3 := by norm_num
    have hVbig : (4 : ℝ) ^ (5 : ℕ) ≤ (V d l : ℝ) :=
      h4_5.trans ((pow_le_pow_left₀ (by norm_num) hLr_ge 3).trans hV_ge_L3)
    have hr1 := Real.rpow_le_rpow (by positivity) hVbig (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (4 : ℝ) 5, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hr1
    linarith only [hr1, Real.exp_one_lt_d9]
  have hPhi_neff : Φ_fn d (n_eff : ℝ) ≤ (10 : ℝ) ^ (d - 2) / Real.sqrt (k : ℝ) := by
    have hx_hi : (n_eff : ℝ) ≤ (V d l : ℝ) := by
      have h1 : (n_eff : ℝ) ≤ Real.sqrt (n0 : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (n0 : ℝ) ≤ (V d l : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq : (Real.sqrt (n0 : ℝ)) ^ 2 ≤ ((V d l : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_natCast ((V d l : ℝ) ^ (1 / 4 : ℝ)) 2,
            ← Real.rpow_mul hV_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
          exact hn0_le
        have hr1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hV_pos.le _)] at hr1
      have h3 : (V d l : ℝ) ^ (1 / 4 : ℝ) ≤ (V d l : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)).trans_eq (Real.rpow_one _)
      linarith only [h1, h2, h3]
    have h1 := wp_phi_cmp hd hV_ge_ee hZV_ge100 hsqrt_k_le (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num) hVe15 hneff_ge_V15 hx_hi
    have hcoef : (2 / (1 / 5 : ℝ)) ^ (d - 2) = (10 : ℝ) ^ (d - 2) := by norm_num
    rwa [hcoef] at h1
  have hPhi_n0 : Φ_fn d (n0 : ℝ) ≤ (10 : ℝ) ^ (d - 2) / Real.sqrt (k : ℝ) := by
    have hx_lo : (V d l : ℝ) ^ (1 / 5 : ℝ) ≤ (n0 : ℝ) := by
      have h1 : (n_eff : ℝ) ≤ (n0 : ℝ) := by
        have hfl : (n_eff : ℝ) ≤ Real.sqrt (n0 : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
        have h14_12 : (V d l : ℝ) ^ (1 / 4 : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
        have h1n : (1 : ℝ) ≤ (n0 : ℝ) := by linarith only [hn0_ge_half, hV_14_ge100, h14_12]
        nlinarith only [hfl, h1n, Real.mul_self_sqrt (by linarith only [h1n] : 0 ≤ (n0 : ℝ)), Real.sqrt_nonneg (n0 : ℝ)]
      linarith only [hneff_ge_V15, h1]
    have hx_hi : (n0 : ℝ) ≤ (V d l : ℝ) :=
      hn0_le.trans ((Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)).trans_eq (Real.rpow_one _))
    have h1 := wp_phi_cmp hd hV_ge_ee hZV_ge100 hsqrt_k_le (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num) hVe15 hx_lo hx_hi
    have hcoef : (2 / (1 / 5 : ℝ)) ^ (d - 2) = (10 : ℝ) ^ (d - 2) := by norm_num
    rwa [hcoef] at h1
  set m_cut := m_cut_param d l
  have hδ_nn : 0 ≤ δ := by unfold δ delta_param; positivity
  have hm_le_δV : (m_cut : ℝ) ≤ δ * (V d l : ℝ) := Nat.floor_le (mul_nonneg hδ_nn hV_pos.le)
  have hrt_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := k_param_ge_16 d l; omega)
    nlinarith only [hk1, Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
  have hm_ge_half : (1 / 2 : ℝ) * (δ * (V d l : ℝ)) ≤ (m_cut : ℝ) := by
    have hδV_ge : 2 ≤ δ * (V d l : ℝ) := by
      change 2 ≤ (1 / Real.sqrt (k : ℝ)) * (V d l : ℝ)
      rw [one_div_mul_eq_div, le_div_iff₀ hsqrtk_pos]
      linarith only [hrt_k, hk_le_log, hlog_le_Lr, hLr_le_L3, hV_ge_L3]
    have hm_lt : δ * (V d l : ℝ) < (m_cut : ℝ) + 1 := by
      unfold m_cut m_cut_param; exact Nat.lt_floor_add_one (δ * (V d l : ℝ))
    linarith only [hm_lt, hδV_ge]
  have hm_le_V : m_cut ≤ V d l := by
    have hδ1 : δ ≤ 1 := by
      change 1 / Real.sqrt (k : ℝ) ≤ 1; rw [div_le_one hsqrtk_pos]
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ k by have := k_param_ge_16 d l; omega))
    exact_mod_cast hm_le_δV.trans (mul_le_of_le_one_left hV_pos.le hδ1)
  have h14_12 : (V d l : ℝ) ^ (1 / 4 : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hn0_ge16 : 16 ≤ n0 := by
    have h1 : (16 : ℝ) ≤ (n0 : ℝ) := by linarith only [hn0_ge_half, hV_14_ge100, h14_12]
    exact_mod_cast h1
  have h4n0_le_V : 4 * n0 ≤ V d l := by
    have hR : 4 * (n0 : ℝ) ≤ (V d l : ℝ) := by
      have hsq : 4 * (V d l : ℝ) ^ (1 / 2 : ℝ) ≤ (V d l : ℝ) := by
        have hmul : (V d l : ℝ) ^ (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) = (V d l : ℝ) := by
          rw [← Real.rpow_add hV_pos]; norm_num
        nlinarith only [hV_14_ge100, h14_12, hmul, Real.rpow_nonneg hV_pos.le (1 / 2)]
      linarith only [hn0_le, hsq]
    exact_mod_cast (show ((4 * n0 : ℕ) : ℝ) ≤ (V d l : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]; exact hR)
  have hBk_le_M : B_boot d a * (k_boot d a : ℝ) ≤ B_boot d M * (k_boot d M : ℝ) :=
    mul_le_mul (B_boot_mono_cov d (by linarith only [ha16]) ha_hi)
      (by exact_mod_cast k_boot_mono_cov d (by linarith only [ha16]) ha_hi)
      (Nat.cast_nonneg _) (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (p_boot_pos (by linarith only [ha16, ha_hi])).le)
  have hq_lo_m : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m_cut : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m_cut : ℝ) := by
      have hge1 : 1 ≤ (1 / 2 : ℝ) * (δ * (V d l : ℝ)) := by
        change 1 ≤ (1 / 2 : ℝ) * ((1 / Real.sqrt (k : ℝ)) * (V d l : ℝ))
        rw [show (1 / 2 : ℝ) * ((1 / Real.sqrt (k : ℝ)) * (V d l : ℝ)) = (V d l : ℝ) / (2 * Real.sqrt (k : ℝ)) by ring,
          one_le_div (by positivity)]
        linarith only [hrt_k, hk_le_log, hlog_le_Lr, hLr_le_L3, hV_ge_L3]
      linarith only [hge1, hm_ge_half]
    rw [div_le_div_iff₀ hV_pos (by positivity), one_mul]
    have h4Bk : 4 * (B_boot d M * (k_boot d M : ℝ)) ≤ Real.sqrt (k : ℝ) := by
      have hBk_nn : 0 ≤ 4 * (B_boot d M * (k_boot d M : ℝ)) := by
        have := p_boot_pos (by linarith only [ha16, ha_hi] : 0 < M); have := le_trans zero_le_one (C0_boot_ge_one d); unfold B_boot; positivity
      have hsq : (4 * (B_boot d M * (k_boot d M : ℝ))) ^ 2 ≤ (k : ℝ) := by
        have h1 : (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 = (4 * (B_boot d M * (k_boot d M : ℝ))) ^ 2 := by ring
        linarith only [hk_ge_half, hk_pow_ge_Bk, h1]
      have hr1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hBk_nn] at hr1
    have hBk_nn : 0 ≤ B_boot d a * (k_boot d a : ℝ) := by
      have := p_boot_pos (by linarith only [ha16] : 0 < a); have := le_trans zero_le_one (C0_boot_ge_one d); unfold B_boot; positivity
    calc B_boot d a * (k_boot d a : ℝ) * (4 * (m_cut : ℝ))
        ≤ (4 * (B_boot d M * (k_boot d M : ℝ))) * (δ * (V d l : ℝ)) := by
          have : B_boot d a * (k_boot d a : ℝ) * (4 * (m_cut : ℝ)) = (4 * (B_boot d a * (k_boot d a : ℝ))) * (m_cut : ℝ) := by ring
          rw [this]; exact mul_le_mul (by linarith only [hBk_le_M]) hm_le_δV hm_pos.le (by linarith only [hBk_nn, hBk_le_M])
      _ ≤ Real.sqrt (k : ℝ) * (δ * (V d l : ℝ)) := mul_le_mul_of_nonneg_right h4Bk (mul_nonneg hδ_nn hV_pos.le)
      _ = (V d l : ℝ) := by
          change Real.sqrt (k : ℝ) * ((1 / Real.sqrt (k : ℝ)) * (V d l : ℝ)) = (V d l : ℝ)
          field_simp [hsqrtk_pos.ne']
  have h32V : Lr ^ (3 / 2 : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) := by
    have h3 : (Lr ^ 3) ^ (1 / 2 : ℝ) = Lr ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast Lr 3, ← Real.rpow_mul hLr_pos.le]; congr 1; norm_num
    rw [← h3]; exact Real.rpow_le_rpow (by positivity) hV_ge_L3 (by norm_num)
  have hn0_le_m : n0 ≤ m_cut := by
    have hR : (n0 : ℝ) ≤ (m_cut : ℝ) := by
      have h1 : (V d l : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (δ * (V d l : ℝ)) := by
        change (V d l : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ((1 / Real.sqrt (k : ℝ)) * (V d l : ℝ))
        rw [show (1 / 2 : ℝ) * ((1 / Real.sqrt (k : ℝ)) * (V d l : ℝ)) = (V d l : ℝ) / (2 * Real.sqrt (k : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
        have h2k : 2 * Real.sqrt (k : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) := by
          have h12_32 : Lr ^ (1 / 2 : ℝ) ≤ Lr ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num)
          have h2k_12 : 2 * (k : ℝ) ≤ Lr ^ (1 / 2 : ℝ) := by
            have hC : (2 : ℝ) ≤ max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) := le_trans (by nlinarith only [hd3]) (le_max_right _ _)
            have hlog1 : 1 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
              calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith only [hV_pos])
            have h2 := mul_le_mul hC (show (k : ℝ) ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 by nlinarith only [hk_le_log, hlog1])
              hk_pos.le (by positivity)
            linarith only [h2, hN4_bd]
          linarith only [hrt_k, h2k_12, h12_32, h32V]
        have hmul : (V d l : ℝ) ^ (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) = (V d l : ℝ) := by
          rw [← Real.rpow_add hV_pos]; norm_num
        nlinarith only [h2k, hmul, Real.rpow_nonneg hV_pos.le (1 / 2)]
      linarith only [hn0_le, h1, hm_ge_half]
    exact_mod_cast hR
  have ha_le_m : a_loc l + 1 ≤ m_cut := by
    have h1 : a_loc l + 1 ≤ n0 := by
      have hR : ((a_loc l + 1 : ℕ) : ℝ) ≤ (n0 : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        have h18 : Lr ^ (1 / 8 : ℝ) ≤ Lr :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num)).trans_eq (Real.rpow_one Lr)
        have h32 : Lr ^ (1 / 2 : ℝ) * Lr = Lr ^ (3 / 2 : ℝ) := by
          calc Lr ^ (1 / 2 : ℝ) * Lr = Lr ^ (1 / 2 : ℝ) * Lr ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = Lr ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hLr_pos]; congr 1; norm_num
        have hstep : Lr ^ (1 / 8 : ℝ) + 1 ≤ (1 / 2 : ℝ) * Lr ^ (3 / 2 : ℝ) := by
          nlinarith only [h18, h32, hLr12_ge256, hLr_ge]
        linarith only [ha_loc_le, hstep, h32V, hn0_ge_half]
      exact_mod_cast hR
    omega
  have hq_lo_n0 : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (n0 : ℝ)) := by
    have hn0_pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr (by omega)
    exact hq_lo_m.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 4 hn0_le_m))
  exact ⟨hPhi_a, hPhi_neff, hPhi_n0, hn0_ge_half, hn0_le, hm_le_δV, hm_ge_half, hm_le_V,
         hn0_ge16, h4n0_le_V, hq_lo_m, hn0_le_m, ha_le_m, hq_lo_n0⟩

private lemma wp_q3_bound {d l : ℕ} (hd : 3 ≤ d) {a M : ℝ}
    (ha_Q5 : β₀_Q5 d ≤ a) (ha_hi : a ≤ M) (hL_a : L₀_Q5 d a ≤ l + 3)
    (hl_10000 : 1000000 ≤ l) (hr_le : r_param d l ≤ l + 3)
    (hr_ge_2b : 2 * b0_coarse d M ≤ r_param d l)
    (hk_le_log : (k_param d l : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)))
    (hlog_le_Lr : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ ((l + 3 : ℕ) : ℝ))
    (hN4_bd : max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤
        ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (hLr12_ge256 : (256 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (hcp : CutPhiFacts d l a) :
    let k := k_param d l
    let C_phi_n : ℝ := (10 : ℝ) ^ (d - 2)
    let C_Q3_term : ℝ := 6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) * 2 +
        6 * C_win_up_cov d M * (C_phi_n + 1) + 2
    avg d l a (fun σ => |longFrac d l 0 (l + 3) (Nat.floor (Real.sqrt (V d l : ℝ))) σ - eta_L d l a|) ≤
      C_Q3_term / Real.sqrt (k : ℝ) := by
  intro k C_phi_n C_Q3_term
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  have hCw_pos : 0 < C_win_up_cov d M := C_win_up_cov_pos hd (by linarith)
  set Lr : ℝ := ((l + 3 : ℕ) : ℝ)
  change (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) at hk_le_log
  change Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Lr at hlog_le_Lr
  change max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤ Lr ^ (1 / 2 : ℝ) at hN4_bd
  change (256 : ℝ) ≤ Lr ^ (1 / 2 : ℝ) at hLr12_ge256
  have hLr_ge : (1000000 : ℝ) ≤ Lr := by dsimp only [Lr]; exact_mod_cast (show 1000000 ≤ l + 3 by omega)
  have hLr_pos : 0 < Lr := by linarith only [hLr_ge]
  have hLr2 : 1 ≤ Lr ^ 2 := by nlinarith only [hLr_ge]
  have hLr_le_L3 : Lr ≤ Lr ^ 3 := by nlinarith only [hLr_ge, hLr2]
  have hV_eq : (V d l : ℝ) = Lr ^ d := by unfold V; rw [Nat.cast_pow]
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hV_ge_L3 : Lr ^ 3 ≤ (V d l : ℝ) := by rw [hV_eq]; exact pow_le_pow_right₀ (by linarith only [hLr_ge]) hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set n0 : ℕ := Nat.floor (Real.sqrt (V d l : ℝ))
  set n_eff : ℕ := Nat.floor (Real.sqrt (n0 : ℝ))
  have hQ3 := avg_box_longFrac_abs_le_Q3 (r := l + 3) (n := n0) hd ha_Q5 ha_hi hL_a
    ((Nat.mul_le_mul_left 2 (b0_coarse_mono d ha_hi)).trans (hr_ge_2b.trans hr_le))
    le_rfl hcp.hn0_ge16 hcp.h4n0_le_V hcp.hq_lo_n0 0
  have h1 : Lr ^ (1 - (d : ℝ) / 2) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hneg : Lr ^ (1 - (d : ℝ) / 2) ≤ Lr ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by linarith only [hd3])
    have hinv : Lr ^ (-(1 / 2 : ℝ)) = 1 / Lr ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg hLr_pos.le, inv_eq_one_div]
    have hrt_le : Real.sqrt (k : ℝ) ≤ Lr ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (hk_le_log.trans hlog_le_Lr)
    exact hneg.trans (hinv ▸ div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hrt_le)
  have h2 : (4 * (n0 : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : 4 * (n0 : ℝ) / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hV_pos hk_pos, one_mul]
      have h4k : 4 * (k : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) := by
        have h1' : 4 * (k : ℝ) ≤ Lr ^ (1 / 2 : ℝ) := by
          have hC : (4 : ℝ) ≤ max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) := le_trans (by nlinarith only [hd3]) (le_max_right _ _)
          have hlog1 : 1 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith only [hV_pos])
          have h2' := mul_le_mul hC (show (k : ℝ) ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 by nlinarith only [hk_le_log, hlog1]) hk_pos.le (by positivity)
          linarith only [h2', hN4_bd]
        have h2' : Lr ^ (1 / 2 : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hLr_pos.le (hLr_le_L3.trans hV_ge_L3) (by norm_num)
        linarith only [h1', h2']
      have hmul : (V d l : ℝ) ^ (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) = (V d l : ℝ) := by
        rw [← Real.rpow_add hV_pos]; norm_num
      calc 4 * (n0 : ℝ) * (k : ℝ) = (4 * (k : ℝ)) * (n0 : ℝ) := by ring
        _ ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul h4k hcp.hn0_le (Nat.cast_nonneg _) (by positivity)
        _ = (V d l : ℝ) := hmul
    have hr1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hr1
  have h3 : (4 * (n0 : ℝ)) / (V d l : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : (4 * (n0 : ℝ)) / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
      have hss := Real.sq_sqrt (by positivity : 0 ≤ 4 * (n0 : ℝ) / (V d l : ℝ))
      rw [Real.sqrt_eq_rpow] at hss
      have h2sq : ((4 * (n0 : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ (1 / Real.sqrt (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      rw [hss, div_pow, one_pow, Real.sq_sqrt hk_pos.le] at h2sq
      exact h2sq
    have hrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := k_param_ge_16 d l; omega)
      nlinarith only [hk1, Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
    exact hsq.trans (div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hrt_le)
  have h4 : Real.exp (-Real.sqrt (n0 : ℝ)) ≤ 1 / Real.sqrt (k : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply div_le_div_of_nonneg_left zero_le_one hsqrtk_pos
    have h1' : Real.sqrt (k : ℝ) ≤ Real.sqrt (n0 : ℝ) := by
      apply Real.sqrt_le_sqrt
      have hkL : (k : ℝ) ≤ Lr := hk_le_log.trans hlog_le_Lr
      have hL32 : Lr ≤ (1 / 2 : ℝ) * Lr ^ (3 / 2 : ℝ) := by
        have h32 : Lr ^ (1 / 2 : ℝ) * Lr = Lr ^ (3 / 2 : ℝ) := by
          calc Lr ^ (1 / 2 : ℝ) * Lr = Lr ^ (1 / 2 : ℝ) * Lr ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = Lr ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hLr_pos]; congr 1; norm_num
        nlinarith only [h32, hLr12_ge256, hLr_ge]
      have h32V : Lr ^ (3 / 2 : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) := by
        have h3' : (Lr ^ 3) ^ (1 / 2 : ℝ) = Lr ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast Lr 3, ← Real.rpow_mul hLr_pos.le]; congr 1; norm_num
        rw [← h3']; exact Real.rpow_le_rpow (by positivity) hV_ge_L3 (by norm_num)
      linarith only [hkL, hL32, h32V, hcp.hn0_ge_half]
    linarith only [h1', Real.add_one_le_exp (Real.sqrt (n0 : ℝ))]
  have hsr_nn : 0 ≤ 6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) := by positivity
  have hCw_nn : 0 ≤ 6 * C_win_up_cov d M := by positivity
  have htermA : 6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) *
      (Lr ^ (1 - (d : ℝ) / 2) + (4 * (n0 : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ)) ≤
      6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) * 2 / Real.sqrt (k : ℝ) := by
    calc _ ≤ 6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) * (1 / Real.sqrt (k : ℝ) + 1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hsr_nn
      _ = _ := by ring
  have htermB : 6 * C_win_up_cov d M * (Φ_fn d (n_eff : ℝ) + (4 * (n0 : ℝ)) / (V d l : ℝ)) ≤
      6 * C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ) := by
    have hsum : Φ_fn d (n_eff : ℝ) + (4 * (n0 : ℝ)) / (V d l : ℝ) ≤ (C_phi_n + 1) / Real.sqrt (k : ℝ) := by
      have hring : (C_phi_n + 1) / Real.sqrt (k : ℝ) = C_phi_n / Real.sqrt (k : ℝ) + 1 / Real.sqrt (k : ℝ) := by ring
      have hPhi_n := hcp.hPhi_neff
      change Φ_fn d (n_eff : ℝ) ≤ C_phi_n / Real.sqrt (k : ℝ) at hPhi_n
      linarith only [hPhi_n, h3, hring]
    calc _ ≤ 6 * C_win_up_cov d M * ((C_phi_n + 1) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hCw_nn
      _ = _ := by ring
  have hring : C_Q3_term / Real.sqrt (k : ℝ) =
      6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) * 2 / Real.sqrt (k : ℝ) +
      6 * C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ) +
      2 * (1 / Real.sqrt (k : ℝ)) := by dsimp only [C_Q3_term]; ring
  unfold eta_L
  exact hQ3.trans (by linarith only [htermA, htermB, h4, hring])

private lemma wp_mid_win_bound {d l : ℕ} (hd : 3 ≤ d) {a M : ℝ}
    (ha_Q5 : β₀_Q5 d ≤ a) (ha_hi : a ≤ M) (hL_a : L₀_Q5 d a ≤ l + 3)
    (hcp : CutPhiFacts d l a) :
    let k := k_param d l
    let n0 : ℕ := Nat.floor (Real.sqrt (V d l : ℝ))
    let C_phi_n : ℝ := (10 : ℝ) ^ (d - 2)
    avg d l a (fun σ => (1 / (V d l : ℝ)) *
      ((Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ delta_param d l * (V d l : ℝ))).card : ℝ)) ≤
      C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ) := by
  intro k n0 C_phi_n
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  have hCw_pos : 0 < C_win_up_cov d M := C_win_up_cov_pos hd (by linarith only [ha16, ha_hi])
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  set m_cut : ℕ := m_cut_param d l
  have hrew : ∀ σ : Equiv.Perm (X d l),
      (1 / (V d l : ℝ)) *
        ((Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ delta_param d l * (V d l : ℝ))).card : ℝ) ≤
      (1 / (V d l : ℝ)) * ∑ v : X d l, if n0 ≤ len d l σ v ∧ len d l σ v ≤ m_cut then (1 : ℝ) else 0 := fun σ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ delta_param d l * (V d l : ℝ)) ⊆
        Finset.univ.filter (fun v : X d l => n0 ≤ len d l σ v ∧ len d l σ v ≤ m_cut) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨by omega, Nat.le_floor hv.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have h1 := (avg_mono d l a (by linarith only [ha16]) _ _ hrew).trans_eq (by rw [avg_mul_const, avg_sum])
  have h2 : ∀ v : X d l, avg d l a (fun σ => if n0 ≤ len d l σ v ∧ len d l σ v ≤ m_cut then (1 : ℝ) else 0) ≤
      C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ) := fun v => by
    have hw := prob_cycle_window_le hd ha_Q5 hL_a (by have := hcp.hn0_ge16; omega) hcp.hn0_le_m hcp.hm_le_V hcp.hq_lo_m v
    have hCw : C_win d a ≤ C_win_up_cov d M := C_win_le_up_cov hd ha16 ha_hi
    have hmV : (m_cut : ℝ) / (V d l : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ hV_pos]; exact hcp.hm_le_δV
    have hsum_le : Φ_fn d (n0 : ℝ) + (m_cut : ℝ) / (V d l : ℝ) ≤ (C_phi_n + 1) / Real.sqrt (k : ℝ) := by
      have hring_s : C_phi_n / Real.sqrt (k : ℝ) + 1 / Real.sqrt (k : ℝ) = (C_phi_n + 1) / Real.sqrt (k : ℝ) := by ring
      have hPhi_n0 := hcp.hPhi_n0
      change Φ_fn d (n0 : ℝ) ≤ C_phi_n / Real.sqrt (k : ℝ) at hPhi_n0
      linarith only [hPhi_n0, hmV, hring_s]
    calc _ ≤ C_win d a * (Φ_fn d (n0 : ℝ) + (m_cut : ℝ) / (V d l : ℝ)) := hw
      _ ≤ C_win_up_cov d M * ((C_phi_n + 1) / Real.sqrt (k : ℝ)) :=
          mul_le_mul hCw hsum_le (add_nonneg (Φ_fn_pos d (Nat.cast_nonneg _)).le (by positivity)) hCw_pos.le
      _ = C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ) := by ring
  calc _ ≤ (1 / (V d l : ℝ)) * ∑ _v : X d l, (C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => h2 v) (by positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hV_pos.ne', one_mul]

private lemma wp_mass_avg_le {d l r k n0 : ℕ} {a δ : ℝ} (ha0 : 0 ≤ a)
    (hr_le : r ≤ l + 3) (hkr : k ≤ r ^ d) :
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t => avg d l a (fun σ =>
        |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l a|)) ≤
    (k : ℝ) * (n0 : ℝ) / (V d l : ℝ) +
    avg d l a (fun σ => (1 / (V d l : ℝ)) *
      ((Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ)) +
    (1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => avg d l a (fun σ =>
      (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
        ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) +
    avg d l a (fun σ => |longFrac d l 0 (l + 3) n0 σ - eta_L d l a|) := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr_le hkr)
  have hpt_mass : ∀ (z : X d l) (t : BoxInj d l r k) (σ : Equiv.Perm (X d l)),
      |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l a| ≤
      (k : ℝ) * (n0 : ℝ) / (V d l : ℝ) +
      (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ) +
      (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
        ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ) +
      |longFrac d l 0 (l + 3) n0 σ - eta_L d l a| := fun z t σ => by
    have h1 := abs_sub_le (cutMass σ (shiftedCut t z) (shiftedCut_injective t z))
      (longFrac d l 0 (l + 3) n0 σ) (eta_L d l a)
    have h2 := abs_cutMass_sub_longFrac_le σ (shiftedCut t z) (shiftedCut_injective t z) (n₀ := n0) (δ := δ)
    exact h1.trans (add_le_add h2 le_rfl)
  have hper_z : ∀ z : X d l,
      boxInjAvg d l r k (fun t => avg d l a (fun σ =>
        |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l a|)) ≤
      ((k : ℝ) * (n0 : ℝ) / (V d l : ℝ) +
       avg d l a (fun σ => (1 / (V d l : ℝ)) *
         ((Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ)) +
       avg d l a (fun σ => |longFrac d l 0 (l + 3) n0 σ - eta_L d l a|)) +
      boxInjAvg d l r k (fun t => avg d l a (fun σ =>
        (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
          ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) := fun z => by
    unfold boxInjAvg
    calc (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k, _
        ≤ (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k,
            (((k : ℝ) * (n0 : ℝ) / (V d l : ℝ) +
              avg d l a (fun σ => (1 / (V d l : ℝ)) *
                ((Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ)) +
              avg d l a (fun σ => |longFrac d l 0 (l + 3) n0 σ - eta_L d l a|)) +
             avg d l a (fun σ => (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
                ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
          have h1 := avg_mono d l a ha0 _ _ (hpt_mass z t)
          rw [avg_add, avg_add, avg_add, avg_const] at h1
          exact h1.trans_eq (add_right_comm _ _ _)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
            ← mul_assoc, one_div_mul_cancel hBI_pos.ne', one_mul]
  calc (1 / (V d l : ℝ)) * ∑ z : X d l, _
      ≤ (1 / (V d l : ℝ)) * ∑ z : X d l,
          (((k : ℝ) * (n0 : ℝ) / (V d l : ℝ) +
            avg d l a (fun σ => (1 / (V d l : ℝ)) *
              ((Finset.univ.filter (fun v : X d l => n0 < len d l σ v ∧ (len d l σ v : ℝ) ≤ δ * (V d l : ℝ))).card : ℝ)) +
            avg d l a (fun σ => |longFrac d l 0 (l + 3) n0 σ - eta_L d l a|)) +
           boxInjAvg d l r k (fun t => avg d l a (fun σ =>
             (1 / (V d l : ℝ)) * ((Finset.univ.filter (fun v : X d l => δ * (V d l : ℝ) < (len d l σ v : ℝ) ∧
               ∀ j : Fin k, shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper_z z) (by positivity)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_add,
          ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul, add_right_comm]

private lemma wp_mass_bound {d l : ℕ} (hd : 3 ≤ d) {a M C_arc : ℝ}
    (ha_Q5 : β₀_Q5 d ≤ a) (ha_hi : a ≤ M) (hL_a : L₀_Q5 d a ≤ l + 3)
    (hl_10000 : 1000000 ≤ l) (hr_le : r_param d l ≤ l + 3) (hkr : k_param d l ≤ (r_param d l) ^ d)
    (hr_ge_2b : 2 * b0_coarse d M ≤ r_param d l)
    (hk_le_log : (k_param d l : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)))
    (hlog_le_Lr : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ ((l + 3 : ℕ) : ℝ))
    (hN4_bd : max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤
        ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (hLr12_ge256 : (256 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (hcp : CutPhiFacts d l a)
    (huncut_large_bd : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
        avg d l a (fun σ =>
          (1 / (V d l : ℝ)) *
            ((Finset.univ.filter (fun v : X d l => delta_param d l * (V d l : ℝ) < (len d l σ v : ℝ) ∧
              ∀ j : Fin (k_param d l), shiftedCut t z j ∉ cycleFinset σ v)).card : ℝ))) ≤
      (2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k_param d l : ℝ)) :
    let r := r_param d l
    let k := k_param d l
    let C_phi_n : ℝ := (10 : ℝ) ^ (d - 2)
    let C_Q3_term : ℝ := 6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) * 2 +
        6 * C_win_up_cov d M * (C_phi_n + 1) + 2
    let C_mass : ℝ := 1 + C_win_up_cov d M * (C_phi_n + 1) +
        2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2 + C_Q3_term
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l a|)) ≤
      C_mass / Real.sqrt (k : ℝ) := by
  intro r k C_phi_n C_Q3_term C_mass
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  set Lr : ℝ := ((l + 3 : ℕ) : ℝ)
  have hQ3_le : avg d l a (fun σ => |longFrac d l 0 (l + 3) (Nat.floor (Real.sqrt (V d l : ℝ))) σ - eta_L d l a|) ≤
      C_Q3_term / Real.sqrt (k : ℝ) :=
    wp_q3_bound hd ha_Q5 ha_hi hL_a hl_10000 hr_le hr_ge_2b hk_le_log hlog_le_Lr hN4_bd hLr12_ge256 hcp
  have hmid_win : avg d l a (fun σ => (1 / (V d l : ℝ)) *
      ((Finset.univ.filter (fun v : X d l => Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ v ∧
        (len d l σ v : ℝ) ≤ delta_param d l * (V d l : ℝ))).card : ℝ)) ≤
      C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ) :=
    wp_mid_win_bound hd ha_Q5 ha_hi hL_a hcp
  change (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) at hk_le_log
  change max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 ≤ Lr ^ (1 / 2 : ℝ) at hN4_bd
  have hLr_ge : (1000000 : ℝ) ≤ Lr := by dsimp only [Lr]; exact_mod_cast (show 1000000 ≤ l + 3 by omega)
  have hLr_pos : 0 < Lr := by linarith only [hLr_ge]
  have hLr2 : 1 ≤ Lr ^ 2 := by nlinarith only [hLr_ge]
  have hLr_le_L3 : Lr ≤ Lr ^ 3 := by nlinarith only [hLr_ge, hLr2]
  have hV_eq : (V d l : ℝ) = Lr ^ d := by unfold V; rw [Nat.cast_pow]
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hV_ge_L3 : Lr ^ 3 ≤ (V d l : ℝ) := by rw [hV_eq]; exact pow_le_pow_right₀ (by linarith only [hLr_ge]) hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set n0 : ℕ := Nat.floor (Real.sqrt (V d l : ℝ))
  have hkn0_V : (k : ℝ) * (n0 : ℝ) / (V d l : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : (k : ℝ) * (n0 : ℝ) / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hV_pos hk_pos, one_mul]
      have hk2 : (k : ℝ) ^ 2 ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) := by
        have hC : (1 : ℝ) ≤ max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2) := le_trans (by nlinarith only [hd3]) (le_max_right _ _)
        have h1 : (k : ℝ) ^ 2 ≤ Lr ^ (1 / 2 : ℝ) := by
          have h2 := mul_le_mul hC (pow_le_pow_left₀ hk_pos.le hk_le_log 2) (sq_nonneg _) (by positivity)
          linarith only [h2, hN4_bd]
        have h2 : Lr ^ (1 / 2 : ℝ) ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hLr_pos.le (hLr_le_L3.trans hV_ge_L3) (by norm_num)
        linarith only [h1, h2]
      have hmul : (V d l : ℝ) ^ (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) = (V d l : ℝ) := by
        rw [← Real.rpow_add hV_pos]; norm_num
      calc (k : ℝ) * (n0 : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 * (n0 : ℝ) := by ring
        _ ≤ (V d l : ℝ) ^ (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hk2 hcp.hn0_le (Nat.cast_nonneg _) (by positivity)
        _ = (V d l : ℝ) := hmul
    have hrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := k_param_ge_16 d l; omega)
      nlinarith only [hk1, Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
    exact hsq.trans (div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hrt_le)
  have havg_tot := wp_mass_avg_le (r := r) (k := k) (n0 := n0) (δ := delta_param d l) (a := a)
    (by linarith only [ha16]) hr_le hkr
  have hring : C_mass / Real.sqrt (k : ℝ) =
      1 / Real.sqrt (k : ℝ) + C_win_up_cov d M * (C_phi_n + 1) / Real.sqrt (k : ℝ) +
      (2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2) / Real.sqrt (k : ℝ) + C_Q3_term / Real.sqrt (k : ℝ) := by
    dsimp only [C_mass]; ring
  exact havg_tot.trans ((add_le_add (add_le_add (add_le_add hkn0_V hmid_win) huncut_large_bd) hQ3_le).trans_eq hring.symm)

open Classical in
private lemma wp_eff_bad_bound {d l : ℕ} (hd : 3 ≤ d) {a M C_arc : ℝ}
    (ha_Q5 : β₀_Q5 d ≤ a) (ha_hi : a ≤ M) (hL_a : L₀_Q5 d a ≤ l + 3)
    (hr_le : r_param d l ≤ l + 3) (hkr : k_param d l ≤ (r_param d l) ^ d)
    (hk_le_log : (k_param d l : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)))
    (hN2_bd : max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) *
        (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
    (harc_z : ∀ z : X d l, avg d l a (arcDiscrep d l (r_param d l) z) ≤
      C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k_param d l : ℝ))
    (hcp : CutPhiFacts d l a) :
    let r := r_param d l
    let k := k_param d l
    let C_phi_a : ℝ := (16 * (d : ℝ)) ^ (d - 2)
    let C_eff : ℝ := (16 * (d : ℝ) + 6) * C_win_up_cov d M * (C_phi_a + 1) + 8 +
        2 * (4 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 4)
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ =>
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if isEffEdge d l (a_loc l) σ e ∧
              ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                             edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
            then (1 : ℝ) else 0)) ≤ C_eff / Real.sqrt (k : ℝ) := by
  intro r k C_phi_a C_eff
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  have hCw_pos : 0 < C_win_up_cov d M := C_win_up_cov_pos hd (by linarith only [ha16, ha_hi])
  set Lr : ℝ := ((l + 3 : ℕ) : ℝ)
  change (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) at hk_le_log
  change max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) *
      (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 ≤ Lr ^ (1 / 4 : ℝ) at hN2_bd
  have hLr_pos : 0 < Lr := by dsimp only [Lr]; positivity
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set δ := delta_param d l
  set m_cut := m_cut_param d l
  have hδ_pos : 0 < δ := by unfold δ delta_param; positivity
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_le : δ / 2 ≤ (m_cut : ℝ) / (V d l : ℝ) := by
    rw [le_div_iff₀ hV_pos]; linarith only [hcp.hm_ge_half]
  have h1 := prob_eff_edge_bad_le hd (by have := r_param_ge_4 d l; omega) hr_le hkr ha_Q5 hL_a
    hcp.ha_le_m hcp.hm_le_V hcp.hq_lo_m hδ2_pos hδ2_le
  have hCw_le : C_win d a ≤ C_win_up_cov d M := C_win_le_up_cov hd ha16 ha_hi
  have hmV_le : (m_cut : ℝ) / (V d l : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    rw [div_le_iff₀ hV_pos]; exact hcp.hm_le_δV
  have hterm1 : (16 * (d : ℝ) + 6) * C_win d a * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (m_cut : ℝ) / (V d l : ℝ)) ≤
      (16 * (d : ℝ) + 6) * C_win_up_cov d M * (C_phi_a + 1) / Real.sqrt (k : ℝ) := by
    have hsum_le : Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (m_cut : ℝ) / (V d l : ℝ) ≤ (C_phi_a + 1) / Real.sqrt (k : ℝ) := by
      have hring : C_phi_a / Real.sqrt (k : ℝ) + 1 / Real.sqrt (k : ℝ) = (C_phi_a + 1) / Real.sqrt (k : ℝ) := by ring
      linarith only [hcp.hPhi_a, hmV_le, hring]
    calc _ ≤ ((16 * (d : ℝ) + 6) * C_win_up_cov d M) * ((C_phi_a + 1) / Real.sqrt (k : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCw_le (by positivity)) hsum_le
            (add_nonneg (Φ_fn_pos d (Nat.cast_nonneg _)).le (by positivity)) (by positivity)
      _ = _ := by ring
  have hterm2 : Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) ≤ 1 / Real.sqrt (k : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply div_le_div_of_nonneg_left zero_le_one hsqrtk_pos
    have hle : Real.sqrt (k : ℝ) ≤ ((a_loc l + 1 : ℕ) : ℝ) := by
      have hk_Lr : (k : ℝ) ≤ Lr ^ (1 / 4 : ℝ) := by
        have hC : (1 : ℝ) ≤ max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) :=
          le_trans (by nlinarith only [hd3]) (le_max_left _ _)
        have hlog1 : 1 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith only [hV_pos])
        have hlog2 : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 := by nlinarith only [hlog1]
        have h2 : (k : ℝ) ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 := by nlinarith only [hk_le_log, hlog1, hlog2]
        have h3 := mul_le_mul hC h2 hk_pos.le (by positivity)
        linarith only [h3, hN2_bd]
      have hrt : Real.sqrt (k : ℝ) ≤ Lr ^ (1 / 8 : ℝ) := by
        have hsq : (Real.sqrt (k : ℝ)) ^ 2 ≤ (Lr ^ (1 / 8 : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt hk_pos.le, ← Real.rpow_natCast (Lr ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hLr_pos.le,
            show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num]
          exact hk_Lr
        have hr1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hLr_pos.le _)] at hr1
      push_cast
      have hfl : Lr ^ (1 / 8 : ℝ) < (Nat.floor (Lr ^ (1 / 8 : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hge : (Nat.floor (Lr ^ (1 / 8 : ℝ)) : ℝ) ≤ (a_loc l : ℝ) := by unfold a_loc; exact_mod_cast le_max_right 4 _
      linarith only [hrt, hfl, hge]
    linarith only [hle, Real.add_one_le_exp ((a_loc l + 1 : ℕ) : ℝ)]
  have hterm3 : (2 / (δ / 2)) * ((1 / (V d l : ℝ)) * ∑ z : X d l, avg d l a (arcDiscrep d l r z)) ≤
      4 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / Real.sqrt (k : ℝ) := by
    have havg_arc : (1 / (V d l : ℝ)) * ∑ z : X d l, avg d l a (arcDiscrep d l r z) ≤
        C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ) := by
      calc _ ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, (C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => harc_z z) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
              one_div_mul_cancel hV_pos.ne', one_mul]
    have h4eq : 2 / (δ / 2) = 4 * Real.sqrt (k : ℝ) := by unfold δ delta_param; field_simp [hsqrtk_pos.ne']; ring
    rw [h4eq]
    have hdiv : Real.sqrt (k : ℝ) / (k : ℝ) = 1 / Real.sqrt (k : ℝ) := by
      rw [div_eq_div_iff hk_pos.ne' hsqrtk_pos.ne', one_mul, Real.mul_self_sqrt hk_pos.le]
    calc 4 * Real.sqrt (k : ℝ) * ((1 / (V d l : ℝ)) * ∑ z : X d l, avg d l a (arcDiscrep d l r z))
        ≤ 4 * Real.sqrt (k : ℝ) * (C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left havg_arc (by positivity)
      _ = 4 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) * (Real.sqrt (k : ℝ) / (k : ℝ)) := by ring
      _ = 4 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) * (1 / Real.sqrt (k : ℝ)) := by rw [hdiv]
      _ = 4 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / Real.sqrt (k : ℝ) := by ring
  have hterm4 : Real.exp (-((k : ℝ) * (δ / 2) / 2)) ≤ 4 / Real.sqrt (k : ℝ) := by
    have hdiv : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
      rw [div_eq_iff hsqrtk_pos.ne', Real.mul_self_sqrt hk_pos.le]
    have heq : (k : ℝ) * (δ / 2) / 2 = Real.sqrt (k : ℝ) / 4 := by
      unfold δ delta_param
      calc (k : ℝ) * (1 / Real.sqrt (k : ℝ) / 2) / 2 = ((k : ℝ) / Real.sqrt (k : ℝ)) / 4 := by ring
        _ = Real.sqrt (k : ℝ) / 4 := by rw [hdiv]
    rw [heq, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hsqrtk_pos, one_mul]
    linarith only [Real.add_one_le_exp (Real.sqrt (k : ℝ) / 4)]
  have hring : C_eff / Real.sqrt (k : ℝ) =
      (16 * (d : ℝ) + 6) * C_win_up_cov d M * (C_phi_a + 1) / Real.sqrt (k : ℝ) +
      8 * (1 / Real.sqrt (k : ℝ)) +
      2 * (4 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / Real.sqrt (k : ℝ) + 4 / Real.sqrt (k : ℝ)) := by
    dsimp only [C_eff]; ring
  exact h1.trans (by linarith [hterm1, hterm2, hterm3, hterm4, hring])

end Helpers

section BundledSpec

/-- Existence of `b_0 ≥ β₀_Q5 d + 1` and uniform constants `(C_p, c_lam_lo, N_p)` realizing
`WindowParamsSpec` for all `M > b_0`, `l ≥ N_p`, and `a ∈ [b_0, M]`. -/
theorem exists_window_params_spec {d : ℕ} (hd : 3 ≤ d) :
    ∃ b_0 : ℝ, β₀_Q5 d + 1 ≤ b_0 ∧ ∀ {M : ℝ}, b_0 < M →
      ∃ C_p c_lam_lo : ℝ, ∃ N_p : ℕ, 0 < C_p ∧ 0 < c_lam_lo ∧ c_lam_lo ≤ 1 ∧
        ∀ (l : ℕ) (a : ℝ), N_p ≤ l → b_0 ≤ a → a ≤ M →
          WindowParamsSpec d l hd a M C_p c_lam_lo := by
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  obtain ⟨b_arc, hb_arc1, harc_all⟩ := avg_arcDiscrep_uniform_bound hd
  refine ⟨max (β₀_Q5 d + 1) b_arc, le_max_left _ _, ?_⟩
  intro M hM_big
  have hM : β₀_Q5 d + 1 < M := lt_of_le_of_lt (le_max_left _ _) hM_big
  have hM_arc : b_arc < M := lt_of_le_of_lt (le_max_right _ _) hM_big
  have hM16 : 16 < M := lt_of_le_of_lt (by linarith [sixteen_le_β₀_Q5 d]) hM
  obtain ⟨C_arc0, hCarc0_pos, harc_bd⟩ := harc_all M hM_arc
  obtain ⟨c_lam, N_lam, hclam_pos, hclam_le1, hlam_spec⟩ := lambda_L_bounds hd hM
  set C_arc : ℝ := max 1 C_arc0
  have hCarc_pos : 0 < C_arc := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set α_r : ℝ := 4 / ((d : ℝ) + 2)
  set α_k : ℝ := ((d : ℝ) - 2) / ((d : ℝ) + 2)
  have hαr_pos : 0 < α_r := div_pos (by norm_num) (by linarith)
  have hαk_pos : 0 < α_k := div_pos (by linarith) (by linarith)
  have hα_sum : α_r + α_k = 1 := by dsimp only [α_r, α_k]; field_simp [(by linarith : (d : ℝ) + 2 ≠ 0)]; ring
  have hαk_eq : α_k = 2 * chi_exp d := by unfold chi_exp; dsimp only [α_k]; field_simp [(by linarith : (d : ℝ) + 2 ≠ 0)]
  have hcrk_pos : 0 < c_rk d := c_rk_pos hd
  set c_lam_lo : ℝ := c_lam / 2
  have hclam_lo_pos : 0 < c_lam_lo := by positivity
  have hclam_lo_le1 : c_lam_lo ≤ 1 := by dsimp only [c_lam_lo]; linarith
  set C_Z : ℝ := Real.sqrt 2 * (c_rk d) ^ (-chi_exp d)
  set C_w : ℝ := 2 * (C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2)
  set C_unc : ℝ := 1 + 2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2
  set C_phi_a : ℝ := (16 * (d : ℝ)) ^ (d - 2)
  set C_phi_n : ℝ := (10 : ℝ) ^ (d - 2)
  set C_Q3_term : ℝ := 6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) * 2 +
      6 * C_win_up_cov d M * (C_phi_n + 1) + 2
  set C_mass : ℝ := 1 + C_win_up_cov d M * (C_phi_n + 1) +
      2 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 2 + C_Q3_term
  set C_eff : ℝ := (16 * (d : ℝ) + 6) * C_win_up_cov d M * (C_phi_a + 1) + 8 +
      2 * (4 * C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) + 4)
  set C_p : ℝ := max (max (max C_Z C_w) (max (Real.sqrt C_w) C_unc)) (max C_mass C_eff)
  have hCp_pos : 0 < C_p :=
    lt_of_lt_of_le (by dsimp only [C_Z]; positivity) ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  let base_min : ℝ := max (max (max 16 (4 / c_lam)) (2 * (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2))
      ((2 * b0_coarse d M : ℕ) : ℝ)
  let Z_min : ℝ := max (max (1 / c_rk d) (base_min ^ (1 / min α_r α_k) / c_rk d))
      ((16 * (d : ℝ)) ^ (d - 2) + (2 / c_lam) ^ 2 + 100)
  obtain ⟨N1, hN1⟩ := exists_N_Z_fn_ge d hd Z_min
  obtain ⟨N2, hN2⟩ := exists_N_log_pow_le_rpow d hd
    (max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3))) 3 (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N3, hN3⟩ := exists_N_pow_le_two_pow_quarter
    ((5 : ℝ) ^ d * Real.exp (2 * (d : ℝ) * M) * (2 * (d : ℝ) + 1)) (d + 1)
  obtain ⟨N4, hN4⟩ := exists_N_log_pow_le_rpow d hd
    (max (64 * (5 : ℝ) ^ d) (64 * (d : ℝ) ^ 2)) 2 (by norm_num : (0 : ℝ) < 1 / 2)
  let N_p : ℕ := max (max (max N1 N2) (max N3 N4))
    (max (max N_lam (L₀_Q5 d M)) (max (Nat.ceil ((4 * B_boot d M * (k_boot d M : ℝ) + 100) ^ 2) + 1) 1000000))
  refine ⟨C_p, c_lam_lo, N_p, hCp_pos, hclam_lo_pos, hclam_lo_le1, ?_⟩
  intro l a hl ha_lo_big ha_hi
  have ha_lo : β₀_Q5 d + 1 ≤ a := le_trans (le_max_left _ _) ha_lo_big
  have ha_arc : b_arc ≤ a := le_trans (le_max_right _ _) ha_lo_big
  have ha_Q5 : β₀_Q5 d ≤ a := by linarith
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  have hl1 : N1 ≤ l := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hl
  have hl2 : N2 ≤ l := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hl
  have hl3 : N3 ≤ l := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hl
  have hl4 : N4 ≤ l := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hl
  have hl_lam : N_lam ≤ l := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hl
  have hl_L0 : L₀_Q5 d M ≤ l + 3 := by
    have : L₀_Q5 d M ≤ l := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hl; omega
  have hl_10000 : 1000000 ≤ l := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hl
  have hl_Bk : Nat.ceil ((4 * B_boot d M * (k_boot d M : ℝ) + 100) ^ 2) + 1 ≤ l :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hl
  have hL_a : L₀_Q5 d a ≤ l + 3 := (L₀_Q5_mono_cov d (by linarith) ha_hi).trans hl_L0
  set Lr : ℝ := ((l + 3 : ℕ) : ℝ)
  have hLr_ge : (1000000 : ℝ) ≤ Lr := by dsimp only [Lr]; exact_mod_cast (show 1000000 ≤ l + 3 by omega)
  have hLr_pos : 0 < Lr := by linarith
  have hV_eq : (V d l : ℝ) = Lr ^ d := by unfold V; rw [Nat.cast_pow]
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hV_ge_L3 : Lr ^ 3 ≤ (V d l : ℝ) := by rw [hV_eq]; exact pow_le_pow_right₀ (by linarith) hd
  have hV_ge_ee : Real.exp (Real.exp 1) ≤ (V d l : ℝ) := by
    have h1 : Real.exp (Real.exp 1) ≤ 100 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr he
        _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
        _ ≤ 100 := by norm_num
    have h2 : (1000000 : ℝ) ^ 3 ≤ (V d l : ℝ) := (pow_le_pow_left₀ (by norm_num) hLr_ge 3).trans hV_ge_L3
    linarith
  set ZV : ℝ := Z_fn (V d l : ℝ)
  have hZV_ge : Z_min ≤ ZV := hN1 l hl1
  have hZV_pos : 0 < ZV := Z_fn_pos (Nat.cast_nonneg _)
  have hZV_ge100 : 100 ≤ ZV := by
    have h100 : (100 : ℝ) ≤ (16 * (d : ℝ)) ^ (d - 2) + (2 / c_lam) ^ 2 + 100 := by
      have h1 : (0 : ℝ) ≤ (16 * (d : ℝ)) ^ (d - 2) := by positivity
      have h2 : (0 : ℝ) ≤ (2 / c_lam) ^ 2 := by positivity
      linarith
    exact (h100.trans (le_max_right _ _)).trans hZV_ge
  have hcZ_ge1 : 1 ≤ c_rk d * ZV := by
    have h1 : 1 / c_rk d ≤ ZV := ((le_max_left _ _).trans (le_max_left _ _)).trans hZV_ge
    rw [div_le_iff₀ hcrk_pos] at h1; linarith
  have hcZ_pos : 0 < c_rk d * ZV := by linarith
  set r := r_param d l
  set k := k_param d l
  have hbase_ge : ∀ {γ : ℝ}, min α_r α_k ≤ γ → base_min ≤ (c_rk d * ZV) ^ γ := by
    intro γ hγ
    have hmin_pos : 0 < min α_r α_k := lt_min hαr_pos hαk_pos
    have hbase_nn : 0 ≤ base_min := by
      dsimp only [base_min]; exact le_trans (by norm_num) (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    have h1 : base_min ^ (1 / min α_r α_k) / c_rk d ≤ ZV :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hZV_ge
    have h2 : base_min ^ (1 / min α_r α_k) ≤ c_rk d * ZV := by
      rw [div_le_iff₀ hcrk_pos] at h1; linarith
    have hr1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) h2 hmin_pos.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hmin_pos.ne', Real.rpow_one] at hr1
    exact hr1.trans (Real.rpow_le_rpow_of_exponent_le hcZ_ge1 hγ)
  have hr_pow_ge16 : (16 : ℝ) ≤ (c_rk d * ZV) ^ α_r :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (hbase_ge (min_le_left _ _))
  have hk_pow_ge16 : (16 : ℝ) ≤ (c_rk d * ZV) ^ α_k :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (hbase_ge (min_le_right _ _))
  have hk_pow_ge_clam : 4 / c_lam ≤ (c_rk d * ZV) ^ α_k :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (hbase_ge (min_le_right _ _))
  have hk_pow_ge_Bk : 2 * (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 ≤ (c_rk d * ZV) ^ α_k :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (hbase_ge (min_le_right _ _))
  have hr_eq_fl : r = Nat.floor ((c_rk d * ZV) ^ α_r) := by
    unfold r r_param; exact max_eq_right (le_trans (by norm_num) (Nat.le_floor hr_pow_ge16))
  have hk_eq_fl : k = Nat.floor ((c_rk d * ZV) ^ α_k) := by
    unfold k k_param; exact max_eq_right (Nat.le_floor hk_pow_ge16)
  have hr_le_pow : (r : ℝ) ≤ (c_rk d * ZV) ^ α_r := by rw [hr_eq_fl]; exact Nat.floor_le (by positivity)
  have hk_le_pow : (k : ℝ) ≤ (c_rk d * ZV) ^ α_k := by rw [hk_eq_fl]; exact Nat.floor_le (by positivity)
  have hr_ge_half : (1 / 2 : ℝ) * (c_rk d * ZV) ^ α_r ≤ (r : ℝ) := by
    rw [hr_eq_fl]; linarith [Nat.lt_floor_add_one ((c_rk d * ZV) ^ α_r)]
  have hk_ge_half : (1 / 2 : ℝ) * (c_rk d * ZV) ^ α_k ≤ (k : ℝ) := by
    rw [hk_eq_fl]; linarith [Nat.lt_floor_add_one ((c_rk d * ZV) ^ α_k)]
  have hrk_Z : (r : ℝ) * (k : ℝ) ≤ c_rk d * ZV := by
    calc (r : ℝ) * (k : ℝ) ≤ (c_rk d * ZV) ^ α_r * (c_rk d * ZV) ^ α_k :=
          mul_le_mul hr_le_pow hk_le_pow (Nat.cast_nonneg _) (by positivity)
      _ = (c_rk d * ZV) ^ (α_r + α_k) := (Real.rpow_add hcZ_pos _ _).symm
      _ = c_rk d * ZV := by rw [hα_sum, Real.rpow_one]
  have hr_ge_2b : 2 * b0_coarse d M ≤ r := by
    have h1 : ((2 * b0_coarse d M : ℕ) : ℝ) ≤ (c_rk d * ZV) ^ α_r :=
      (le_max_right _ _).trans (hbase_ge (min_le_left _ _))
    rw [hr_eq_fl]; exact Nat.le_floor h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := r_param_ge_4 d l; omega)
  have hkr : k ≤ r ^ d := by
    have hR : (k : ℝ) ≤ (r : ℝ) ^ d := by
      have hhalf_ge : (c_rk d * ZV) ^ (α_r / 2) ≤ (r : ℝ) := by
        have h4 : (2 : ℝ) ≤ (c_rk d * ZV) ^ (α_r / 2) := by
          have hsq : ((c_rk d * ZV) ^ (α_r / 2)) ^ 2 = (c_rk d * ZV) ^ α_r := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hcZ_pos.le]; congr 1; push_cast; ring
          have hnn := Real.rpow_nonneg hcZ_pos.le (α_r / 2)
          nlinarith only [hsq, hr_pow_ge16, hnn]
        have hmul : (c_rk d * ZV) ^ (α_r / 2) * (c_rk d * ZV) ^ (α_r / 2) = (c_rk d * ZV) ^ α_r := by
          rw [← Real.rpow_add hcZ_pos]; congr 1; ring
        have h2le : 2 * (c_rk d * ZV) ^ (α_r / 2) ≤ (c_rk d * ZV) ^ α_r := by
          rw [← hmul]; exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hcZ_pos.le _)
        linarith only [hr_ge_half, h2le]
      have hpow_le : (c_rk d * ZV) ^ α_k ≤ (r : ℝ) ^ d := by
        have hexp : α_k ≤ (d : ℝ) * (α_r / 2) := by
          dsimp only [α_k, α_r]
          rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by linarith only [hd3]) (by linarith only [hd3])]
          nlinarith only [hd3]
        calc (c_rk d * ZV) ^ α_k ≤ (c_rk d * ZV) ^ ((d : ℝ) * (α_r / 2)) :=
              Real.rpow_le_rpow_of_exponent_le hcZ_ge1 hexp
          _ = ((c_rk d * ZV) ^ (α_r / 2)) ^ d := by
              rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hcZ_pos.le, mul_comm (α_r / 2) (d : ℝ)]
          _ ≤ (r : ℝ) ^ d := pow_le_pow_left₀ (Real.rpow_nonneg hcZ_pos.le _) hhalf_ge d
      exact hk_le_pow.trans hpow_le
    exact_mod_cast hR
  have hlogV_nn : 0 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) :=
    Real.log_nonneg (by linarith [Real.exp_one_gt_d9, hV_pos])
  have hZV_le_log : ZV ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := Z_fn_le_log (Nat.cast_nonneg _)
  have hcZ_le_log : c_rk d * ZV ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
    have hcrk1 : c_rk d ≤ 1 := by unfold c_rk; rw [div_le_one (by positivity)]; linarith only [hd3]
    calc c_rk d * ZV ≤ 1 * ZV := mul_le_mul_of_nonneg_right hcrk1 hZV_pos.le
      _ = ZV := one_mul _
      _ ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := hZV_le_log
  have hk_le_log : (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
    have h1 : (k : ℝ) ≤ (r : ℝ) * (k : ℝ) :=
      le_mul_of_one_le_left hk_pos.le (by exact_mod_cast (show 1 ≤ r by have := r_param_ge_4 d l; omega))
    linarith only [h1, hrk_Z, hcZ_le_log]
  have hN2_bd := hN2 l hl2
  have hN3_bd := hN3 l hl3
  have hN4_bd := hN4 l hl4
  have hlog_le_Lr : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Lr := by
    have h1 : (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 ≤ Lr ^ (1 / 4 : ℝ) := by
      have hC1 : 1 ≤ max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) :=
        le_trans (by nlinarith only [hd3]) (le_max_left _ _)
      have h2 := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hlogV_nn 3)
      have hN2' : max (4 * (d : ℝ) ^ 2) (max (16 * B_boot d M * (k_boot d M : ℝ)) (64 * (d : ℝ) ^ 3)) *
          (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 ≤ Lr ^ (1 / 4 : ℝ) := hN2_bd
      linarith only [h2, hN2']
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := Real.log_le_log (Real.exp_pos 1) (by linarith only [hV_pos])
    have hLr14 : Lr ^ (1 / 4 : ℝ) ≤ Lr :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hLr_ge]) (by norm_num)).trans_eq (Real.rpow_one Lr)
    have hlog_sq : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 := by
      nlinarith only [hlog_ge1]
    nlinarith only [h1, hlog_ge1, hlog_sq, hLr14]
  have hr_le : r ≤ l + 3 := by
    have h1 : (r : ℝ) ≤ (r : ℝ) * (k : ℝ) :=
      le_mul_of_one_le_right hr_pos.le (by exact_mod_cast (show 1 ≤ k by have := k_param_ge_16 d l; omega))
    have hR : (r : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by
      have hlog' : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ ((l + 3 : ℕ) : ℝ) := hlog_le_Lr
      linarith only [h1, hrk_Z, hcZ_le_log, hlog']
    exact_mod_cast hR
  have hinv_sqrt_k : 1 / Real.sqrt (k : ℝ) ≤ C_Z * ZV ^ (-chi_exp d) := by
    have hsqrt_lb : (1 / Real.sqrt 2) * (c_rk d * ZV) ^ (chi_exp d) ≤ Real.sqrt (k : ℝ) := by
      have hsq : ((1 / Real.sqrt 2) * (c_rk d * ZV) ^ (chi_exp d)) ^ 2 ≤ (k : ℝ) := by
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hcZ_pos.le,
          show chi_exp d * (2 : ℕ) = α_k by push_cast; linarith only [hαk_eq]]
        simpa [one_div] using hk_ge_half
      have hr1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hr1
    have hpos_l : 0 < (1 / Real.sqrt 2) * (c_rk d * ZV) ^ (chi_exp d) := by positivity
    calc 1 / Real.sqrt (k : ℝ) ≤ 1 / ((1 / Real.sqrt 2) * (c_rk d * ZV) ^ (chi_exp d)) :=
          div_le_div_of_nonneg_left zero_le_one hpos_l hsqrt_lb
      _ = Real.sqrt 2 * ((c_rk d * ZV) ^ (chi_exp d))⁻¹ := by rw [one_div, mul_inv, one_div, inv_inv]
      _ = C_Z * ZV ^ (-chi_exp d) := by
          rw [Real.mul_rpow hcrk_pos.le hZV_pos.le, mul_inv,
            ← Real.rpow_neg hcrk_pos.le, ← Real.rpow_neg hZV_pos.le]
          dsimp only [C_Z]; ring
  have hsqrt_k_le : Real.sqrt (k : ℝ) ≤ ZV ^ (chi_exp d) := by
    have hcrk1 : c_rk d ≤ 1 := by unfold c_rk; rw [div_le_one (by positivity)]; linarith only [hd3]
    have hsq : (k : ℝ) ≤ (ZV ^ (chi_exp d)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hZV_pos.le,
        show chi_exp d * (2 : ℕ) = α_k by push_cast; linarith only [hαk_eq]]
      exact hk_le_pow.trans (Real.rpow_le_rpow hcZ_pos.le (by nlinarith only [hcrk1, hZV_pos]) hαk_pos.le)
    have hr1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Real.rpow_nonneg hZV_pos.le _)] at hr1
  have hr_arc_rate : (r : ℝ) ^ ((2 - (d : ℝ)) / 4) ≤ (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ) := by
    have hexp_pos : 0 < ((d : ℝ) - 2) / 4 := by linarith only [hd3]
    have hpow : (1 / 2 : ℝ) ^ (((d : ℝ) - 2) / 4) * (c_rk d * ZV) ^ α_k ≤ (r : ℝ) ^ (((d : ℝ) - 2) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hr_ge_half hexp_pos.le
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hcZ_pos.le _), ← Real.rpow_mul hcZ_pos.le] at h1
      have hprod : α_r * (((d : ℝ) - 2) / 4) = α_k := by dsimp only [α_r, α_k]; ring
      rwa [hprod] at h1
    have hneg : (r : ℝ) ^ ((2 - (d : ℝ)) / 4) = ((r : ℝ) ^ (((d : ℝ) - 2) / 4))⁻¹ := by
      rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
    have h2inv : ((1 / 2 : ℝ) ^ (((d : ℝ) - 2) / 4))⁻¹ = (2 : ℝ) ^ (((d : ℝ) - 2) / 4) := by
      rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
    rw [hneg, div_eq_mul_inv]
    have hinv := inv_anti₀ (by positivity) (le_trans (mul_le_mul_of_nonneg_left hk_le_pow (by positivity)) hpow)
    rw [mul_inv, h2inv] at hinv
    exact hinv
  have harc_z : ∀ z : X d l, avg d l a (arcDiscrep d l r z) ≤ C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ) := by
    intro z
    have h1 := harc_bd a ha_arc ha_hi l r z (by have := r_param_ge_4 d l; omega) hr_le
    calc avg d l a (arcDiscrep d l r z)
        ≤ C_arc0 * (r : ℝ) ^ ((2 - (d : ℝ)) / 4) := h1
      _ ≤ C_arc * ((2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ)) :=
          mul_le_mul (le_max_right 1 C_arc0) hr_arc_rate (Real.rpow_nonneg hr_pos.le _) hCarc_pos.le
      _ = C_arc * (2 : ℝ) ^ (((d : ℝ) - 2) / 4) / (k : ℝ) := by ring
  -- Call the modular helpers:
  have hgeom := wp_geom_ball hd ha_Q5 ha_hi hclam_pos hl_10000 hl_L0 hl_Bk hk_le_log
    hk_ge_half hk_pow_ge_clam hlog_le_Lr hN3_bd (hlam_spec l a hl_lam ha_lo ha_hi)
  have hovl := wp_ovl_and_q25 hd (by linarith only [ha16]) hl_10000 hr_le hkr hrk_Z hk_le_log
    hV_ge_ee hN2_bd hN4_bd hgeom.hLr12_ge256 hgeom.ha_loc_le hgeom.hR_le
  have h3V : 3 / (V d l : ℝ) ≤ 1 / (k : ℝ) := by
    rw [div_le_div_iff₀ hV_pos hk_pos, one_mul]
    have hLr2 : 3 ≤ Lr ^ 2 := by nlinarith only [hLr_ge]
    have h3L : 3 * Lr ≤ Lr ^ 3 := by nlinarith only [hLr_ge, hLr2]
    linarith only [hk_le_log, hlog_le_Lr, h3L, hV_ge_L3]
  obtain ⟨hwsq_bd, hsqrt_wsq_bd⟩ := wp_wsq_bounds hd (by linarith only [ha16]) hCarc_pos hr_le hkr h3V harc_z
  obtain ⟨huncut_large_bd, huncut_bd⟩ := wp_uncut_bounds hd (by linarith only [ha16]) hCarc_pos hr_le hkr harc_z
  have hcp := wp_phi_and_cuts hd ha_Q5 ha_hi hl_10000 hV_ge_ee hZV_ge100 hsqrt_k_le hk_le_log hlog_le_Lr
    hN4_bd hk_ge_half hk_pow_ge_Bk hgeom.hLr18_ge4 hgeom.hLr12_ge256 hgeom.ha_loc_le
  have hmass_bd := wp_mass_bound hd ha_Q5 ha_hi hL_a hl_10000 hr_le hkr hr_ge_2b hk_le_log hlog_le_Lr
    hN4_bd hgeom.hLr12_ge256 hcp huncut_large_bd
  have heff_bad_bd := wp_eff_bad_bound hd ha_Q5 ha_hi hL_a hr_le hkr hk_le_log hN2_bd harc_z hcp
  have hCZ_le : C_Z ≤ C_p := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCw_le : C_w ≤ C_p := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hsrCw_le : Real.sqrt C_w ≤ C_p := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCunc_le : C_unc ≤ C_p := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCmass_le : C_mass ≤ C_p := (le_max_left _ _).trans (le_max_right _ _)
  have hCeff_le : C_eff ≤ C_p := (le_max_right _ _).trans (le_max_right _ _)
  exact
    { hr_ge4 := r_param_ge_4 d l
      hr_le := hr_le
      hk_ge16 := k_param_ge_16 d l
      hkr := hkr
      hR_ge8 := R_ball_param_ge_8 l
      hfit := hgeom.hfit
      hinv_sqrt_k := hinv_sqrt_k.trans (mul_le_mul_of_nonneg_right hCZ_le (Real.rpow_nonneg hZV_pos.le _))
      hsqrt_k_le := hsqrt_k_le
      hlam_lo := hgeom.hlam_bounds.1
      hlam_hi := hgeom.hlam_bounds.2
      heta_lo := hgeom.heta_bounds.1
      heta_hi := hgeom.heta_bounds.2
      hQ25 := hovl.hQ25
      hwsq := hwsq_bd.trans (div_le_div_of_nonneg_right hCw_le hk_pos.le)
      hsqrt_wsq := hsqrt_wsq_bd.trans (div_le_div_of_nonneg_right hsrCw_le hsqrtk_pos.le)
      huncut := huncut_bd.trans (div_le_div_of_nonneg_right hCunc_le hsqrtk_pos.le)
      hmass := hmass_bd.trans (div_le_div_of_nonneg_right hCmass_le hsqrtk_pos.le)
      heff_bad := heff_bad_bd.trans (div_le_div_of_nonneg_right hCeff_le hsqrtk_pos.le)
      hball_err := hgeom.hball_err
      hball_ovl := hovl.hball_ovl
      horb_ovl := hovl.horb_ovl
      hcut_ovl := hovl.hcut_ovl
      hineff_shift := hovl.hineff_shift }

end BundledSpec

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
