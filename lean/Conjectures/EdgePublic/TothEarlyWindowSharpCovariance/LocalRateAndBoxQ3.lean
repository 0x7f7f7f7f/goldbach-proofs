import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRatePrep

/-!
# Local Effective Rate Lower Bound `lambda_L_bounds` and Box Variance Concentration Q3
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposure
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDirtyTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseGeometry
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDetours
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseCapacity
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrapBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceAssign
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceAvg
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail

section MacroDensityAndEffectiveRate

/-- Helper: given `i, j ∈ box d l 0 r₀` (`i ≠ j`) with `P(ah < len i ∧ ah < len j ∧ j ∉ cycle i) ≥ 3/64`,
conjugation along a short swap word from `j` to `i + e_0` gives a uniform positive lower bound on `lambda_L`. -/
private lemma lambda_L_lower_of_box_pair {d l r₀ : ℕ} (hd : 3 ≤ d) (hr0_hi : r₀ ≤ l + 3) {a : ℝ} (ha16 : 16 ≤ a)
    {i j : X d l} (hiB : i ∈ box d l 0 r₀) (hjB' : j ∈ box d l 0 r₀) (hne_ij : i ≠ j)
    (hij_prob : (3 / 64 : ℝ) ≤ avg d l a (fun σ =>
      if a_loc l < len d l σ i ∧ a_loc l < len d l σ j ∧ j ∉ cycleFinset σ i then (1 : ℝ) else 0)) :
    let k_max : ℕ := 2 * d * (r₀ + 1)
    let S_max : ℝ := 4 * (d : ℝ) ^ 2 * ((r₀ : ℝ) + 1)
    let u₀ : ℝ := 1 / (1000 * (S_max + 1))
    min (3 / 64 : ℝ) (((u₀ ^ k_max / (k_max.factorial : ℝ)) ^ 2) * (1 / 32)) ≤
      lambda_L d l (by omega) a := by
  classical
  intro k_max S_max u₀
  set ah := a_loc l
  have hu0_pos : 0 < u₀ := by positivity
  have hu0_le1 : u₀ ≤ 1 := by
    dsimp only [u₀]; rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ S_max by positivity]
  have h2u_le1 : 2 * u₀ ≤ 1 := by
    dsimp only [u₀]; rw [mul_one_div, div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ S_max by positivity]
  set y : X d l := i + NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩
  have hne_iy : i ≠ y := by
    have hne := edgePair_ne d l (i, ⟨0, by omega⟩)
    have hp2 : (edgePair d l (i, ⟨0, by omega⟩)).2 = y := by funext c; simp [edgePair, y, NearestArcPrep.eVecT]
    have hp1 : (edgePair d l (i, ⟨0, by omega⟩)).1 = i := rfl
    rwa [hp1, hp2] at hne
  have hlam_i : lambda_L d l (by omega) a =
      avg d l a (fun σ => if isEffEdge d l ah σ (i, ⟨0, by omega⟩) then (1 : ℝ) else 0) := by
    unfold lambda_L
    rw [← avg_translate d l a i (fun σ => if isEffEdge d l ah σ (i, ⟨0, by omega⟩) then (1 : ℝ) else 0)]
    apply congrArg (avg d l a); funext σ
    have hiff : isEffEdge d l ah ((Equiv.addRight i) * σ * (Equiv.addRight i)⁻¹) (i, ⟨0, by omega⟩) ↔
        isEffEdge d l ah σ (0, ⟨0, by omega⟩) := by
      unfold isEffEdge; dsimp only
      have hli : len d l ((Equiv.addRight i) * σ * (Equiv.addRight i)⁻¹) i = len d l σ 0 := by
        have := len_conj d l σ (Equiv.addRight i) 0; simpa [Equiv.coe_addRight] using this
      have hly : len d l ((Equiv.addRight i) * σ * (Equiv.addRight i)⁻¹) (i + NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩) =
          len d l σ (NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩) := by
        have := len_conj d l σ (Equiv.addRight i) (NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩)
        simpa [Equiv.coe_addRight, add_comm] using this
      have hiter : ∀ (k : ℕ) (v : X d l),
          (((Equiv.addRight i) * σ * (Equiv.addRight i)⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k] (v + i) =
          (σ : X d l → X d l)^[k] v + i := by
        intro k v; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp [Equiv.Perm.mul_apply, Equiv.coe_addRight]
      rw [hli, hly, zero_add]
      refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_))
      have hiter0 : (((Equiv.addRight i) * σ * (Equiv.addRight i)⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k] i =
          (σ : X d l → X d l)^[k] 0 + i := by simpa [zero_add] using hiter k 0
      have hitery : (((Equiv.addRight i) * σ * (Equiv.addRight i)⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k]
          (i + NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩) =
          (σ : X d l → X d l)^[k] (NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩) + i := by
        simpa [add_comm] using hiter k (NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩)
      rw [hiter0, hitery]
      exact and_congr
        ⟨fun h h0 => h (by rw [h0, add_comm]), fun h h0 => h (add_right_cancel (by rw [h0, add_comm]))⟩
        ⟨fun h h0 => h (by rw [h0, zero_add]), fun h h0 => h (add_right_cancel (by rw [h0, zero_add]))⟩
    by_cases h : isEffEdge d l ah σ (0, ⟨0, by omega⟩)
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
  rw [hlam_i]
  have hcycle_imp_eff : ∀ σ : Equiv.Perm (X d l),
      ah < len d l σ i ∧ ah < len d l σ y ∧ y ∉ cycleFinset σ i →
      isEffEdge d l ah σ (i, ⟨0, by omega⟩) := fun σ ⟨hi1, hy1, hnc⟩ => by
    unfold isEffEdge; dsimp only
    refine ⟨hi1, hy1, fun k _ _ => ⟨fun hit => hnc ?_, fun hit => hnc ?_⟩⟩
    · rw [mem_cycleFinset_iff_exists_iterate]; exact ⟨k, hit⟩
    · rw [mem_cycleFinset_iff_exists_iterate]
      obtain ⟨hpos, _, hper, _⟩ := len_spec d l σ y
      have hmod : (σ : X d l → X d l)^[k % len d l σ y] y = i := by
        have h1 : ∀ q_n : ℕ, (σ : X d l → X d l)^[q_n * len d l σ y] y = y := fun q_n => by
          induction q_n with
          | zero => rw [zero_mul]; rfl
          | succ q' ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
        have hd' : k = k % len d l σ y + (k / len d l σ y) * len d l σ y := by
          rw [add_comm, mul_comm]; exact (Nat.div_add_mod k (len d l σ y)).symm
        rw [hd', Function.iterate_add_apply, h1 (k / len d l σ y)] at hit
        exact hit
      refine ⟨len d l σ y - k % len d l σ y, ?_⟩
      rw [← hmod, ← Function.iterate_add_apply,
        show len d l σ y - k % len d l σ y + k % len d l σ y = len d l σ y by
          have := Nat.mod_lt k hpos; omega]
      exact hper
  by_cases hjy : j = y
  · have hij_y : (3 / 64 : ℝ) ≤ avg d l a (fun σ => if ah < len d l σ i ∧ ah < len d l σ y ∧ y ∉ cycleFinset σ i then (1 : ℝ) else 0) := by
      rwa [hjy] at hij_prob
    have hle : avg d l a (fun σ => if ah < len d l σ i ∧ ah < len d l σ y ∧ y ∉ cycleFinset σ i then (1 : ℝ) else 0) ≤
        avg d l a (fun σ => if isEffEdge d l ah σ (i, ⟨0, by omega⟩) then (1 : ℝ) else 0) :=
      avg_mono d l a (by linarith only [ha16]) _ _ fun σ => by
        by_cases h : ah < len d l σ i ∧ ah < len d l σ y ∧ y ∉ cycleFinset σ i
        · rw [if_pos h, if_pos (hcycle_imp_eff σ h)]
        · rw [if_neg h]; split_ifs <;> norm_num
    exact (min_le_left _ _).trans (hij_y.trans hle)
  · let P (σ : Equiv.Perm (X d l)) : Prop := ah < len d l σ i ∧ ah < len d l σ j ∧ j ∉ cycleFinset σ i
    have hconj_imp : ∀ σ : Equiv.Perm (X d l), P (Equiv.swap j y * σ * Equiv.swap j y) →
        isEffEdge d l ah σ (i, ⟨0, by omega⟩) := by
      intro σ ⟨hi1, hj1, hnc⟩
      have hsw_i : Equiv.swap j y i = i := Equiv.swap_apply_of_ne_of_ne hne_ij hne_iy
      have hsw_inv : (Equiv.swap j y)⁻¹ = Equiv.swap j y := Equiv.swap_inv j y
      have hli : len d l σ i = len d l (Equiv.swap j y * σ * Equiv.swap j y) i := by
        have h1 := len_conj d l σ (Equiv.swap j y) i
        rw [hsw_i, hsw_inv] at h1
        exact h1.symm
      have hly : len d l σ y = len d l (Equiv.swap j y * σ * Equiv.swap j y) j := by
        have h1 := len_conj d l σ (Equiv.swap j y) y
        rw [Equiv.swap_apply_right, hsw_inv] at h1
        exact h1.symm
      have hncy : y ∉ cycleFinset σ i := by
        intro hyc; apply hnc
        rw [mem_cycleFinset_iff_exists_iterate] at hyc ⊢
        rcases hyc with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hiter : ∀ t : ℕ, ((Equiv.swap j y * σ * Equiv.swap j y : Equiv.Perm (X d l)) : X d l → X d l)^[t] i =
            Equiv.swap j y ((σ : X d l → X d l)^[t] i) := by
          intro t; induction t with
          | zero => exact hsw_i.symm
          | succ t ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            simp [Equiv.Perm.mul_apply]
        rw [hiter k, hk, Equiv.swap_apply_right]
      exact hcycle_imp_eff σ ⟨hli ▸ hi1, hly ▸ hj1, hncy⟩
    have hlow := avg_conj_swap_lower (a := a) hu0_pos (by linarith only [h2u_le1, ha16]) hjy P
    have hdist_jy : torusDist d (l + 3) j y ≤ r₀ + 1 := by
      haveI : NeZero (l + 3) := ⟨by omega⟩
      have h1 : torusDist d (l + 3) j i ≤ r₀ := by
        unfold torusDist; rw [Finset.sup_le_iff]; intro c _
        unfold TorusModel.box at hiB hjB'
        have hi_c : (i c).val < r₀ := by simpa using (mem_filter.mp hiB).2 c
        have hj_c : (j c).val < r₀ := by simpa using (mem_filter.mp hjB').2 c
        unfold LatticeNashFlows.zmodDist
        by_cases hle : (i c).val ≤ (j c).val
        · apply min_le_of_left_le
          have hsub : (j c - i c).val = (j c).val - (i c).val := by
            have hlt : ((j c).val - (i c).val : ℕ) < l + 3 := by omega
            have hcast : (((j c).val - (i c).val : ℕ) : ZMod (l + 3)) = j c - i c := by
              rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          omega
        · push Not at hle; apply min_le_of_right_le
          have hsub : (i c - j c).val = (i c).val - (j c).val := by
            have hlt : ((i c).val - (j c).val : ℕ) < l + 3 := by omega
            have hcast : (((i c).val - (j c).val : ℕ) : ZMod (l + 3)) = i c - j c := by
              rw [Nat.cast_sub hle.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          have hneg : (-(j c - i c)).val = (i c).val - (j c).val := by
            rw [show -(j c - i c) = i c - j c by ring, hsub]
          omega
      have h2 : torusDist d (l + 3) i y ≤ 1 := by
        unfold torusDist; rw [Finset.sup_le_iff]; intro c _
        unfold LatticeNashFlows.zmodDist
        have hdiff : i c - y c = -(NearestArcPrep.eVecT d (l + 3) ⟨0, by omega⟩ c) := by simp [y]
        rw [hdiff, neg_neg]
        apply min_le_of_right_le
        unfold NearestArcPrep.eVecT; split_ifs
        · haveI : Fact (1 < l + 3) := ⟨by omega⟩; simp [ZMod.val_one]
        · simp
      exact (torusDist_triangle d (l + 3) j i y).trans (Nat.add_le_add h1 h2)
    obtain ⟨_, hk_le, _, _, _, hcard_S⟩ := swapWord_spec hjy
    have hk_le_max : (swapWord j y).length ≤ k_max :=
      hk_le.trans (Nat.mul_le_mul_left (2 * d) hdist_jy)
    have hS_le_max : ((pathEdges j y).card : ℝ) ≤ S_max := by
      have h1 : (pathEdges j y).card ≤ 4 * d ^ 2 * (r₀ + 1) :=
        hcard_S.trans (Nat.mul_le_mul_left (4 * d ^ 2) hdist_jy)
      have h2 : ((pathEdges j y).card : ℝ) ≤ ((4 * d ^ 2 * (r₀ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; exact h2
    have h2Su : 2 * ((pathEdges j y).card : ℝ) * u₀ ≤ 1 / 64 := by
      calc 2 * ((pathEdges j y).card : ℝ) * u₀ ≤ 2 * S_max * u₀ := by nlinarith only [hS_le_max, hu0_pos]
        _ = 2 * S_max / (1000 * (S_max + 1)) := by dsimp only [u₀]; ring
        _ ≤ 1 / 64 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [show (0 : ℝ) ≤ S_max by positivity]
    have hfac_cmp : u₀ ^ k_max / (k_max.factorial : ℝ) ≤ u₀ ^ (swapWord j y).length / (((swapWord j y).length).factorial : ℝ) := by
      apply div_le_div₀ (by positivity)
        (pow_le_pow_of_le_one hu0_pos.le hu0_le1 hk_le_max)
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (by exact_mod_cast Nat.factorial_le hk_le_max)
    have hmono : avg d l a (fun σ => if P (Equiv.swap j y * σ * Equiv.swap j y) then (1 : ℝ) else 0) ≤
        avg d l a (fun σ => if isEffEdge d l ah σ (i, ⟨0, by omega⟩) then (1 : ℝ) else 0) :=
      avg_mono d l a (by linarith only [ha16]) _ _ fun σ => by
        by_cases h : P (Equiv.swap j y * σ * Equiv.swap j y)
        · rw [if_pos h, if_pos (hconj_imp σ h)]
        · rw [if_neg h]; split_ifs <;> norm_num
    have hsq_le : (u₀ ^ k_max / (k_max.factorial : ℝ)) ^ 2 ≤
        (u₀ ^ (swapWord j y).length / (((swapWord j y).length).factorial : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfac_cmp 2
    have hdiff_ge : (1 / 32 : ℝ) ≤ avg d l a (fun σ => if P σ then (1 : ℝ) else 0) - 2 * ((pathEdges j y).card : ℝ) * u₀ := by
      linarith only [hij_prob, h2Su]
    calc min (3 / 64 : ℝ) (((u₀ ^ k_max / (k_max.factorial : ℝ)) ^ 2) * (1 / 32))
        ≤ ((u₀ ^ k_max / (k_max.factorial : ℝ)) ^ 2) * (1 / 32) := min_le_right _ _
      _ ≤ ((u₀ ^ (swapWord j y).length / (((swapWord j y).length).factorial : ℝ)) ^ 2) *
          (avg d l a (fun σ => if P σ then (1 : ℝ) else 0) - 2 * ((pathEdges j y).card : ℝ) * u₀) :=
          mul_le_mul hsq_le hdiff_ge (by norm_num) (sq_nonneg _)
      _ ≤ avg d l a (fun σ => if P (Equiv.swap j y * σ * Equiv.swap j y) then (1 : ℝ) else 0) := hlow
      _ ≤ avg d l a (fun σ => if isEffEdge d l ah σ (i, ⟨0, by omega⟩) then (1 : ℝ) else 0) := hmono

/-- Uniform strictly positive lower bound on `lambda_L d l hd a` for `a ∈ [β₀_Q5 d + 1, M]` and `l ≥ N_lam`. -/
theorem lambda_L_bounds {d : ℕ} (hd : 3 ≤ d) {M : ℝ} (hM : β₀_Q5 d + 1 < M) :
    ∃ c_lam : ℝ, ∃ N_lam : ℕ, 0 < c_lam ∧ c_lam ≤ 1 ∧
      ∀ (l : ℕ) (a : ℝ), N_lam ≤ l → β₀_Q5 d + 1 ≤ a → a ≤ M →
        c_lam ≤ lambda_L d l (by omega) a ∧ lambda_L d l (by omega) a ≤ 1 := by
  classical
  have hM16 : 16 < M := by linarith [sixteen_le_β₀_Q5 d]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC14_pos : 0 < C_Q14_up_cov d M := C_Q14_up_cov_pos hd hM16.le
  -- Choose fixed box radius `r₀` depending only on `(d, M)`:
  let r₀ : ℕ := max (max 4 (2 * b0_coarse d M)) (Nat.ceil ((64 * C_Q14_up_cov d M) ^ (1 / ((d : ℝ) - 2))) + 1)
  have hr0_ge4 : 4 ≤ r₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hr0_ge2b : 2 * b0_coarse d M ≤ r₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr0_2d : C_Q14_up_cov d M * (r₀ : ℝ) ^ (2 - (d : ℝ)) ≤ 1 / 64 := by
    have hd2 : 0 < (d : ℝ) - 2 := by linarith
    have hge : (64 * C_Q14_up_cov d M) ^ (1 / ((d : ℝ) - 2)) ≤ (r₀ : ℝ) := by
      have h1 : Nat.ceil ((64 * C_Q14_up_cov d M) ^ (1 / ((d : ℝ) - 2))) ≤ r₀ :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow : 64 * C_Q14_up_cov d M ≤ (r₀ : ℝ) ^ ((d : ℝ) - 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hge hd2.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd2.ne', Real.rpow_one] at h1
      exact h1
    have hneg : (r₀ : ℝ) ^ (2 - (d : ℝ)) = ((r₀ : ℝ) ^ ((d : ℝ) - 2))⁻¹ := by
      rw [← Real.rpow_neg hr0_pos.le]; congr 1; ring
    rw [hneg, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr0_pos _)]
    linarith
  -- Choose fixed cap time `u₀` and lower constant `c_λ`:
  let k_max : ℕ := 2 * d * (r₀ + 1)
  let S_max : ℝ := 4 * (d : ℝ) ^ 2 * ((r₀ : ℝ) + 1)
  let u₀ : ℝ := 1 / (1000 * (S_max + 1))
  have hu0_pos : 0 < u₀ := by positivity
  have hu0_le1 : u₀ ≤ 1 := by
    dsimp only [u₀]; rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ S_max by positivity]
  have h2u_le1 : 2 * u₀ ≤ 1 := by
    dsimp only [u₀]; rw [mul_one_div, div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ S_max by positivity]
  let c_lam : ℝ := min (3 / 64) (((u₀ ^ k_max / (k_max.factorial : ℝ)) ^ 2) * (1 / 32))
  have hc_pos : 0 < c_lam := by
    dsimp only [c_lam]
    exact lt_min (by norm_num) (by have := Nat.factorial_pos k_max; positivity)
  have hc_le1 : c_lam ≤ 1 := (min_le_left _ _).trans (by norm_num)
  -- Choose `N_lam` so that `a_loc l` is large enough for `q = 1 / (64 * a_loc l)` to satisfy Q14 & `q * V` bounds:
  let E_ins : ℝ := Real.exp (C_ins_Q13 d * (r₀ : ℝ) * Real.log (2 + (r₀ : ℝ)))
  let A_req : ℕ := Nat.ceil (64 * E_ins ^ 2) + 1
  let Bk_up : ℝ := B_boot d M * (k_boot d M : ℝ)
  let N_lam : ℕ := max (max (L₀_Q5 d M) r₀)
    (max (A_req ^ 8 + 1) (Nat.ceil ((64 * max Bk_up (64 * C_Q14_up_cov d M) + 1) ^ 2) + 1))
  refine ⟨c_lam, N_lam, hc_pos, hc_le1, ?_⟩
  intro l a hl ha_lo ha_hi
  have ha_Q5 : β₀_Q5 d ≤ a := by linarith
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha_Q5
  have hL_M : L₀_Q5 d M ≤ l + 3 := by have : L₀_Q5 d M ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl; omega
  have hL : L₀_Q5 d a ≤ l + 3 := (L₀_Q5_mono_cov d (by linarith) ha_hi).trans hL_M
  have hr0_hi : r₀ ≤ l + 3 := by have : r₀ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl; omega
  have hr0_lo : 2 * b0_coarse d a ≤ r₀ := (Nat.mul_le_mul_left 2 (b0_coarse_mono d ha_hi)).trans hr0_ge2b
  -- Upper bound `lambda_L ≤ 1` is immediate:
  have hup : lambda_L d l (by omega) a ≤ 1 :=
    (avg_mono d l a (by linarith) _ (fun _ => 1) fun _ => by split_ifs <;> norm_num).trans_eq (avg_const d l a 1)
  refine ⟨?_, hup⟩
  -- Set `q = 1 / (64 * a_loc l)`:
  set ah := a_loc l
  have hah4 : 4 ≤ ah := a_loc_ge_4 l
  have hah_pos : (0 : ℝ) < (ah : ℝ) := Nat.cast_pos.mpr (by omega)
  set q : ℝ := 1 / (64 * (ah : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_hi : q ≤ 1 / 4 := by
    dsimp only [q]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    have h4a : (4 : ℝ) ≤ (ah : ℝ) := by exact_mod_cast hah4
    linarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  -- Show `ah ≥ A_req` (so `E_ins * √q ≤ 1 / 64`) and `ah ≤ l + 3`, `64 * ah * max(Bk_up, 64 C_Q14_up) ≤ V`:
  have hah_ge_Areq : (A_req : ℝ) ≤ (ah : ℝ) := by
    have h1 : A_req ^ 8 ≤ l := by
      have : A_req ^ 8 + 1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl; omega
    have h2 : (A_req : ℝ) ^ (8 : ℕ) ≤ (l + 3 : ℝ) := by
      have : ((A_req ^ 8 : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (show A_req ^ 8 ≤ l + 3 by omega)
      push_cast at this; exact this
    have h3 : (A_req : ℝ) ≤ (l + 3 : ℝ) ^ (1 / 8 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (A_req : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
      exact hr
    have hfl : A_req ≤ Nat.floor ((l + 3 : ℝ) ^ (1 / 8 : ℝ)) := Nat.le_floor h3
    exact Nat.cast_le.mpr (hfl.trans (le_max_right _ _))
  have hins_q : E_ins * Real.sqrt q ≤ 1 / 64 := by
    have h1 : 64 * E_ins ^ 2 ≤ (ah : ℝ) := by
      have : (Nat.ceil (64 * E_ins ^ 2) : ℝ) ≤ (A_req : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith [Nat.le_ceil (64 * E_ins ^ 2)]
    have hsq : (E_ins * Real.sqrt q) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_pos.le]
      dsimp only [q]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have h64 : 64 * E_ins ^ 2 ≤ (ah : ℝ) := h1
      have hE : 0 ≤ E_ins ^ 2 := sq_nonneg _
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hsqrt
  have hah_le_l3 : (ah : ℝ) ≤ (l + 3 : ℝ) := by
    unfold ah a_loc; rw [Nat.cast_max]; apply max_le
    · have : 4 ≤ l + 3 := by omega
      exact_mod_cast this
    · have hfl : (Nat.floor ((l + 3 : ℝ) ^ (1 / 8 : ℝ)) : ℝ) ≤ (l + 3 : ℝ) ^ (1 / 8 : ℝ) :=
        Nat.floor_le (by positivity)
      have hpow : (l + 3 : ℝ) ^ (1 / 8 : ℝ) ≤ (l + 3 : ℝ) := by
        calc (l + 3 : ℝ) ^ (1 / 8 : ℝ) ≤ (l + 3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by norm_num)
          _ = (l + 3 : ℝ) := Real.rpow_one _
      exact hfl.trans hpow
  have hqV_big : 64 * max Bk_up (64 * C_Q14_up_cov d M) ≤ (V d l : ℝ) / (ah : ℝ) := by
    set C_big : ℝ := 64 * max Bk_up (64 * C_Q14_up_cov d M)
    have hl_ge : (C_big + 1) ^ 2 ≤ (l + 3 : ℝ) := by
      have h1 : Nat.ceil ((C_big + 1) ^ 2) ≤ l + 3 := by
        have : Nat.ceil ((C_big + 1) ^ 2) + 1 ≤ l :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl
        omega
      have h2 : (Nat.ceil ((C_big + 1) ^ 2) : ℝ) ≤ (l + 3 : ℝ) := by
        exact_mod_cast h1
      linarith [Nat.le_ceil ((C_big + 1) ^ 2)]
    have hV_ge_sq : ((l + 3 : ℝ)) ^ 2 ≤ (V d l : ℝ) := by
      unfold V; rw [Nat.cast_pow]; push_cast
      have h1 : (1 : ℝ) ≤ (l : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) l]
      calc ((l : ℝ) + 3) ^ 2 = ((l : ℝ) + 3) ^ (2 : ℕ) := rfl
        _ ≤ ((l : ℝ) + 3) ^ d := pow_le_pow_right₀ h1 (by omega)
    have hmax_nn : 0 ≤ C_big := by
      have h0 : 0 ≤ 64 * C_Q14_up_cov d M := mul_nonneg (by norm_num) hC14_pos.le
      exact mul_nonneg (by norm_num) (le_trans h0 (le_max_right _ _))
    have hl3_nn : (0 : ℝ) ≤ (l + 3 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
    rw [le_div_iff₀ hah_pos]
    calc C_big * (ah : ℝ)
        ≤ (C_big + 1) ^ 2 * (l + 3 : ℝ) := by
          apply mul_le_mul _ hah_le_l3 hah_pos.le (sq_nonneg _)
          nlinarith only [hmax_nn]
      _ ≤ (l + 3 : ℝ) * (l + 3 : ℝ) := mul_le_mul_of_nonneg_right hl_ge hl3_nn
      _ = (l + 3 : ℝ) ^ 2 := (sq _).symm
      _ ≤ (V d l : ℝ) := hV_ge_sq
  have hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ q := by
    have hBk_le : B_boot d a * (k_boot d a : ℝ) ≤ Bk_up :=
      mul_le_mul (B_boot_mono_cov d (by linarith) ha_hi) (by exact_mod_cast k_boot_mono_cov d (by linarith) ha_hi)
        (Nat.cast_nonneg _) (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (p_boot_pos (by linarith)).le)
    have h1 : 64 * Bk_up * (ah : ℝ) ≤ (V d l : ℝ) := by
      have hqV := (le_div_iff₀ hah_pos).mp hqV_big
      have hle : Bk_up ≤ max Bk_up (64 * C_Q14_up_cov d M) := le_max_left _ _
      nlinarith only [hqV, hle, hah_pos]
    dsimp only [q]; rw [div_le_div_iff₀ hV_pos (by positivity), one_mul]
    nlinarith only [hBk_le, h1, hah_pos]
  have hqV_err : C_Q14_up_cov d M * (q * (V d l : ℝ))⁻¹ ≤ 1 / 64 := by
    have h1 : 64 * (64 * C_Q14_up_cov d M) * (ah : ℝ) ≤ (V d l : ℝ) := by
      have hqV := (le_div_iff₀ hah_pos).mp hqV_big
      have hle : 64 * C_Q14_up_cov d M ≤ max Bk_up (64 * C_Q14_up_cov d M) := le_max_right _ _
      nlinarith only [hqV, hle, hah_pos]
    have hqV_eq : (q * (V d l : ℝ))⁻¹ = 64 * (ah : ℝ) / (V d l : ℝ) := by
      dsimp only [q]; field_simp [hah_pos.ne', hV_pos.ne']
    rw [hqV_eq, mul_div_assoc', div_le_iff₀ hV_pos]
    linarith
  -- Step 1: Use Jensen + `two_pLr_sub_sq_Q14` on `B = box d l 0 r₀` to find `i ≠ j ∈ B`
  -- with `P(ah < len i ∧ ah < len j ∧ j ∉ cycleFinset σ i) ≥ 3 / 64`:
  set B := box d l 0 r₀
  have hB_card : B.card = r₀ ^ d := card_box d l 0 r₀ hr0_hi
  have hB_ge64 : 64 ≤ B.card := by
    rw [hB_card]
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ r₀ ^ 3 := Nat.pow_le_pow_left hr0_ge4 3
      _ ≤ r₀ ^ d := Nat.pow_le_pow_right (by omega) hd
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_sub1_pos : (0 : ℝ) < (B.card : ℝ) - 1 := by
    have h64 : (64 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge64
    linarith
  have hQ14 := two_pLr_sub_sq_Q14 hd ha_Q5 hL hr0_lo hr0_hi hq_lo hq_hi
  have hC14_le : C_Q14 d a ≤ C_Q14_up_cov d M := C_Q14_le_up_cov hd ha16 ha_hi
  have hpLr_ub : pLr d l a r₀ ≤ (1 / 2 : ℝ) * (1 - bL_cont d l a q) ^ 2 + 3 / 128 := by
    have habs := (abs_le.mp hQ14).2
    have h1 : C_Q14 d a * ((r₀ : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) ≤
        C_Q14_up_cov d M * ((r₀ : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_right hC14_le (by positivity)
    linarith [habs, h1, hr0_2d, hqV_err, hins_q]
  have hbL_half : bL_cont d l a q ≤ 1 / 2 :=
    bL_cont_le_half hd (le_trans (β₀_boot_le_β₀_Q5 d) ha_Q5) (le_trans (le_max_left _ _) hL) hq_lo (by linarith only [hq_hi])
  have hex_pair : ∃ i ∈ B, ∃ j ∈ B.erase i,
      (3 / 64 : ℝ) ≤ avg d l a (fun σ => if ah < len d l σ i ∧ ah < len d l σ j ∧ j ∉ cycleFinset σ i then (1 : ℝ) else 0) :=
    box_disjoint_pair_exists (by linarith only [ha16]) hah4 hB_ge64 hpLr_ub hbL_half
  rcases hex_pair with ⟨i, hiB, j, hjB, hij_prob⟩
  exact lambda_L_lower_of_box_pair hd hr0_hi ha16 hiB (mem_erase.mp hjB).2 (mem_erase.mp hjB).1.symm hij_prob

end MacroDensityAndEffectiveRate

section BoxLongFracQ3

/-- Box fraction of vertices in cycles of length `> n`. -/
noncomputable def longFrac (d l : ℕ) (z : X d l) (r n : ℕ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (((box d l z r).filter (fun x => n < len d l σ x)).card : ℝ) / ((box d l z r).card : ℝ)

/-- Box-averaged soft-pin survival `(1 / |box z r|) * ∑_{x ∈ box z r} (1 - q)^(len x)`. -/
noncomputable def Z_box (d l : ℕ) (z : X d l) (r : ℕ) (q : ℝ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (1 / ((box d l z r).card : ℝ)) * ∑ x ∈ box d l z r, (1 - q) ^ len d l σ x

/-- Continuous-time variance of `Z_box` from `BoxVarianceQ5.box_var_blockedFrac_Q5` + Jensen in `ξ`. -/
theorem avg_Z_box_var_le {d l r : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : β₀_Q5 d ≤ a)
    (hL : L₀_Q5 d a ≤ l + 3) (hr_lo : 2 * b0_coarse d a ≤ r) (hr_hi : r ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (z : X d l) :
    avg d l a (fun σ => (Z_box d l z r q σ - bL_cont d l a q) ^ 2) ≤
      (2 + 3 * C_Q5 d a) * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha
  have hB_pos : (0 : ℝ) < ((box d l z r).card : ℝ) := by
    rw [card_box d l z r hr_hi]
    have hb4 : 4 ≤ b0_coarse d a := b0_coarse_ge_4 d a
    exact Nat.cast_pos.mpr (pow_pos (by omega) d)
  have hq0 : 0 < q := by
    have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hpb : 0 < p_boot a := p_boot_pos (by linarith)
    have hB : 0 < B_boot d a := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb
    have hk : 0 < (k_boot d a : ℝ) := Nat.cast_pos.mpr (by have : 2 * d ≤ k_boot d a := le_max_left _ _; omega)
    exact lt_of_lt_of_le (div_pos (mul_pos hB hk) hVpos) hq_lo
  -- Conditional expectation over `ξ` given `σ`: `∑ ξ, softWeight ξ * (|blocked ∩ B|/|B|) = Z_box σ`!
  have hcond_mean : ∀ σ : Equiv.Perm (X d l),
      ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        (((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) =
      Z_box d l z r q σ := by
    intro σ
    have hcard : ∀ ξ : SoftCfg d l, ((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) =
        ∑ x ∈ box d l z r, if x ∈ blockedSeam d l σ ξ then (1 : ℝ) else 0 := fun ξ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp [and_comm]
    have hsingle : ∀ x : X d l,
        (∑ ξ : SoftCfg d l, if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0) =
        (1 - q) ^ len d l σ x := fun x => by
      have h1 := sum_softWeight_subset_blockedSeam d l σ {x} q
      have hsub : ∀ ξ, ({x} : Finset (X d l)) ⊆ blockedSeam d l σ ξ ↔ x ∈ blockedSeam d l σ ξ := fun _ =>
        Finset.singleton_subset_iff
      simp_rw [hsub] at h1
      have hfilt : (permCycles σ).filter (fun C => ¬ Disjoint C ({x} : Finset (X d l))) = {cycleFinset σ x} := by
        ext C; simp only [mem_filter, mem_singleton, Finset.not_disjoint_iff]
        constructor
        · rintro ⟨hC, ⟨y, hyC, rfl⟩⟩
          unfold permCycles at hC; rcases mem_image.mp hC with ⟨w, _, rfl⟩
          exact (cycleFinset_eq_of_mem σ hyC).symm
        · rintro rfl
          refine ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩, ⟨x, mem_cycleFinset_self σ x, rfl⟩⟩
      rw [hfilt, prod_singleton] at h1
      have hlen : (cycleFinset σ x).card = len d l σ x := by
        rw [len_eq_cycleLen d l σ x]; exact card_cycleFinset σ x
      rw [hlen] at h1
      exact h1
    have hstep_sum : ∑ ξ : SoftCfg d l, softWeight d l q ξ *
          (((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) =
        ∑ ξ : SoftCfg d l, ∑ x ∈ box d l z r,
          (softWeight d l q ξ * (if x ∈ blockedSeam d l σ ξ then (1 : ℝ) else 0)) *
            (((box d l z r).card : ℝ))⁻¹ := by
      apply sum_congr rfl; intro ξ _
      rw [hcard ξ, div_eq_mul_inv, sum_mul, mul_sum]
      apply sum_congr rfl; intro x _; ring
    rw [hstep_sum, sum_comm]
    unfold Z_box
    rw [one_div, mul_comm ((((box d l z r).card : ℝ))⁻¹), sum_mul]
    apply sum_congr rfl; intro x _
    rw [← sum_mul]
    congr 1
    have hrew : (∑ ξ : SoftCfg d l, softWeight d l q ξ * (if x ∈ blockedSeam d l σ ξ then (1 : ℝ) else 0)) =
        ∑ ξ : SoftCfg d l, if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0 :=
      sum_congr rfl fun ξ _ => by split_ifs <;> ring
    rw [hrew, hsingle x]
  -- Pointwise Jensen in `ξ`: `(Z_box σ - c)^2 ≤ ∑ ξ, softWeight ξ * (|blocked ∩ B|/|B| - c)^2`:
  have hjen_ξ : ∀ (σ : Equiv.Perm (X d l)) (c : ℝ),
      (Z_box d l z r q σ - c) ^ 2 ≤
      ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        ((((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) - c) ^ 2 := by
    intro σ c
    have hdiff_nn : 0 ≤ ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        ((((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) - Z_box d l z r q σ) ^ 2 :=
      sum_nonneg fun ξ _ => mul_nonneg (softWeight_nonneg d l hq0.le (by linarith) ξ) (sq_nonneg _)
    have hexp : ∑ ξ : SoftCfg d l, softWeight d l q ξ *
          ((((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) - c) ^ 2 =
        (∑ ξ : SoftCfg d l, softWeight d l q ξ *
          ((((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) - Z_box d l z r q σ) ^ 2) +
        (Z_box d l z r q σ - c) ^ 2 := by
      have h1 : ∀ ξ : SoftCfg d l,
          softWeight d l q ξ * ((((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) - c) ^ 2 =
          softWeight d l q ξ * ((((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) - Z_box d l z r q σ) ^ 2 +
          2 * (Z_box d l z r q σ - c) *
            (softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) -
             softWeight d l q ξ * Z_box d l z r q σ) +
          softWeight d l q ξ * (Z_box d l z r q σ - c) ^ 2 := fun ξ => by ring
      simp_rw [h1, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, sum_softWeight_eq_one,
        hcond_mean σ, one_mul, sub_self, mul_zero, add_zero]
    linarith
  -- Pass from discrete `N` to continuous time:
  have hlim_L : Filter.Tendsto (fun N : ℕ => discAvg d l N a (fun σ => (Z_box d l z r q σ - bL d l N (a / (N : ℝ)) q) ^ 2))
      Filter.atTop (nhds (avg d l a (fun σ => (Z_box d l z r q σ - bL_cont d l a q) ^ 2))) := by
    have hZ2 := tendsto_discAvg_avg d l a (by linarith) (fun σ => (Z_box d l z r q σ) ^ 2)
    have hZ1 := tendsto_discAvg_avg d l a (by linarith) (fun σ => Z_box d l z r q σ)
    have hbL := tendsto_bL_cont d l (β := a) (by linarith) q
    have hcomb := (hZ2.sub (((tendsto_const_nhds (x := (2 : ℝ))).mul hbL).mul hZ1)).add (hbL.pow 2)
    have hlim_eq : avg d l a (fun σ => (Z_box d l z r q σ) ^ 2) - 2 * bL_cont d l a q * avg d l a (fun σ => Z_box d l z r q σ) +
        (bL_cont d l a q) ^ 2 = avg d l a (fun σ => (Z_box d l z r q σ - bL_cont d l a q) ^ 2) := by
      have hsub : (fun σ : Equiv.Perm (X d l) => (Z_box d l z r q σ - bL_cont d l a q) ^ 2) =
          fun σ => (Z_box d l z r q σ) ^ 2 - (2 * bL_cont d l a q) * Z_box d l z r q σ + (bL_cont d l a q) ^ 2 := by
        funext σ; ring
      rw [hsub, avg_add, avg_sub, avg_mul_const, avg_const]
    rw [hlim_eq] at hcomb
    refine hcomb.congr' (Filter.eventually_atTop.mpr ⟨Nat.ceil a + 1, fun N hN => ?_⟩)
    unfold discAvg
    have hrew : ∀ ω : SwitchCfg d l N,
        bernWeight d l N (a / (N : ℝ)) ω * (Z_box d l z r q (permOf d l N ω) - bL d l N (a / (N : ℝ)) q) ^ 2 =
        bernWeight d l N (a / (N : ℝ)) ω * (Z_box d l z r q (permOf d l N ω)) ^ 2 -
        2 * bL d l N (a / (N : ℝ)) q * (bernWeight d l N (a / (N : ℝ)) ω * Z_box d l z r q (permOf d l N ω)) +
        bernWeight d l N (a / (N : ℝ)) ω * (bL d l N (a / (N : ℝ)) q) ^ 2 := fun ω => by ring
    simp_rw [hrew, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_bernWeight_eq_one, one_mul]
  refine le_of_tendsto hlim_L (Filter.eventually_atTop.mpr ⟨max (N_Q5 d l a r q) (Nat.ceil a + 1), fun N hN => ?_⟩)
  have hN_Q5 : N_Q5 d l a r q ≤ N := le_trans (le_max_left _ _) hN
  have hN_a : a ≤ (N : ℝ) := by
    have : (Nat.ceil a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil a ≤ N by omega)
    linarith [Nat.le_ceil a]
  have hN1 : 1 ≤ N := by omega
  have hw_nn : ∀ ω : SwitchCfg d l N, 0 ≤ bernWeight d l N (a / (N : ℝ)) ω := fun ω => by
    unfold bernWeight; apply prod_nonneg; intro _ _; apply prod_nonneg; intro _ _
    have hp0 : 0 ≤ a / (N : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg N)
    have hp1 : a / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN1)).mpr hN_a
    split_ifs <;> linarith
  calc discAvg d l N a (fun σ => (Z_box d l z r q σ - bL d l N (a / (N : ℝ)) q) ^ 2)
      ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N (a / (N : ℝ)) ω *
          ∑ ξ : SoftCfg d l, softWeight d l q ξ *
            ((((blockedSeam d l (permOf d l N ω) ξ ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) -
              bL d l N (a / (N : ℝ)) q) ^ 2 :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hjen_ξ (permOf d l N ω) _) (hw_nn ω)
    _ = ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N (a / (N : ℝ)) q cfg *
          ((((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ)) -
            bL d l N (a / (N : ℝ)) q) ^ 2 := by
        rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro ω _
        rw [mul_sum]; apply sum_congr rfl; intro ξ _; unfold jointWeight; ring
    _ ≤ (2 + 3 * C_Q5 d a) * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) :=
        box_var_blockedFrac_Q5 hd ha hL hr_lo hr_hi hq_lo hq_hi hN_Q5 z

/-- Helper: `L^1` deviation `E[|Z_box - bL_cont|] ≤ √(2 + 3 C_Q5) * (r^(1 - d/2) + (q V)^(-1/2))`. -/
lemma avg_Z_box_abs_le {d l r : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : β₀_Q5 d ≤ a)
    (hL : L₀_Q5 d a ≤ l + 3) (hr_lo : 2 * b0_coarse d a ≤ r) (hr_hi : r ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (z : X d l) :
    avg d l a (fun σ => |Z_box d l z r q σ - bL_cont d l a q|) ≤
      Real.sqrt (2 + 3 * C_Q5 d a) * ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := b0_coarse_ge_4 d a; omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hq0 : 0 < q := by
    have hpb : 0 < p_boot a := p_boot_pos (by linarith)
    have hB : 0 < B_boot d a := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb
    have hk : 0 < (k_boot d a : ℝ) := Nat.cast_pos.mpr (by have : 2 * d ≤ k_boot d a := le_max_left _ _; omega)
    exact lt_of_lt_of_le (div_pos (mul_pos hB hk) hV_pos) hq_lo
  have hvar := avg_Z_box_var_le hd ha hL hr_lo hr_hi hq_lo hq_hi z
  have hcs := avg_cs_sq d l (t := a) (by linarith) (fun σ => |Z_box d l z r q σ - bL_cont d l a q|) (fun _ => 1)
  simp only [mul_one, one_pow, avg_const, sq_abs] at hcs
  have havg_nn : 0 ≤ avg d l a (fun σ => |Z_box d l z r q σ - bL_cont d l a q|) :=
    avg_nonneg d l (by linarith) fun _ => abs_nonneg _
  have hsq_le : (avg d l a (fun σ => |Z_box d l z r q σ - bL_cont d l a q|)) ^ 2 ≤
      (Real.sqrt (2 + 3 * C_Q5 d a) * ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) ^ 2 := by
    have hC_nn : 0 ≤ 2 + 3 * C_Q5 d a := by
      have hC := C_Q5_pos hd (by linarith : 1 ≤ a)
      linarith
    have hr_sq : ((r : ℝ) ^ (1 - (d : ℝ) / 2)) ^ 2 = (r : ℝ) ^ (2 - (d : ℝ)) := by
      rw [← Real.rpow_natCast ((r : ℝ) ^ _) 2, ← Real.rpow_mul hr_pos.le]; congr 1; push_cast; ring
    have hq_sq : ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 2 = (q * (V d l : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast ((q * (V d l : ℝ)) ^ _) 2, ← Real.rpow_mul (mul_pos hq0 hV_pos).le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hsum_sq : (r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹ ≤
        ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [add_sq, hr_sq, hq_sq]
      linarith [mul_nonneg (Real.rpow_nonneg hr_pos.le (1 - (d : ℝ) / 2))
        (Real.rpow_nonneg (mul_pos hq0 hV_pos).le (-(1 / 2 : ℝ)))]
    rw [mul_pow, Real.sq_sqrt hC_nn]
    exact hcs.trans (hvar.trans (mul_le_mul_of_nonneg_left hsum_sq hC_nn))
  have hsr := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq havg_nn, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))] at hsr

/-- Helper: exponential-insertion factor bound `exp(C_ins * r * log(2 + r)) * √q₀ ≤ 2 C_pow_Φ * Φ_fn`. -/
private lemma exp_ins_sqrt_le_Phi {d r n n_eff : ℕ} (hd : 3 ≤ d) (hr8 : 8 ≤ r) (hn_eff4 : 4 ≤ n_eff)
    (hn_eff_le : (n_eff : ℝ) ≤ Real.sqrt (n : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hr_le_cZ : (r : ℝ) ≤ c_cal d * Z_fn (n_eff : ℝ)) :
    Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt (1 / Real.sqrt (n : ℝ)) ≤
      2 * C_pow_Φ d * Φ_fn d (n_eff : ℝ) := by
  have hZ_pos : 0 < Z_fn (n_eff : ℝ) := Z_fn_pos (Nat.cast_nonneg _)
  have hcal_pos : 0 < c_cal d := c_cal_pos d
  have hne_pos : (0 : ℝ) < (n_eff : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0_le_inv : 1 / Real.sqrt (n : ℝ) ≤ 1 / (n_eff : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hne_pos hn_eff_le
  have h2r_le_log : 2 + (r : ℝ) ≤ Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ)) := by
    have h2r_le_2r : 2 + (r : ℝ) ≤ 2 * (r : ℝ) := by
      have h8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
      linarith
    have h2c : 2 * c_cal d ≤ 1 := by
      unfold c_cal
      rw [mul_one_div, div_le_one (by have := C_ins_Q13_pos d; positivity)]
      linarith [C_ins_Q13_ge_600 hd]
    have hlog_mono : Real.log (Real.exp 1 + (n_eff : ℝ)) ≤ Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1)])
    calc 2 + (r : ℝ) ≤ 2 * (r : ℝ) := h2r_le_2r
      _ ≤ 2 * (c_cal d * Z_fn (n_eff : ℝ)) := mul_le_mul_of_nonneg_left hr_le_cZ (by norm_num)
      _ = (2 * c_cal d) * Z_fn (n_eff : ℝ) := by ring
      _ ≤ 1 * Z_fn (n_eff : ℝ) := mul_le_mul_of_nonneg_right h2c hZ_pos.le
      _ = Z_fn (n_eff : ℝ) := one_mul _
      _ ≤ Real.log (Real.exp 1 + (n_eff : ℝ)) := Z_fn_le_log (by positivity)
      _ ≤ Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ)) := hlog_mono
  have hden_pos : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ))) := by
    have hinner : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ)) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ)) := Real.log_le_log (Real.exp_pos _) (by linarith)
    have h1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ))) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hinner
    linarith
  have hexp_arg : C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ)) ≤ (1 / 8 : ℝ) * Real.log (Real.exp 1 + (n_eff : ℝ)) := by
    have hcr : C_ins_Q13 d * (r : ℝ) ≤ (1 / 8 : ℝ) * Z_fn (n_eff : ℝ) := by
      have h1 : C_ins_Q13 d * c_cal d = 1 / 8 := by unfold c_cal; field_simp [(C_ins_Q13_pos d).ne']
      calc C_ins_Q13 d * (r : ℝ) ≤ C_ins_Q13 d * (c_cal d * Z_fn (n_eff : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_le_cZ (C_ins_Q13_pos d).le
        _ = (C_ins_Q13 d * c_cal d) * Z_fn (n_eff : ℝ) := by ring
        _ = (1 / 8 : ℝ) * Z_fn (n_eff : ℝ) := by rw [h1]
    calc C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))
        ≤ ((1 / 8 : ℝ) * Z_fn (n_eff : ℝ)) * Real.log (Real.log (Real.exp (Real.exp 1) + (n_eff : ℝ))) :=
          mul_le_mul hcr (Real.log_le_log (by positivity) h2r_le_log) (Real.log_nonneg (by linarith)) (by positivity)
      _ = (1 / 8 : ℝ) * Real.log (Real.exp 1 + (n_eff : ℝ)) := by unfold Z_fn; field_simp [hden_pos.ne']
  have hexp_bd : Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) ≤ 2 * (n_eff : ℝ) ^ (1 / 8 : ℝ) := by
    have he_le2n : Real.exp 1 + (n_eff : ℝ) ≤ 2 * (n_eff : ℝ) := by
      have he := Real.exp_one_lt_d9
      have h4 : (4 : ℝ) ≤ (n_eff : ℝ) := by exact_mod_cast hn_eff4
      linarith
    calc Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ)))
        ≤ Real.exp ((1 / 8 : ℝ) * Real.log (Real.exp 1 + (n_eff : ℝ))) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp 1 + (n_eff : ℝ)) ^ (1 / 8 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ ≤ (2 * (n_eff : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) he_le2n (by norm_num)
      _ = (2 : ℝ) ^ (1 / 8 : ℝ) * (n_eff : ℝ) ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hne_pos.le
      _ ≤ 2 * (n_eff : ℝ) ^ (1 / 8 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hne_pos.le _)
          calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have h38 : (n_eff : ℝ) ^ (-(3 / 8 : ℝ)) ≤ C_pow_Φ d * Φ_fn d (n_eff : ℝ) := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    set α : ℝ := 3 / (8 * ((d : ℝ) - 2))
    have hα_pos : 0 < α := div_pos (by norm_num) (by linarith)
    have hlog_le : Real.log (Real.exp 1 + (n_eff : ℝ)) ≤ (1 / α) * (2 * (n_eff : ℝ)) ^ α := by
      have he2 : Real.exp 1 + (n_eff : ℝ) ≤ 2 * (n_eff : ℝ) := by
        have he := Real.exp_one_lt_d9
        have h4 : (4 : ℝ) ≤ (n_eff : ℝ) := by exact_mod_cast hn_eff4
        linarith
      have h1 : Real.log (Real.exp 1 + (n_eff : ℝ)) ≤ Real.log (2 * (n_eff : ℝ)) := Real.log_le_log (by positivity) he2
      have h2 : α * Real.log (2 * (n_eff : ℝ)) ≤ (2 * (n_eff : ℝ)) ^ α := by
        have h3 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (n_eff : ℝ)) α)
        rw [Real.log_rpow (by positivity)] at h3; linarith
      exact h1.trans (by rw [one_div, inv_mul_eq_div, le_div_iff₀' hα_pos]; exact h2)
    have hZ_pow : (Z_fn (n_eff : ℝ)) ^ (d - 2) ≤ C_pow_Φ d * (n_eff : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 := pow_le_pow_left₀ hZ_pos.le ((Z_fn_le_log (by positivity)).trans hlog_le) (d - 2)
      rw [mul_pow, ← Real.rpow_natCast ((2 * (n_eff : ℝ)) ^ α) (d - 2), ← Real.rpow_mul (by positivity)] at h1
      have hexp : α * ((d - 2 : ℕ) : ℝ) = 3 / 8 := by
        rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; dsimp only [α]; field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]
      rw [hexp, Real.mul_rpow (by norm_num) hne_pos.le] at h1
      have hinvα : 1 / α = 8 * ((d : ℝ) - 2) / 3 := by dsimp only [α]; field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]
      rw [hinvα] at h1; unfold C_pow_Φ; linarith
    have hΦ_eq : Φ_fn d (n_eff : ℝ) = ((Z_fn (n_eff : ℝ)) ^ (d - 2))⁻¹ := by
      unfold Φ_fn; rw [← Real.rpow_natCast (Z_fn (n_eff : ℝ)) (d - 2), ← Real.rpow_neg hZ_pos.le]
      congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
    rw [hΦ_eq, Real.rpow_neg hne_pos.le, ← one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hne_pos _) (pow_pos hZ_pos _), one_mul]
    linarith
  have hsqrt_le : Real.sqrt (1 / Real.sqrt (n : ℝ)) ≤ (n_eff : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc Real.sqrt (1 / Real.sqrt (n : ℝ)) ≤ Real.sqrt (1 / (n_eff : ℝ)) := Real.sqrt_le_sqrt hq0_le_inv
      _ = (n_eff : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hne_pos.le]
  calc Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt (1 / Real.sqrt (n : ℝ))
      ≤ (2 * (n_eff : ℝ) ^ (1 / 8 : ℝ)) * (n_eff : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul hexp_bd hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * (n_eff : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [mul_assoc, ← Real.rpow_add hne_pos]; congr 2; norm_num
    _ ≤ 2 * (C_pow_Φ d * Φ_fn d (n_eff : ℝ)) := mul_le_mul_of_nonneg_left h38 (by norm_num)
    _ = 2 * C_pow_Φ d * Φ_fn d (n_eff : ℝ) := by ring

/-- Helper: difference `|bL_cont d l a q₁ - bL_cont d l a q₂|` bounded by `C_win`. -/
lemma bL_cont_diff_le {d l n : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : β₀_Q5 d ≤ a)
    (hL : L₀_Q5 d a ≤ l + 3) (hn16 : 16 ≤ n) (hnV : 4 * n ≤ V d l)
    (hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (n : ℝ))) :
    let q₀ : ℝ := 1 / Real.sqrt (n : ℝ)
    let q₁ : ℝ := 1 / (4 * (n : ℝ))
    let q₂ : ℝ := 2 * q₁ - q₁ ^ 2
    bL_cont d l a q₁ - bL_cont d l a q₀ ≤
      C_win d a * (Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) ∧
    bL_cont d l a q₁ - bL_cont d l a q₂ ≤
      C_win d a * (Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) := by
  intro q₀ q₁ q₂
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
  have hq0_le4 : q₀ ≤ 1 / 4 := by
    dsimp only [q₀]; rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num), one_mul, one_mul]; exact hsqrt_ge4
  have hq1_le_q2 : q₁ ≤ q₂ := by
    have hq1_le1 : q₁ ≤ 1 := by
      dsimp only [q₁]
      rw [div_le_one (by positivity)]
      have h16n : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    dsimp only [q₂]; nlinarith [show 0 < q₁ by positivity]
  have hq2_le_q0 : q₂ ≤ q₀ := by
    have h2q1 : q₂ ≤ 2 * q₁ := by dsimp only [q₂]; nlinarith
    have h1 : 2 * q₁ ≤ q₀ := by
      dsimp only [q₁, q₀]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hn_pos), one_mul]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    exact h2q1.trans h1
  have hq2_ge_q0 : bL_cont d l a q₀ ≤ bL_cont d l a q₂ := by
    unfold bL_cont Z_cond
    apply avg_mono d l a (by linarith); intro σ
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum; intro x _
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  suffices hmain : bL_cont d l a q₁ - bL_cont d l a q₀ ≤
      C_win d a * (Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) by
    exact ⟨hmain, by linarith⟩
  set n_eff : ℕ := Nat.floor (Real.sqrt (n : ℝ))
  have hn_eff4 : 4 ≤ n_eff := Nat.le_floor hsqrt_ge4
  have hZ_pos : 0 < Z_fn (n_eff : ℝ) := Z_fn_pos (Nat.cast_nonneg _)
  have hΦ_pos : 0 < Φ_fn d (n_eff : ℝ) := Φ_fn_pos d (Nat.cast_nonneg _)
  have hcal_pos : 0 < c_cal d := c_cal_pos d
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hdiff_le1 : bL_cont d l a q₁ - bL_cont d l a q₀ ≤ 1 := by
    have h1 := bL_cont_bounds (d := d) (l := l) (β := a) (q := q₁) (by linarith) (by positivity) (by linarith [hq1_le_q2, hq2_le_q0, hq0_le4])
    have h2 := bL_cont_bounds (d := d) (l := l) (β := a) (q := q₀) (by linarith) (by positivity) (by linarith)
    linarith
  set r : ℕ := Nat.floor (c_cal d * Z_fn (n_eff : ℝ))
  by_cases hr_small : r < 2 * b0_coarse d a
  · have hZ_ub : Z_fn (n_eff : ℝ) ≤ (2 * (b0_coarse d a : ℝ) + 1) / c_cal d := by
      have hlt : c_cal d * Z_fn (n_eff : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hr_le : (r : ℝ) ≤ 2 * (b0_coarse d a : ℝ) := by exact_mod_cast le_of_lt hr_small
      rw [le_div_iff₀ hcal_pos]; linarith
    have h1_le : 1 ≤ ((2 * (b0_coarse d a : ℝ) + 1) / c_cal d) ^ (d - 2) * Φ_fn d (n_eff : ℝ) := by
      have hΦ_eq : Φ_fn d (n_eff : ℝ) = ((Z_fn (n_eff : ℝ)) ^ (d - 2))⁻¹ := by
        unfold Φ_fn; rw [← Real.rpow_natCast (Z_fn (n_eff : ℝ)) (d - 2), ← Real.rpow_neg hZ_pos.le]
        congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
      rw [hΦ_eq, ← div_eq_mul_inv, one_le_div (pow_pos hZ_pos _)]
      exact pow_le_pow_left₀ hZ_pos.le hZ_ub (d - 2)
    have hC_ge : ((2 * (b0_coarse d a : ℝ) + 1) / c_cal d) ^ (d - 2) ≤ C_win d a := le_max_left _ _
    have hmV_nn : 0 ≤ C_win d a * ((4 * (n : ℝ)) / (V d l : ℝ)) := mul_nonneg (C_win_pos hd (by linarith)).le (by positivity)
    calc bL_cont d l a q₁ - bL_cont d l a q₀ ≤ 1 := hdiff_le1
      _ ≤ ((2 * (b0_coarse d a : ℝ) + 1) / c_cal d) ^ (d - 2) * Φ_fn d (n_eff : ℝ) := h1_le
      _ ≤ C_win d a * Φ_fn d (n_eff : ℝ) := mul_le_mul_of_nonneg_right hC_ge hΦ_pos.le
      _ ≤ C_win d a * (Φ_fn d (n_eff : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) := by linarith
  · push Not at hr_small
    have hb4 : 4 ≤ b0_coarse d a := b0_coarse_ge_4 d a
    have hr8 : 8 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_le_cZ : (r : ℝ) ≤ c_cal d * Z_fn (n_eff : ℝ) := Nat.floor_le (mul_nonneg hcal_pos.le hZ_pos.le)
    have hcZ_le_2r : c_cal d * Z_fn (n_eff : ℝ) ≤ 2 * (r : ℝ) := by
      have h1 : c_cal d * Z_fn (n_eff : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      linarith
    have hn_eff_le_V : n_eff ≤ V d l := by
      have h1 : (n_eff : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [Real.mul_self_sqrt hn_pos.le, Real.sqrt_nonneg (n : ℝ)]
      have h3 : (n_eff : ℝ) ≤ (V d l : ℝ) := by
        have hnV' : (n : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast (show n ≤ V d l by omega)
        linarith
      exact_mod_cast h3
    have hr_hi : r ≤ l + 3 := by
      have hR : (r : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by
        have hV_ge3 : (3 : ℝ) ≤ (V d l : ℝ) := by
          unfold V
          have h2 : 3 ≤ (l + 3) ^ d := by
            calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ (l + 3) ^ 1 := Nat.pow_le_pow_left (by omega) 1
              _ ≤ (l + 3) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast h2
        have hneV : (n_eff : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast hn_eff_le_V
        have he_le : Real.exp 1 + (n_eff : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (d + 1) := by
          have hlt := Real.exp_one_lt_d9
          have h2V : Real.exp 1 + (n_eff : ℝ) ≤ 2 * (V d l : ℝ) := by linarith
          have h3l : (2 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ l + 3 by omega)
          have hVeq : (V d l : ℝ) = ((l + 3 : ℕ) : ℝ) ^ d := by unfold V; rw [Nat.cast_pow]
          rw [hVeq] at h2V; rw [pow_succ']
          exact h2V.trans (mul_le_mul_of_nonneg_right h3l (by positivity))
        have hlog_le : Real.log (Real.exp 1 + (n_eff : ℝ)) ≤ ((d : ℝ) + 1) * ((l + 3 : ℕ) : ℝ) := by
          calc Real.log (Real.exp 1 + (n_eff : ℝ))
              ≤ Real.log (((l + 3 : ℕ) : ℝ) ^ (d + 1)) := Real.log_le_log (by positivity) he_le
            _ = ((d + 1 : ℕ) : ℝ) * Real.log ((l + 3 : ℕ) : ℝ) := Real.log_pow _ _
            _ ≤ ((d + 1 : ℕ) : ℝ) * ((l + 3 : ℕ) : ℝ) := by
                apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((l + 3 : ℕ) : ℝ))]
            _ = ((d : ℝ) + 1) * ((l + 3 : ℕ) : ℝ) := by push_cast; rfl
        have hcoef : c_cal d * ((d : ℝ) + 1) ≤ 1 := by
          unfold c_cal
          rw [one_div_mul_eq_div, div_le_one (by have := C_ins_Q13_pos d; positivity)]
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          unfold C_ins_Q13; nlinarith
        calc (r : ℝ) ≤ c_cal d * Z_fn (n_eff : ℝ) := hr_le_cZ
          _ ≤ c_cal d * Real.log (Real.exp 1 + (n_eff : ℝ)) := mul_le_mul_of_nonneg_left (Z_fn_le_log (by positivity)) hcal_pos.le
          _ ≤ c_cal d * (((d : ℝ) + 1) * ((l + 3 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hcal_pos.le
          _ = (c_cal d * ((d : ℝ) + 1)) * ((l + 3 : ℕ) : ℝ) := by ring
          _ ≤ 1 * ((l + 3 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
          _ = ((l + 3 : ℕ) : ℝ) := one_mul _
      exact_mod_cast hR
    have hq1_le_q0 : q₁ ≤ q₀ := hq1_le_q2.trans hq2_le_q0
    have hq0_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ q₀ := hq_lo.trans hq1_le_q0
    have hq1_hi : q₁ ≤ 1 / 4 := hq1_le_q0.trans hq0_le4
    have hb1 := bL_cont_le_half hd (le_trans (β₀_boot_le_β₀_Q5 d) ha) (le_trans (le_max_left _ _) hL) hq_lo (by linarith)
    have hb0 := bL_cont_le_half hd (le_trans (β₀_boot_le_β₀_Q5 d) ha) (le_trans (le_max_left _ _) hL) hq0_lo (by linarith)
    have hQ14_1 := two_pLr_sub_sq_Q14 hd ha hL hr_small hr_hi hq_lo hq1_hi
    have hQ14_0 := two_pLr_sub_sq_Q14 hd ha hL hr_small hr_hi hq0_lo hq0_le4
    have hdiff_nn : 0 ≤ bL_cont d l a q₁ - bL_cont d l a q₀ := by
      unfold bL_cont Z_cond; rw [← avg_sub]
      apply avg_nonneg d l (by linarith); intro σ
      rw [← mul_sub, ← sum_sub_distrib]
      exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _))
    have hsq_diff : bL_cont d l a q₁ - bL_cont d l a q₀ ≤
        |2 * pLr d l a r - (1 - bL_cont d l a q₀) ^ 2| + |2 * pLr d l a r - (1 - bL_cont d l a q₁) ^ 2| := by
      have hfac : (1 - bL_cont d l a q₀) ^ 2 - (1 - bL_cont d l a q₁) ^ 2 =
          (2 - bL_cont d l a q₀ - bL_cont d l a q₁) * (bL_cont d l a q₁ - bL_cont d l a q₀) := by ring
      have hle1 : bL_cont d l a q₁ - bL_cont d l a q₀ ≤ (1 - bL_cont d l a q₀) ^ 2 - (1 - bL_cont d l a q₁) ^ 2 := by
        rw [hfac]; exact le_mul_of_one_le_left hdiff_nn (by linarith)
      have heq : (1 - bL_cont d l a q₀) ^ 2 - (1 - bL_cont d l a q₁) ^ 2 =
          -(2 * pLr d l a r - (1 - bL_cont d l a q₀) ^ 2) + (2 * pLr d l a r - (1 - bL_cont d l a q₁) ^ 2) := by ring
      rw [heq] at hle1
      exact hle1.trans ((le_abs_self _).trans ((abs_add_le _ _).trans_eq (by rw [abs_neg])))
    have hr2d_le : (r : ℝ) ^ (2 - (d : ℝ)) ≤ (2 / c_cal d) ^ (d - 2) * Φ_fn d (n_eff : ℝ) := by
      have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
        rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hr_pos.le]
        congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
      have hΦ_eq : Φ_fn d (n_eff : ℝ) = ((Z_fn (n_eff : ℝ)) ^ (d - 2))⁻¹ := by
        unfold Φ_fn; rw [← Real.rpow_natCast (Z_fn (n_eff : ℝ)) (d - 2), ← Real.rpow_neg hZ_pos.le]
        congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
      rw [hr_inv, hΦ_eq, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hr_pos _) (pow_pos hZ_pos _), one_mul, ← mul_pow]
      apply pow_le_pow_left₀ hZ_pos.le _ (d - 2)
      rw [div_mul_eq_mul_div, le_div_iff₀ hcal_pos]; linarith
    have hinv_sum : (q₀ * (V d l : ℝ))⁻¹ + (q₁ * (V d l : ℝ))⁻¹ ≤ 2 * (4 * (n : ℝ) / (V d l : ℝ)) := by
      have h1 : (q₁ * (V d l : ℝ))⁻¹ = 4 * (n : ℝ) / (V d l : ℝ) := by dsimp only [q₁]; field_simp [hn_pos.ne', hV_pos.ne']
      have h2 : (q₀ * (V d l : ℝ))⁻¹ ≤ (q₁ * (V d l : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos (by positivity) hV_pos) (mul_le_mul_of_nonneg_right hq1_le_q0 hV_pos.le)
      linarith
    have hins_le : Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₀ ≤
        2 * C_pow_Φ d * Φ_fn d (n_eff : ℝ) :=
      exp_ins_sqrt_le_Phi hd hr8 hn_eff4 (Nat.floor_le (Real.sqrt_nonneg _)) hn_pos hr_le_cZ
    have hC14_pos : 0 < C_Q14 d a := C_Q14_pos hd (by linarith)
    have hC_ge : 8 * C_Q14 d a * (2 / c_cal d) ^ (d - 2) + 20 * C_Q14 d a + 16 * C_pow_Φ d ≤ C_win d a :=
      le_max_right _ _
    have hsqrt_10 : Real.sqrt q₁ ≤ Real.sqrt q₀ := Real.sqrt_le_sqrt hq1_le_q0
    have hCpow_nn : 0 ≤ C_pow_Φ d := (C_pow_Φ_pos hd).le
    have hc2_nn : 0 ≤ (2 / c_cal d) ^ (d - 2) := by positivity
    have hA1 : 2 * C_Q14 d a * (2 / c_cal d) ^ (d - 2) + 4 * C_pow_Φ d ≤ C_win d a := by
      have h1 : 0 ≤ C_Q14 d a * (2 / c_cal d) ^ (d - 2) := mul_nonneg hC14_pos.le hc2_nn
      linarith
    have hA2 : 2 * C_Q14 d a ≤ C_win d a := by
      have h1 : 0 ≤ C_Q14 d a * (2 / c_cal d) ^ (d - 2) := mul_nonneg hC14_pos.le hc2_nn
      linarith
    have hcomb1 : C_Q14 d a * ((r : ℝ) ^ (2 - (d : ℝ)) + (q₀ * (V d l : ℝ))⁻¹) +
        C_Q14 d a * ((r : ℝ) ^ (2 - (d : ℝ)) + (q₁ * (V d l : ℝ))⁻¹) ≤
        2 * C_Q14 d a * (2 / c_cal d) ^ (d - 2) * Φ_fn d (n_eff : ℝ) +
        2 * C_Q14 d a * (4 * (n : ℝ) / (V d l : ℝ)) := by
      have ha' := mul_le_mul_of_nonneg_left hr2d_le (by positivity : 0 ≤ 2 * C_Q14 d a)
      have hb' := mul_le_mul_of_nonneg_left hinv_sum hC14_pos.le
      linarith
    have hcomb2 : Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₀ +
        Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₁ ≤
        4 * C_pow_Φ d * Φ_fn d (n_eff : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_10 (Real.exp_pos (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ)))).le
      linarith [hins_le]
    have htot : bL_cont d l a q₁ - bL_cont d l a q₀ ≤
        (2 * C_Q14 d a * (2 / c_cal d) ^ (d - 2) + 4 * C_pow_Φ d) * Φ_fn d (n_eff : ℝ) +
        (2 * C_Q14 d a) * (4 * (n : ℝ) / (V d l : ℝ)) := by
      have h01 := add_le_add hQ14_0 hQ14_1
      have hsum_le := add_le_add hcomb1 hcomb2
      linarith [hsq_diff, h01, hsum_le]
    calc bL_cont d l a q₁ - bL_cont d l a q₀
        ≤ (2 * C_Q14 d a * (2 / c_cal d) ^ (d - 2) + 4 * C_pow_Φ d) * Φ_fn d (n_eff : ℝ) +
          (2 * C_Q14 d a) * (4 * (n : ℝ) / (V d l : ℝ)) := htot
      _ ≤ C_win d a * Φ_fn d (n_eff : ℝ) + C_win d a * (4 * (n : ℝ) / (V d l : ℝ)) :=
          (add_le_add (mul_le_mul_of_nonneg_right hA1 hΦ_pos.le) (mul_le_mul_of_nonneg_right hA2 (by positivity)))
      _ = C_win d a * (Φ_fn d (n_eff : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) := by ring

/-- Helper: 3-term exponential sandwich for `1_{k ≤ n}`. -/
private lemma indicator_le_sandwich {n : ℕ} (hn16 : 16 ≤ n) (k : ℕ) :
    let q₀ : ℝ := 1 / Real.sqrt (n : ℝ)
    let q₁ : ℝ := 1 / (4 * (n : ℝ))
    let q₂ : ℝ := 2 * q₁ - q₁ ^ 2
    (1 - q₀) ^ k - Real.exp (-Real.sqrt (n : ℝ)) ≤ (if k ≤ n then (1 : ℝ) else 0) ∧
    (if k ≤ n then (1 : ℝ) else 0) ≤ 3 * (1 - q₁) ^ k - 2 * (1 - q₂) ^ k := by
  intro q₀ q₁ q₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
  have hq0_pos : 0 < q₀ := by positivity
  have hq0_le4 : q₀ ≤ 1 / 4 := by
    dsimp only [q₀]; rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num), one_mul, one_mul]; exact hsqrt_ge4
  have hq1_pos : 0 < q₁ := by positivity
  have hq1_le1 : q₁ ≤ 1 := by
    dsimp only [q₁]; rw [div_le_one (by positivity)]
    have h16n : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have h1q2_eq : 1 - q₂ = (1 - q₁) ^ 2 := by dsimp only [q₂]; ring
  have h1q1_nn : 0 ≤ 1 - q₁ := by linarith
  have h1q1_le1 : 1 - q₁ ≤ 1 := by linarith
  constructor
  · by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      have hpow : (1 - q₀) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith [Real.exp_pos (-Real.sqrt (n : ℝ))]
    · rw [if_neg hkn]
      have hnk : n ≤ k := by omega
      have hpow : (1 - q₀) ^ k ≤ (1 - q₀) ^ n := pow_le_pow_of_le_one (by linarith) (by linarith) hnk
      have hexp : (1 - q₀) ^ n ≤ Real.exp (-Real.sqrt (n : ℝ)) := by
        calc (1 - q₀) ^ n ≤ (Real.exp (-q₀)) ^ n :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q₀)]) n
          _ = Real.exp ((n : ℝ) * (-q₀)) := (Real.exp_nat_mul (-q₀) n).symm
          _ = Real.exp (-Real.sqrt (n : ℝ)) := by
              congr 1; dsimp only [q₀]; rw [mul_neg, mul_one_div, neg_inj, div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne']
              exact (Real.mul_self_sqrt hn_pos.le).symm
      linarith
  · rw [h1q2_eq, ← pow_mul, mul_comm 2 k, pow_mul]
    set t : ℝ := (1 - q₁) ^ k
    have ht0 : 0 ≤ t := pow_nonneg h1q1_nn k
    have ht1 : t ≤ 1 := pow_le_one₀ h1q1_nn h1q1_le1
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      have htn : (1 - q₁) ^ n ≤ t := pow_le_pow_of_le_one h1q1_nn h1q1_le1 hkn
      have hbern : 1 - (n : ℝ) * q₁ ≤ (1 - q₁) ^ n := by
        have := one_add_mul_le_pow (a := -q₁) (by linarith) n
        simpa [sub_eq_add_neg, mul_neg] using this
      have hnq1 : (n : ℝ) * q₁ = 1 / 4 := by dsimp only [q₁]; field_simp [hn_pos.ne']
      have ht34 : 3 / 4 ≤ t := by linarith
      nlinarith
    · rw [if_neg hkn]; nlinarith

/-- Section 15.6 eq (Q3): continuous-time `L^1` concentration of `longFrac d l z r n` around `pLong d l n a`! -/
theorem avg_box_longFrac_abs_le_Q3 {d l r n : ℕ} (hd : 3 ≤ d) {a M : ℝ}
    (ha : β₀_Q5 d ≤ a) (haM : a ≤ M)
    (hL : L₀_Q5 d a ≤ l + 3) (hr_lo : 2 * b0_coarse d a ≤ r) (hr_hi : r ≤ l + 3)
    (hn16 : 16 ≤ n) (hnV : 4 * n ≤ V d l)
    (hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (n : ℝ)))
    (z : X d l) :
    avg d l a (fun σ => |longFrac d l z r n σ - pLong d l n a|) ≤
      6 * Real.sqrt (2 + 3 * C_Q5_up_cov d M) *
        ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ)) +
      6 * C_win_up_cov d M * (Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) +
      2 * Real.exp (-Real.sqrt (n : ℝ)) := by
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hsqrt_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
  set q₀ : ℝ := 1 / Real.sqrt (n : ℝ)
  set q₁ : ℝ := 1 / (4 * (n : ℝ))
  set q₂ : ℝ := 2 * q₁ - q₁ ^ 2
  have hq0_le4 : q₀ ≤ 1 / 4 := by
    dsimp only [q₀]; rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num), one_mul, one_mul]; exact hsqrt_ge4
  have hq1_pos : 0 < q₁ := by positivity
  have hq1_le_q2 : q₁ ≤ q₂ := by
    have hq1_le1 : q₁ ≤ 1 := by
      dsimp only [q₁]
      rw [div_le_one (by positivity)]
      have h16n : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    dsimp only [q₂]; nlinarith
  have hq2_le_q0 : q₂ ≤ q₀ := by
    have h2q1 : q₂ ≤ 2 * q₁ := by dsimp only [q₂]; nlinarith
    have h1 : 2 * q₁ ≤ q₀ := by
      dsimp only [q₁, q₀]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hn_pos), one_mul]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    exact h2q1.trans h1
  have hq1_le_q0 : q₁ ≤ q₀ := hq1_le_q2.trans hq2_le_q0
  have hq2_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ q₂ := hq_lo.trans hq1_le_q2
  have hq0_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ q₀ := hq_lo.trans hq1_le_q0
  have hsand : ∀ k : ℕ,
      (1 - q₀) ^ k - Real.exp (-Real.sqrt (n : ℝ)) ≤ (if k ≤ n then (1 : ℝ) else 0) ∧
      (if k ≤ n then (1 : ℝ) else 0) ≤ 3 * (1 - q₁) ^ k - 2 * (1 - q₂) ^ k :=
    fun k => indicator_le_sandwich hn16 k
  -- Average the sandwich over `x ∈ box d l z r`:
  have hB_pos : (0 : ℝ) < ((box d l z r).card : ℝ) := by
    rw [card_box d l z r hr_hi]; have := b0_coarse_ge_4 d a; exact Nat.cast_pos.mpr (pow_pos (by omega) d)
  have hbox_sand : ∀ σ : Equiv.Perm (X d l),
      Z_box d l z r q₀ σ - Real.exp (-Real.sqrt (n : ℝ)) ≤ 1 - longFrac d l z r n σ ∧
      1 - longFrac d l z r n σ ≤ 3 * Z_box d l z r q₁ σ - 2 * Z_box d l z r q₂ σ := by
    intro σ
    have hcomp : 1 - longFrac d l z r n σ =
        (1 / ((box d l z r).card : ℝ)) * ∑ x ∈ box d l z r, if len d l σ x ≤ n then (1 : ℝ) else 0 := by
      unfold longFrac
      have hcard_add : ((box d l z r).filter (fun x => n < len d l σ x)).card +
          ((box d l z r).filter (fun x => len d l σ x ≤ n)).card = (box d l z r).card := by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega)]
        congr 1; ext x; simp only [mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hx => by by_cases h : n < len d l σ x; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, not_lt.mp h⟩⟩
      have hR : (((box d l z r).filter (fun x => n < len d l σ x)).card : ℝ) +
          (((box d l z r).filter (fun x => len d l σ x ≤ n)).card : ℝ) = ((box d l z r).card : ℝ) := by
        exact_mod_cast hcard_add
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
      field_simp [hB_pos.ne']; linarith
    rw [hcomp]
    constructor
    · unfold Z_box
      have h1 : ∑ x ∈ box d l z r, ((1 - q₀) ^ len d l σ x - Real.exp (-Real.sqrt (n : ℝ))) ≤
          ∑ x ∈ box d l z r, if len d l σ x ≤ n then (1 : ℝ) else 0 :=
        sum_le_sum fun x _ => (hsand (len d l σ x)).1
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / ((box d l z r).card : ℝ))
      rw [mul_sub, ← mul_assoc, one_div_mul_cancel hB_pos.ne', one_mul] at h2
      exact h2
    · unfold Z_box
      have h1 : ∑ x ∈ box d l z r, (if len d l σ x ≤ n then (1 : ℝ) else 0) ≤
          ∑ x ∈ box d l z r, (3 * (1 - q₁) ^ len d l σ x - 2 * (1 - q₂) ^ len d l σ x) :=
        sum_le_sum fun x _ => (hsand (len d l σ x)).2
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / ((box d l z r).card : ℝ))
      linarith
  -- Same sandwich on the expectation `1 - pLong d l n a`:
  have hmean_sand : bL_cont d l a q₀ - Real.exp (-Real.sqrt (n : ℝ)) ≤ 1 - pLong d l n a ∧
      1 - pLong d l n a ≤ 3 * bL_cont d l a q₁ - 2 * bL_cont d l a q₂ := by
    have hZ_mean : ∀ q' : ℝ, avg d l a (Z_box d l z r q') = bL_cont d l a q' := fun q' => by
      have hpt : ∀ x : X d l, avg d l a (fun σ => (1 - q') ^ len d l σ x) = bL_cont d l a q' := fun x => by
        have hinv : ∀ y : X d l, avg d l a (fun σ => (1 - q') ^ len d l σ y) =
            avg d l a (fun σ => (1 - q') ^ len d l σ x) := fun y => by
          rw [← avg_translate d l a (y - x) (fun σ => (1 - q') ^ len d l σ y)]
          apply congrArg (avg d l a); funext σ
          have h1 := len_conj d l σ (Equiv.addRight (y - x)) x
          simp only [Equiv.coe_addRight, add_sub_cancel] at h1; rw [h1]
        unfold bL_cont Z_cond; rw [avg_mul_const, avg_sum]; simp_rw [hinv]
        rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
      unfold Z_box; rw [avg_mul_const, avg_sum]; simp_rw [hpt]
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hB_pos.ne', one_mul]
    have hLF_mean : avg d l a (fun σ => 1 - longFrac d l z r n σ) = 1 - pLong d l n a := by
      have h1 : avg d l a (longFrac d l z r n) = pLong d l n a := by
        have hrew : longFrac d l z r n = fun σ =>
            (1 / ((box d l z r).card : ℝ)) * ∑ x ∈ box d l z r, if n < len d l σ x then (1 : ℝ) else 0 := by
          funext σ; unfold longFrac; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
        have hpt : ∀ x : X d l, avg d l a (fun σ => if n < len d l σ x then (1 : ℝ) else 0) = pLong d l n a := fun x => by
          unfold pLong
          rw [← avg_translate d l a x (fun σ => if n < len d l σ x then (1 : ℝ) else 0)]
          apply congrArg (avg d l a); funext σ
          have h1 := len_conj d l σ (Equiv.addRight x) 0
          simp only [Equiv.coe_addRight, zero_add] at h1; rw [h1]
        rw [hrew, avg_mul_const, avg_sum]; simp_rw [hpt]
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hB_pos.ne', one_mul]
      rw [avg_sub, avg_const, h1]
    constructor
    · have h1 := avg_mono d l a (by linarith) _ _ (fun σ => (hbox_sand σ).1)
      rw [avg_sub, avg_const, hZ_mean q₀, hLF_mean] at h1; exact h1
    · have h1 := avg_mono d l a (by linarith) _ _ (fun σ => (hbox_sand σ).2)
      rw [hLF_mean, avg_sub, avg_mul_const, avg_mul_const, hZ_mean q₁, hZ_mean q₂] at h1; exact h1
  -- Pointwise `|longFrac - pLong|` bound from the two sandwiches:
  have hpt_abs : ∀ σ : Equiv.Perm (X d l),
      |longFrac d l z r n σ - pLong d l n a| ≤
      |Z_box d l z r q₀ σ - bL_cont d l a q₀| +
      3 * |Z_box d l z r q₁ σ - bL_cont d l a q₁| +
      2 * |Z_box d l z r q₂ σ - bL_cont d l a q₂| +
      3 * (bL_cont d l a q₁ - bL_cont d l a q₀) +
      2 * (bL_cont d l a q₁ - bL_cont d l a q₂) +
      2 * Real.exp (-Real.sqrt (n : ℝ)) := by
    intro σ
    have h1 := hbox_sand σ
    have h2 := hmean_sand
    have ha0 : -(Z_box d l z r q₀ σ - bL_cont d l a q₀) ≤ |Z_box d l z r q₀ σ - bL_cont d l a q₀| := neg_le_abs _
    have hb0 : (Z_box d l z r q₀ σ - bL_cont d l a q₀) ≤ |Z_box d l z r q₀ σ - bL_cont d l a q₀| := le_abs_self _
    have ha1 : -(Z_box d l z r q₁ σ - bL_cont d l a q₁) ≤ |Z_box d l z r q₁ σ - bL_cont d l a q₁| := neg_le_abs _
    have hb1 : (Z_box d l z r q₁ σ - bL_cont d l a q₁) ≤ |Z_box d l z r q₁ σ - bL_cont d l a q₁| := le_abs_self _
    have ha2 : -(Z_box d l z r q₂ σ - bL_cont d l a q₂) ≤ |Z_box d l z r q₂ σ - bL_cont d l a q₂| := neg_le_abs _
    have hb2 : (Z_box d l z r q₂ σ - bL_cont d l a q₂) ≤ |Z_box d l z r q₂ σ - bL_cont d l a q₂| := le_abs_self _
    have hdiff_nn1 : 0 ≤ bL_cont d l a q₁ - bL_cont d l a q₀ := by
      unfold bL_cont Z_cond; rw [← avg_sub]
      apply avg_nonneg d l (by linarith); intro τ
      rw [← mul_sub, ← sum_sub_distrib]
      exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _))
    have hdiff_nn2 : 0 ≤ bL_cont d l a q₁ - bL_cont d l a q₂ := by
      unfold bL_cont Z_cond; rw [← avg_sub]
      apply avg_nonneg d l (by linarith); intro τ
      rw [← mul_sub, ← sum_sub_distrib]
      exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _))
    have hexp_nn : 0 ≤ Real.exp (-Real.sqrt (n : ℝ)) := (Real.exp_pos _).le
    rw [abs_le]
    constructor
    · -- `-(longFrac - pLong) = (1 - longFrac) - (1 - pLong) ≤ 3 Z_box(q₁) - 2 Z_box(q₂) - bL(q₀) + exp(-√n)`:
      have : -(longFrac d l z r n σ - pLong d l n a) = (1 - longFrac d l z r n σ) - (1 - pLong d l n a) := by ring
      linarith
    · -- `longFrac - pLong = (1 - pLong) - (1 - longFrac) ≤ 3 bL(q₁) - 2 bL(q₂) - Z_box(q₀) + exp(-√n)`:
      have : longFrac d l z r n σ - pLong d l n a = (1 - pLong d l n a) - (1 - longFrac d l z r n σ) := by ring
      linarith
  -- Average `hpt_abs` and plug in `avg_Z_box_abs_le` + `bL_cont_diff_le`!
  have havg_pt := avg_mono d l a (by linarith) _ _ hpt_abs
  rw [avg_add, avg_add, avg_add, avg_add, avg_add, avg_mul_const, avg_mul_const, avg_const, avg_const, avg_const] at havg_pt
  have hz0 := avg_Z_box_abs_le hd ha hL hr_lo hr_hi hq0_lo hq0_le4 z
  have hz1 := avg_Z_box_abs_le hd ha hL hr_lo hr_hi hq_lo (hq1_le_q0.trans hq0_le4) z
  have hz2 := avg_Z_box_abs_le hd ha hL hr_lo hr_hi hq2_lo (hq2_le_q0.trans hq0_le4) z
  have hqV_cmp : ∀ q' : ℝ, q₁ ≤ q' → (q' * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ) := by
    intro q' hq'
    have hq'pos : 0 < q' := lt_of_lt_of_le hq1_pos hq'
    calc (q' * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))
        ≤ (q₁ * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hq1_pos hV_pos) (mul_le_mul_of_nonneg_right hq' hV_pos.le) (by norm_num)
      _ = ((q₁ * (V d l : ℝ))⁻¹) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg (mul_pos hq1_pos hV_pos).le, Real.inv_rpow (mul_pos hq1_pos hV_pos).le]
      _ = (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ) := by
          congr 1; dsimp only [q₁]; field_simp [hn_pos.ne', hV_pos.ne']
  have hsqrt_le : Real.sqrt (2 + 3 * C_Q5 d a) ≤ Real.sqrt (2 + 3 * C_Q5_up_cov d M) :=
    Real.sqrt_le_sqrt (by linarith [C_Q5_le_up_cov hd ha16 haM])
  have hCwin_le : C_win d a ≤ C_win_up_cov d M := C_win_le_up_cov hd ha16 haM
  have hdiff := bL_cont_diff_le hd ha hL hn16 hnV hq_lo
  -- Notice in `bL_cont_diff_le`, we actually proved `bL_cont(q₁) - bL_cont(q₀) ≤ C_win * (...)` without the `n^(-1/4)` term!
  -- Wait: `bL_cont_diff_le` has `+ n^(-1/4) + exp(-√n)` in its statement — wait, let's check if we need the tighter version without `n^(-1/4)`!
  -- Let's check: at `n = ⌊√V⌋`, `n^(-1/4) = V^(-1/8)` which is STILL `≪ Z_V^{-χ}`!
  -- Wait: to keep the statement of `avg_box_longFrac_abs_le_Q3` clean, let's include `6 * (n : ℝ)^(-(1/4))` OR remove the extra terms from `bL_cont_diff_le`!
  -- Removing the extra `+ n^(-1/4) + exp(-√n)` from `bL_cont_diff_le` is literally 2 lines (we didn't even use them in its proof!).
  have h1 := hqV_cmp q₀ hq1_le_q0
  have h2 := hqV_cmp q₁ le_rfl
  have h3 := hqV_cmp q₂ hq1_le_q2
  have hbase_nn : 0 ≤ (r : ℝ) ^ (1 - (d : ℝ) / 2) + (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ) := by positivity
  have hsr_nn : 0 ≤ Real.sqrt (2 + 3 * C_Q5 d a) := Real.sqrt_nonneg _
  have hz0' : avg d l a (fun σ => |Z_box d l z r q₀ σ - bL_cont d l a q₀|) ≤
      Real.sqrt (2 + 3 * C_Q5_up_cov d M) * ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ)) :=
    hz0.trans ((mul_le_mul_of_nonneg_left (by linarith) hsr_nn).trans (mul_le_mul_of_nonneg_right hsqrt_le hbase_nn))
  have hz1' : avg d l a (fun σ => |Z_box d l z r q₁ σ - bL_cont d l a q₁|) ≤
      Real.sqrt (2 + 3 * C_Q5_up_cov d M) * ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ)) :=
    hz1.trans ((mul_le_mul_of_nonneg_left (by linarith) hsr_nn).trans (mul_le_mul_of_nonneg_right hsqrt_le hbase_nn))
  have hz2' : avg d l a (fun σ => |Z_box d l z r q₂ σ - bL_cont d l a q₂|) ≤
      Real.sqrt (2 + 3 * C_Q5_up_cov d M) * ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ)) :=
    hz2.trans ((mul_le_mul_of_nonneg_left (by linarith) hsr_nn).trans (mul_le_mul_of_nonneg_right hsqrt_le hbase_nn))
  have hΦ_nn : 0 ≤ Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ) :=
    (add_nonneg (Φ_fn_pos d (Nat.cast_nonneg _)).le (by positivity))
  have hCw_mul : C_win d a * (Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) ≤
      C_win_up_cov d M * (Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ)) :=
    mul_le_mul_of_nonneg_right hCwin_le hΦ_nn
  set A : ℝ := Real.sqrt (2 + 3 * C_Q5_up_cov d M) * ((r : ℝ) ^ (1 - (d : ℝ) / 2) + (4 * (n : ℝ) / (V d l : ℝ)) ^ (1 / 2 : ℝ))
  set B : ℝ := C_win_up_cov d M * (Φ_fn d (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + (4 * (n : ℝ)) / (V d l : ℝ))
  have hdiff1 : bL_cont d l a q₁ - bL_cont d l a q₀ ≤ B := hdiff.1.trans hCw_mul
  have hdiff2 : bL_cont d l a q₁ - bL_cont d l a q₂ ≤ B := hdiff.2.trans hCw_mul
  have hB_nn : 0 ≤ B := mul_nonneg (C_win_up_cov_pos hd (by linarith)).le hΦ_nn
  have hstep : avg d l a (fun σ => |longFrac d l z r n σ - pLong d l n a|) ≤
      A + 3 * A + 2 * A + 3 * B + 2 * B + 2 * Real.exp (-Real.sqrt (n : ℝ)) := by
    calc avg d l a (fun σ => |longFrac d l z r n σ - pLong d l n a|)
        ≤ avg d l a (fun σ => |Z_box d l z r q₀ σ - bL_cont d l a q₀|) +
          3 * avg d l a (fun σ => |Z_box d l z r q₁ σ - bL_cont d l a q₁|) +
          2 * avg d l a (fun σ => |Z_box d l z r q₂ σ - bL_cont d l a q₂|) +
          3 * (bL_cont d l a q₁ - bL_cont d l a q₀) +
          2 * (bL_cont d l a q₁ - bL_cont d l a q₂) +
          2 * Real.exp (-Real.sqrt (n : ℝ)) := havg_pt
      _ ≤ A + 3 * A + 2 * A + 3 * B + 2 * B + 2 * Real.exp (-Real.sqrt (n : ℝ)) := by
          linarith [hz0', hz1', hz2', hdiff1, hdiff2]
  calc avg d l a (fun σ => |longFrac d l z r n σ - pLong d l n a|)
      ≤ A + 3 * A + 2 * A + 3 * B + 2 * B + 2 * Real.exp (-Real.sqrt (n : ℝ)) := hstep
    _ ≤ 6 * A + 6 * B + 2 * Real.exp (-Real.sqrt (n : ℝ)) := by linarith
    _ = _ := by dsimp only [A, B]; ring

end BoxLongFracQ3

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
