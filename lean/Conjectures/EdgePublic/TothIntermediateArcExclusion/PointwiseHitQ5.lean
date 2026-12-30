import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
import Conjectures.EdgePublic.TothIntermediateArcExclusion.Rank1Det
import Conjectures.EdgePublic.TothIntermediateArcExclusion.TreeSparsity
import Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNash
import Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposure
import Conjectures.EdgePublic.TothIntermediateArcExclusion.PhysTrajBwd
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVariancePrep
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseGeometry
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDetours
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseCapacity
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DetourFlowEnergy
import Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrapBase
import Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAssign
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAvg
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
import Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitPrep

namespace Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitQ5

open Finset
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.Rank1Det
open Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposure
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PhysTrajBwd
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVariancePrep
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseGeometry
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDetours
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseCapacity
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DetourFlowEnergy
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAssign
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAvg
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitPrep


section PointwiseQ5DiscreteAndContinuous

/-- Logarithmic exponent `A_pt d` for the pointwise hitting-weight bound. -/
noncomputable def A_pt (d : ℕ) : ℝ :=
  1 / γ_7 d + 1 / ξ_8 d + 1

lemma A_pt_pos {d : ℕ} (hd : 3 ≤ d) : 0 < A_pt d := by
  unfold A_pt
  have := γ_7_pos d
  have := ξ_8_pos (d := d) (by omega)
  positivity

/-- Explicit helper bounding `D_star d R` and `L_star d b R` by powers of `log (2 + R)`. -/
noncomputable def C_Dstar (d : ℕ) : ℝ :=
  10 / (Real.log 2) ^ (1 / γ_7 d) + 2 * (((d : ℝ) + 1) / c_7 d) ^ (1 / γ_7 d)

noncomputable def C_Lstar (d b : ℕ) : ℝ :=
  1 / (Real.log 2) ^ (1 / ξ_8 d) + (((d : ℝ) + 1) / c_8 d b) ^ (1 / ξ_8 d)

lemma C_Dstar_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C_Dstar d := by
  unfold C_Dstar
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have := c_7_pos d
  positivity

lemma C_Lstar_pos {d b : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) : 0 < C_Lstar d b := by
  unfold C_Lstar
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have := c_8_pos (d := d) (b := b) (by omega) hb
  positivity

lemma D_star_le_log_rpow {d R : ℕ} (hd : 3 ≤ d) :
    (D_star d R : ℝ) ≤ C_Dstar d * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log (2 + (R : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hγ : 0 < γ_7 d := γ_7_pos d
  have hc7 : 0 < c_7 d := c_7_pos d
  have hlog_pow : (Real.log 2) ^ (1 / γ_7 d) ≤ (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) :=
    Real.rpow_le_rpow hlog2.le hlogR (by positivity)
  have h10 : (10 : ℝ) ≤ (10 / (Real.log 2) ^ (1 / γ_7 d)) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog2 _)]
    exact mul_le_mul_of_nonneg_left hlog_pow (by norm_num)
  set X := (((d : ℝ) + 1) / c_7 d * Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d)
  have hX_eq : X = (((d : ℝ) + 1) / c_7 d) ^ (1 / γ_7 d) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) :=
    Real.mul_rpow (by positivity) (by linarith)
  unfold D_star C_Dstar
  change ((max 10 (Nat.ceil X) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  apply max_le
  · push_cast
    exact h10.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg (by linarith) _))
  · by_cases hX1 : X ≤ 1
    · have hceil1 : (Nat.ceil X : ℝ) ≤ 1 := by exact_mod_cast Nat.ceil_le.mpr hX1
      have h1_le_10 : (Nat.ceil X : ℝ) ≤ 10 := by linarith
      exact h1_le_10.trans (h10.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (by linarith) _)))
    · push Not at hX1
      have hceil2 : (Nat.ceil X : ℝ) ≤ 2 * X := by
        have := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
        linarith
      calc (Nat.ceil X : ℝ) ≤ 2 * X := hceil2
        _ = (2 * (((d : ℝ) + 1) / c_7 d) ^ (1 / γ_7 d)) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) := by
            rw [hX_eq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (Real.rpow_nonneg (by linarith) _)

lemma L_star_le_log_rpow {d b R : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) :
    L_star d b R ≤ C_Lstar d b * (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log (2 + (R : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hξ : 0 < ξ_8 d := ξ_8_pos (by omega)
  have hc8 : 0 < c_8 d b := c_8_pos (by omega) hb
  have hlog_pow : (Real.log 2) ^ (1 / ξ_8 d) ≤ (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d) :=
    Real.rpow_le_rpow hlog2.le hlogR (by positivity)
  have h1 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ (1 / ξ_8 d)) * (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d) := by
    rw [div_mul_eq_mul_div, one_mul, one_le_div (Real.rpow_pos_of_pos hlog2 _)]
    exact hlog_pow
  unfold L_star C_Lstar
  apply max_le
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg (by linarith) _))
  · rw [Real.mul_rpow (by positivity) (by linarith)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.rpow_nonneg (by linarith) _)

noncomputable def C_hcrit_pt (d b : ℕ) (β : ℝ) : ℝ :=
  max ((5120 / β) * C_Lstar d b * (96 * C_near_pt d * C_Dstar d +
        C_far_pt d / (Real.log 2) ^ (1 / γ_7 d + 1)))
      (128 * C_exc d b β * C_Dstar d / (Real.log 2) ^ (1 / ξ_8 d + 1))

lemma C_hcrit_pt_pos {d b : ℕ} {β : ℝ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hβ : 1 ≤ β) :
    0 < C_hcrit_pt d b β := by
  unfold C_hcrit_pt
  have := C_exc_pos (d := d) (b := b) (by omega) (by linarith)
  have := C_Dstar_pos hd
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

lemma h_crit_pt_le {d b R : ℕ} {β : ℝ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hβ : 1 ≤ β) (hR : 1 ≤ R) :
    h_crit_pt d b R β ≤ C_hcrit_pt d b β * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log (2 + (R : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hlog_pos : 0 < Real.log (2 + (R : ℝ)) := lt_of_lt_of_le hlog2 hlogR
  have hγ : 0 < γ_7 d := γ_7_pos d
  have hξ : 0 < ξ_8 d := ξ_8_pos (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have h1R_le_2R : 1 + (R : ℝ) ≤ 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hinvR : 1 / (R : ℝ) ≤ 2 / (1 + (R : ℝ)) := by
    rw [div_le_div_iff₀ hR_pos (by positivity)]; linarith
  have hD := D_star_le_log_rpow (R := R) hd
  have hL := L_star_le_log_rpow (b := b) (R := R) hd hb
  have hAp_split1 : (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d) *
      ((Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) * Real.log (2 + (R : ℝ))) =
      (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
    unfold A_pt
    rw [← Real.rpow_add_one hlog_pos.ne', ← Real.rpow_add hlog_pos]
    congr 1; ring
  have hAp_split2 : (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d) *
      (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d + 1) = (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
    unfold A_pt; rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hAp_split3 : (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) *
      (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1) = (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
    unfold A_pt; rw [← Real.rpow_add hlog_pos]; congr 1; ring
  unfold h_crit_pt C_hcrit_pt
  apply max_le
  · have hcf : C_far_pt d ≤
        (C_far_pt d / (Real.log 2) ^ (1 / γ_7 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d + 1) := by
      have hp : (Real.log 2) ^ (1 / γ_7 d + 1) ≤ (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d + 1) :=
        Real.rpow_le_rpow hlog2.le hlogR (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog2 _)]
      exact mul_le_mul_of_nonneg_left hp (C_far_pt_pos hd).le
    have hinner : 96 * C_near_pt d * (D_star d R : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d ≤
        (96 * C_near_pt d * C_Dstar d + C_far_pt d / (Real.log 2) ^ (1 / γ_7 d + 1)) *
          (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d + 1) := by
      have h1 : 96 * C_near_pt d * (D_star d R : ℝ) * Real.log (2 + (R : ℝ)) ≤
          (96 * C_near_pt d * C_Dstar d) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d + 1) := by
        rw [Real.rpow_add_one hlog_pos.ne']
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num : (0 : ℝ) ≤ 96) (C_near_pt_pos hd).le)) hlog_pos.le
        exact hmul.trans (le_of_eq (by ring))
      linarith
    have hnum : (2560 / β) * L_star d b R *
        (96 * C_near_pt d * (D_star d R : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) ≤
        (2560 / β) * C_Lstar d b * (96 * C_near_pt d * C_Dstar d +
          C_far_pt d / (Real.log 2) ^ (1 / γ_7 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
      have hprod := mul_le_mul hL hinner (by have := C_near_pt_pos hd; have := C_far_pt_pos hd; positivity)
        (mul_nonneg (C_Lstar_pos hd hb).le (Real.rpow_nonneg hlog_pos.le _))
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2560 / β)
      rw [mul_assoc (2560 / β)]
      refine hmul.trans (le_of_eq ?_)
      rw [← hAp_split2]; ring
    calc (2560 / β) * L_star d b R * (96 * C_near_pt d * (D_star d R : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) / (R : ℝ)
        = (2560 / β) * L_star d b R * (96 * C_near_pt d * (D_star d R : ℝ) * Real.log (2 + (R : ℝ)) + C_far_pt d) * (1 / (R : ℝ)) := by ring
      _ ≤ ((2560 / β) * C_Lstar d b * (96 * C_near_pt d * C_Dstar d +
            C_far_pt d / (Real.log 2) ^ (1 / γ_7 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (A_pt d)) * (2 / (1 + (R : ℝ))) :=
          mul_le_mul hnum hinvR (by positivity)
            (by have := C_Lstar_pos hd hb; have := C_near_pt_pos hd; have := C_Dstar_pos hd; have := C_far_pt_pos hd; positivity)
      _ = ((5120 / β) * C_Lstar d b * (96 * C_near_pt d * C_Dstar d +
            C_far_pt d / (Real.log 2) ^ (1 / γ_7 d + 1))) * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h1_le : (1 : ℝ) ≤ (1 / (Real.log 2) ^ (1 / ξ_8 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1) := by
      have hp : (Real.log 2) ^ (1 / ξ_8 d + 1) ≤ (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1) :=
        Real.rpow_le_rpow hlog2.le hlogR (by positivity)
      rw [div_mul_eq_mul_div, one_mul, one_le_div (Real.rpow_pos_of_pos hlog2 _)]; exact hp
    have hD_ap : (D_star d R : ℝ) ≤
        (C_Dstar d / (Real.log 2) ^ (1 / ξ_8 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
      calc (D_star d R : ℝ) ≤ C_Dstar d * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) * 1 := by rw [mul_one]; exact hD
        _ ≤ C_Dstar d * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) *
              ((1 / (Real.log 2) ^ (1 / ξ_8 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1)) :=
            mul_le_mul_of_nonneg_left h1_le (mul_nonneg (C_Dstar_pos hd).le (Real.rpow_nonneg hlog_pos.le _))
        _ = (C_Dstar d / (Real.log 2) ^ (1 / ξ_8 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
            rw [← hAp_split3]; ring
    have hCexc := (C_exc_pos (d := d) (b := b) (β := β) (by omega) (by linarith)).le
    calc 64 * C_exc d b β * (D_star d R : ℝ) / (R : ℝ)
        = (64 * C_exc d b β * (D_star d R : ℝ)) * (1 / (R : ℝ)) := by ring
      _ ≤ (64 * C_exc d b β * ((C_Dstar d / (Real.log 2) ^ (1 / ξ_8 d + 1)) * (Real.log (2 + (R : ℝ))) ^ (A_pt d))) *
            (2 / (1 + (R : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_ap (by positivity)) hinvR (by positivity)
            (by have := C_Dstar_pos hd; positivity)
      _ = (128 * C_exc d b β * C_Dstar d / (Real.log 2) ^ (1 / ξ_8 d + 1)) *
            ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

open Classical in
/-- Pointwise bad event `badPtEvent` at slice `u` (defined top-level to avoid `isDefEq` unfolding). -/
private def badPtEvent {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hb1 : 1 ≤ b) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3) (hN1 : 1 ≤ N)
    (β q h : ℝ) (x i : X d l) (G : (SwitchCfg d l N × SoftCfg d l) → Prop) (u : Fin N)
    (cfg : SwitchCfg d l N × SoftCfg d l) : Prop :=
  let m := (l + 3) / b
  let y_i := blockOf d l b i
  let R := torusDist d m y_i (blockOf d l b x)
  let p := β / (N : ℝ)
  let B_fn := fun c : SwitchCfg d l N × SoftCfg d l =>
    expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)
  let gG := goodGeom d l N b Prod.fst (uDirty hN1 u) B_fn G
  let rad := radiusR d l N b Prod.fst (uDirty hN1 u) B_fn G
  let W' := coarseExt d l N b (by have := (Nat.le_div_iff_mul_le hb1).mpr hL; omega)
    Prod.fst (uDirty hN1 u) B_fn G (scaledTruncV x p q h u)
  let cL := coarseLoad d l N b hd hbM hL Prod.fst (uDirty hN1 u) B_fn G
  ¬ G cfg ∨
  (G cfg ∧ ¬ gG cfg) ∨
  (gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg)) ∨
  (gG cfg ∧ ∃ z : TPt d m, torusDist d m y_i z ≤ 2 * R ∧ D_star d R < rad cfg z) ∨
  (gG cfg ∧ ∃ e ∈ nearEdges d m y_i R, L_star d b R < (cL cfg e : ℝ)) ∨
  (gG cfg ∧ ∃ s ∈ range (Nat.log 2 m + 1), ∃ e ∈ shellEdges d m y_i R s, L_shell d b R s < (cL cfg e : ℝ))

open Classical in
/-- Usable quiet slice predicate (defined top-level to avoid `isDefEq` unfolding of `singlePinV`). -/
private def isUsablePt {d l N : ℕ} (β q h : ℝ) (x : X d l)
    (cfg : SwitchCfg d l N × SoftCfg d l) (u : Fin N) : Prop :=
  let ex := extractExposure d l N {x} cfg.1 cfg.2
  let hval := extractExposure_valid d l N {x} cfg.1 cfg.2
  u ∈ quietSlices ex ∧
  holeDirichlet ex (u.val * K_edge d l)
    (fun y => min (singlePinV x ex hval (β / (N : ℝ)) q (u.val * K_edge d l) y) h) ≤ 20 * h / β

open Classical in
/-- Per-slice failure probability bound for the pointwise good event `G_pt(u)`! -/
private theorem prob_not_goodPt_perSlice_le {d l N b : ℕ} [NeZero ((l + 3) / b)]
    {β p_eff M0 q h p_G : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hb1 : 1 ≤ b) (hbM : 6 * LatticeNash.M_star d ≤ b) (hN1 : 1 ≤ N)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (x i : X d l)
    (hR1 : 1 ≤ torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x))
    (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (hG_fail : ∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_G)
    (hsparse : ∀ (u : Fin N) (S : Finset (X d l)),
      (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
        M0 * (1 + (rad : ℝ)) ^ alpha_coarse) →
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G cfg ∧ S ⊆ expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)),
        jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_eff ^ S.card)
    (u : Fin N) :
    ∑ cfg ∈ univ.filter (badPtEvent hd hb1 hbM hL hN1 β q h x i G u), jointWeight d l N (β / (N : ℝ)) q cfg ≤
      p_G +
      C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) /
        (1 + (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x) : ℝ)) +
      100 * C_10 d b 2 * min 1 ((h * (q * (V d l : ℝ))) ^ (-2 : ℝ)) +
      ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d) /
        (1 + (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x) : ℝ)) := by
  let m := (l + 3) / b
  let y_i := blockOf d l b i
  let R := torusDist d m y_i (blockOf d l b x)
  let p := β / (N : ℝ)
  let t := q * (V d l : ℝ)
  let B_fn := fun c : SwitchCfg d l N × SoftCfg d l =>
    expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)
  let gG := goodGeom d l N b Prod.fst (uDirty hN1 u) B_fn G
  let rad := radiusR d l N b Prod.fst (uDirty hN1 u) B_fn G
  let W' := coarseExt d l N b (by have := (Nat.le_div_iff_mul_le hb1).mpr hL; omega)
    Prod.fst (uDirty hN1 u) B_fn G (scaledTruncV x p q h u)
  let cL := coarseLoad d l N b hd hbM hL Prod.fst (uDirty hN1 u) B_fn G
  let badPt := badPtEvent hd hb1 hbM hL hN1 β q h x i G u
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hNpos]
    have h1 := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith)
    linarith
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp_pos.le hp_le1 hq0.le (by linarith)
  have hw_sum : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg = 1 :=
    sum_jointWeight_eq_one d l N p q
  have hmarg : ∀ τ : SwitchCfg d l N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => cfg.1 = τ),
        jointWeight d l N p q cfg = bernWeight d l N p τ := sum_jointWeight_filter_fst p q
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le hb1).mpr (by omega)
  have hRm : R ≤ m := by
    unfold R torusDist; rw [Finset.sup_le_iff]; intro j _
    exact (min_le_left _ _).trans (ZMod.val_lt _).le
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  -- Term 2: `G ∧ ¬ gG`
  have hE2 : ∑ cfg ∈ univ.filter (fun cfg => G cfg ∧ ¬ gG cfg), jointWeight d l N p q cfg ≤
      C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) := by
    have hraw := prob_not_goodGeom_le hd hβ hb hN hL hM0 hp0 hp_le
      (jointWeight d l N p q) hw_nn hw_sum Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u)
    refine hraw.trans ?_
    let k := m / 100
    have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr (by omega)
    have hm_le : (m : ℝ) ≤ 200 * (k : ℝ) := by
      have h1 : m < (k + 1) * 100 := (Nat.lt_div_mul_add (a := m) (b := 100) (by norm_num)).trans_eq (by ring)
      have h2 : m ≤ 200 * k := by omega
      have h2R : (m : ℝ) ≤ ((200 * k : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2R; exact h2R
    have h1R_le_2m : 1 + (R : ℝ) ≤ 2 * (m : ℝ) := by
      have : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hRm
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    have hpe := rpow_mul_exp_neg_le (c_b_pos d) (γ_b_pos d) (Nat.cast_nonneg k) (d + 1)
    have hmd1 : (m : ℝ) ^ (d + 1) * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) ≤
        (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1) := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le (d + 1)
      rw [mul_pow] at hp
      calc (m : ℝ) ^ (d + 1) * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d))
          ≤ ((200 : ℝ) ^ (d + 1) * (k : ℝ) ^ (d + 1)) * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = (200 : ℝ) ^ (d + 1) * ((k : ℝ) ^ (d + 1) * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpe (by positivity)
    have hmul_bd : (m : ℝ) ^ d * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) * (1 + (R : ℝ)) ≤
        2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1) := by
      calc (m : ℝ) ^ d * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) * (1 + (R : ℝ))
          ≤ (m : ℝ) ^ d * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1R_le_2m (by positivity)
        _ = 2 * ((m : ℝ) ^ (d + 1) * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d))) := by rw [pow_succ]; ring
        _ ≤ 2 * ((200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) :=
            mul_le_mul_of_nonneg_left hmd1 (by norm_num)
        _ = _ := by ring
    rw [mul_div_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (C_b_pos d).le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (R : ℝ))]
    exact hmul_bd
  -- Term 3: `gG ∧ coarseMean > (h/10)/8`
  have hE3 : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg)),
      jointWeight d l N p q cfg ≤ 100 * C_10 d b 2 * min 1 ((h * t) ^ (-2 : ℝ)) := by
    have hraw := coarse_mean_tail_Q10 (h := h / 10) (q := q) hd hβ hb hN hL hM0 hp0 hp_le
      (by linarith) hq0 (jointWeight d l N p q) hw_nn hw_sum Prod.fst hmarg G (uDirty hN1 u) B_fn
      (hsparse u) (scaledTruncV x p q h u)
      (fun cfg y => (scaledTruncV_bounds x hp_pos.le hp_le1 hq0 (by linarith) hh0.le u cfg).1 y)
      (fun cfg => (scaledTruncV_bounds x hp_pos.le hp_le1 hq0 (by linarith) hh0.le u cfg).2) 2
    refine hraw.trans ?_
    have ht_pos : 0 < t := mul_pos hq0 (Nat.cast_pos.mpr (V_pos d l))
    have hht_pos : 0 < h * t := mul_pos hh0 ht_pos
    have hrew : ((h / 10) * t) ^ (-(2 : ℕ) : ℝ) = 100 * (h * t) ^ (-2 : ℝ) := by
      rw [show (-(2 : ℕ) : ℝ) = (-2 : ℝ) by norm_num,
        show (h / 10) * t = (h * t) / 10 by ring,
        Real.div_rpow hht_pos.le (by norm_num : (0 : ℝ) ≤ 10),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10),
        show (10 : ℝ) ^ (2 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_cast]
      norm_num; ring
    have hmin_le : min 1 (((h / 10) * t) ^ (-(2 : ℕ) : ℝ)) ≤ 100 * min 1 ((h * t) ^ (-2 : ℝ)) := by
      rw [hrew]
      exact le_trans (min_le_min (by norm_num : (1 : ℝ) ≤ 100) le_rfl)
        (le_of_eq (by rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100), mul_one]))
    calc C_10 d b 2 * min 1 (((h / 10) * t) ^ (-(2 : ℕ) : ℝ))
        ≤ C_10 d b 2 * (100 * min 1 ((h * t) ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmin_le (C_10_pos d b 2).le
      _ = _ := by ring
  -- Term 4: `gG ∧ ∃ z ∈ Ball(y_i, 2 R), D_star d R < rad cfg z`
  let Ball2R : Finset (TPt d m) := univ.filter (fun z : TPt d m => torusDist d m y_i z ≤ 2 * R)
  have hE4 : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ z : TPt d m, torusDist d m y_i z ≤ 2 * R ∧ D_star d R < rad cfg z),
      jointWeight d l N p q cfg ≤ (5 : ℝ) ^ d * C_7 d / (1 + (R : ℝ)) := by
    have hunion : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ z : TPt d m, torusDist d m y_i z ≤ 2 * R ∧ D_star d R < rad cfg z),
        jointWeight d l N p q cfg ≤
        ∑ z ∈ Ball2R, ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ (D_star d R : ℝ) < (rad cfg z : ℝ)),
          jointWeight d l N p q cfg := by
      rw [Finset.sum_filter]
      calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ z ∈ Ball2R,
            if gG cfg ∧ (D_star d R : ℝ) < (rad cfg z : ℝ) then jointWeight d l N p q cfg else 0 :=
          Finset.sum_le_sum fun cfg _ => by
            have hnn : ∀ z ∈ Ball2R, 0 ≤ if gG cfg ∧ (D_star d R : ℝ) < (rad cfg z : ℝ) then jointWeight d l N p q cfg else 0 :=
              fun _ _ => by split_ifs <;> [exact hw_nn cfg; exact le_rfl]
            split_ifs with hc
            · rcases hc with ⟨hg, z, hzB, hgt⟩
              have hgtR : (D_star d R : ℝ) < (rad cfg z : ℝ) := by exact_mod_cast hgt
              calc jointWeight d l N p q cfg =
                  if gG cfg ∧ (D_star d R : ℝ) < (rad cfg z : ℝ) then jointWeight d l N p q cfg else 0 := by
                    rw [if_pos ⟨hg, hgtR⟩]
                _ ≤ _ := Finset.single_le_sum hnn (mem_filter.mpr ⟨mem_univ _, hzB⟩)
            · exact Finset.sum_nonneg hnn
        _ = ∑ z ∈ Ball2R, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
              if gG cfg ∧ (D_star d R : ℝ) < (rad cfg z : ℝ) then jointWeight d l N p q cfg else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    have hD_exp : Real.exp (-c_7 d * (D_star d R : ℝ) ^ (γ_7 d)) ≤ (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by linarith)
      have hc7 : 0 < c_7 d := c_7_pos d
      have hγ : 0 < γ_7 d := γ_7_pos d
      have hD_ge : (((d : ℝ) + 1) / c_7 d * Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) ≤ (D_star d R : ℝ) := by
        unfold D_star
        have hcast : (((d + 1 : ℕ) : ℝ) / c_7 d * Real.log ((2 + R : ℕ) : ℝ)) ^ (1 / γ_7 d) =
            (((d : ℝ) + 1) / c_7 d * Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) := by push_cast; rfl
        rw [← hcast]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 10 _))
      have hpow : ((d : ℝ) + 1) / c_7 d * Real.log (2 + (R : ℝ)) ≤ (D_star d R : ℝ) ^ (γ_7 d) := by
        have h1 := Real.rpow_le_rpow (by positivity) hD_ge hγ.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
        exact h1
      have hmul : ((d : ℝ) + 1) * Real.log (2 + (R : ℝ)) ≤ c_7 d * (D_star d R : ℝ) ^ (γ_7 d) := by
        have := mul_le_mul_of_nonneg_left hpow hc7.le
        rw [show c_7 d * (((d : ℝ) + 1) / c_7 d * Real.log (2 + (R : ℝ))) = ((d : ℝ) + 1) * Real.log (2 + (R : ℝ)) by
          field_simp [hc7.ne']] at this
        exact this
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 + (R : ℝ))]
      apply Real.exp_le_exp.mpr
      push_cast; linarith
    have hcard_B : (Ball2R.card : ℝ) ≤ (5 : ℝ) ^ d * (R : ℝ) ^ d := by
      have hcomm : Ball2R = univ.filter (fun z : TPt d m => torusDist d m z y_i ≤ 2 * R) := by
        ext z; simp [Ball2R, torusDist_comm]
      have h1 : Ball2R.card ≤ (5 * R) ^ d := by
        have hR1' : 1 ≤ R := hR1
        rw [hcomm]
        exact (card_torusBall_le d m y_i (2 * R)).trans (Nat.pow_le_pow_left (by omega) d)
      have hcast : (Ball2R.card : ℝ) ≤ ((5 * R) ^ d : ℕ) := by exact_mod_cast h1
      refine hcast.trans (le_of_eq ?_); push_cast; rw [mul_pow]
    have hfrac : (R : ℝ) ^ d * (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ) ≤ 1 / (1 + (R : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos (by positivity) _) (by positivity), one_mul]
      calc (R : ℝ) ^ d * (1 + (R : ℝ)) ≤ (2 + (R : ℝ)) ^ d * (2 + (R : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ hR_pos.le (by linarith) d) (by linarith) (by positivity) (by positivity)
        _ = (2 + (R : ℝ)) ^ (d + 1) := (pow_succ _ _).symm
    calc _ ≤ ∑ _z ∈ Ball2R, (C_7 d * Real.exp (-c_7 d * (D_star d R : ℝ) ^ (γ_7 d))) :=
          hunion.trans (Finset.sum_le_sum fun z _ =>
            radius_tail_Q7 hd hβ hb hN hL hM0 hp0 hp_le (jointWeight d l N p q) hw_nn hw_sum
              Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u) z (D_star d R : ℝ) (Nat.cast_nonneg _))
      _ = (Ball2R.card : ℝ) * (C_7 d * Real.exp (-c_7 d * (D_star d R : ℝ) ^ (γ_7 d))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((5 : ℝ) ^ d * (R : ℝ) ^ d) * (C_7 d * (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ)) :=
          mul_le_mul hcard_B (mul_le_mul_of_nonneg_left hD_exp (C_7_pos d).le)
            (mul_nonneg (C_7_pos d).le (Real.exp_pos _).le) (by positivity)
      _ = (5 : ℝ) ^ d * C_7 d * ((R : ℝ) ^ d * (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (5 : ℝ) ^ d * C_7 d * (1 / (1 + (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by positivity) (C_7_pos d).le)
      _ = _ := by ring
  -- Term 5: `gG ∧ ∃ e ∈ nearEdges y_i R, L_star d b R < cL cfg e`
  have hE5 : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ e ∈ nearEdges d m y_i R, L_star d b R < (cL cfg e : ℝ)),
      jointWeight d l N p q cfg ≤ (d : ℝ) * (5 : ℝ) ^ d * C_8 d / (1 + (R : ℝ)) := by
    have hunion : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ e ∈ nearEdges d m y_i R, L_star d b R < (cL cfg e : ℝ)),
        jointWeight d l N p q cfg ≤
        ∑ e ∈ nearEdges d m y_i R, ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ L_star d b R < (cL cfg e : ℝ)),
          jointWeight d l N p q cfg := by
      rw [Finset.sum_filter]
      calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ e ∈ nearEdges d m y_i R,
            if gG cfg ∧ L_star d b R < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 :=
          Finset.sum_le_sum fun cfg _ => by
            have hnn : ∀ e ∈ nearEdges d m y_i R, 0 ≤ if gG cfg ∧ L_star d b R < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 :=
              fun _ _ => by split_ifs <;> [exact hw_nn cfg; exact le_rfl]
            split_ifs with hc
            · rcases hc with ⟨hg, e, heN, hgt⟩
              calc jointWeight d l N p q cfg =
                  if gG cfg ∧ L_star d b R < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 := by
                    rw [if_pos ⟨hg, hgt⟩]
                _ ≤ _ := Finset.single_le_sum hnn heN
            · exact Finset.sum_nonneg hnn
        _ = ∑ e ∈ nearEdges d m y_i R, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
              if gG cfg ∧ L_star d b R < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    have hL_exp : Real.exp (-c_8 d b * (L_star d b R) ^ (ξ_8 d)) ≤ (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by linarith)
      have hc8 : 0 < c_8 d b := c_8_pos (by omega) hb1
      have hξ : 0 < ξ_8 d := ξ_8_pos (by omega)
      have hL_ge : (((d : ℝ) + 1) / c_8 d b * Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d) ≤ L_star d b R :=
        le_max_right 1 _
      have hpow : ((d : ℝ) + 1) / c_8 d b * Real.log (2 + (R : ℝ)) ≤ (L_star d b R) ^ (ξ_8 d) := by
        have h1 := Real.rpow_le_rpow (by positivity) hL_ge hξ.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hξ.ne', Real.rpow_one] at h1
        exact h1
      have hmul : ((d : ℝ) + 1) * Real.log (2 + (R : ℝ)) ≤ c_8 d b * (L_star d b R) ^ (ξ_8 d) := by
        have := mul_le_mul_of_nonneg_left hpow hc8.le
        rw [show c_8 d b * (((d : ℝ) + 1) / c_8 d b * Real.log (2 + (R : ℝ))) = ((d : ℝ) + 1) * Real.log (2 + (R : ℝ)) by
          field_simp [hc8.ne']] at this
        exact this
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 + (R : ℝ))]
      apply Real.exp_le_exp.mpr; push_cast; linarith
    have hcard_N : ((nearEdges d m y_i R).card : ℝ) ≤ (d : ℝ) * (5 : ℝ) ^ d * (R : ℝ) ^ d := by
      have hsub : nearEdges d m y_i R ⊆
          (univ.filter (fun v : TPt d m => torusDist d m v y_i ≤ 2 * R)) ×ˢ (univ : Finset (Fin d)) :=
        fun e he => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_of_lt (mem_filter.mp he).2⟩, mem_univ _⟩
      have h1 : (nearEdges d m y_i R).card ≤ d * (5 * R) ^ d := by
        have hR1' : 1 ≤ R := hR1
        calc (nearEdges d m y_i R).card
            ≤ (univ.filter (fun v : TPt d m => torusDist d m v y_i ≤ 2 * R)).card * d := by
              simpa [card_product] using card_le_card hsub
          _ ≤ (5 * R) ^ d * d := Nat.mul_le_mul_right d ((card_torusBall_le d m y_i (2 * R)).trans (Nat.pow_le_pow_left (by omega) d))
          _ = d * (5 * R) ^ d := by ring
      have hcast : ((nearEdges d m y_i R).card : ℝ) ≤ ((d * (5 * R) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      refine hcast.trans (le_of_eq ?_); push_cast; rw [mul_pow]; ring
    have hfrac : (R : ℝ) ^ d * (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ) ≤ 1 / (1 + (R : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos (by positivity) _) (by positivity), one_mul]
      calc (R : ℝ) ^ d * (1 + (R : ℝ)) ≤ (2 + (R : ℝ)) ^ d * (2 + (R : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ hR_pos.le (by linarith) d) (by linarith) (by positivity) (by positivity)
        _ = (2 + (R : ℝ)) ^ (d + 1) := (pow_succ _ _).symm
    calc _ ≤ ∑ _e ∈ nearEdges d m y_i R, (C_8 d * Real.exp (-c_8 d b * (L_star d b R) ^ (ξ_8 d))) :=
          hunion.trans (Finset.sum_le_sum fun e _ =>
            detour_load_tail_Q8 hd hβ hb hN hL hM0 hp0 hp_le (jointWeight d l N p q) hw_nn hw_sum
              Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u) e (L_star d b R) (by linarith [L_star_ge_1 d b R]))
      _ = ((nearEdges d m y_i R).card : ℝ) * (C_8 d * Real.exp (-c_8 d b * (L_star d b R) ^ (ξ_8 d))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) * (5 : ℝ) ^ d * (R : ℝ) ^ d) * (C_8 d * (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ)) :=
          mul_le_mul hcard_N (mul_le_mul_of_nonneg_left hL_exp (C_8_pos d).le)
            (mul_nonneg (C_8_pos d).le (Real.exp_pos _).le) (by positivity)
      _ = (d : ℝ) * (5 : ℝ) ^ d * C_8 d * ((R : ℝ) ^ d * (2 + (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (d : ℝ) * (5 : ℝ) ^ d * C_8 d * (1 / (1 + (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by positivity) (C_8_pos d).le)
      _ = _ := by ring
  -- Term 6: `gG ∧ ∃ s < log₂ m + 1, ∃ e ∈ shellEdges y_i R s, L_shell d b R s < cL cfg e`
  have hE6 : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ s ∈ range (Nat.log 2 m + 1),
        ∃ e ∈ shellEdges d m y_i R s, L_shell d b R s < (cL cfg e : ℝ)),
      jointWeight d l N p q cfg ≤ 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d / (1 + (R : ℝ)) := by
    have hunion : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ s ∈ range (Nat.log 2 m + 1),
          ∃ e ∈ shellEdges d m y_i R s, L_shell d b R s < (cL cfg e : ℝ)),
        jointWeight d l N p q cfg ≤
        ∑ s ∈ range (Nat.log 2 m + 1), ∑ e ∈ shellEdges d m y_i R s,
          ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ L_shell d b R s < (cL cfg e : ℝ)),
            jointWeight d l N p q cfg := by
      rw [Finset.sum_filter]
      calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ s ∈ range (Nat.log 2 m + 1),
            ∑ e ∈ shellEdges d m y_i R s,
              if gG cfg ∧ L_shell d b R s < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 :=
          Finset.sum_le_sum fun cfg _ => by
            have hnn_s : ∀ s ∈ range (Nat.log 2 m + 1), 0 ≤ ∑ e ∈ shellEdges d m y_i R s,
                if gG cfg ∧ L_shell d b R s < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 :=
              fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hw_nn cfg; exact le_rfl]
            split_ifs with hc
            · rcases hc with ⟨hg, s, hs, e, heS, hgt⟩
              have hnn_e : ∀ e' ∈ shellEdges d m y_i R s, 0 ≤ if gG cfg ∧ L_shell d b R s < (cL cfg e' : ℝ) then jointWeight d l N p q cfg else 0 :=
                fun _ _ => by split_ifs <;> [exact hw_nn cfg; exact le_rfl]
              calc jointWeight d l N p q cfg =
                  if gG cfg ∧ L_shell d b R s < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 := by
                    rw [if_pos ⟨hg, hgt⟩]
                _ ≤ ∑ e' ∈ shellEdges d m y_i R s,
                    if gG cfg ∧ L_shell d b R s < (cL cfg e' : ℝ) then jointWeight d l N p q cfg else 0 :=
                    Finset.single_le_sum hnn_e heS
                _ ≤ _ := Finset.single_le_sum hnn_s hs
            · exact Finset.sum_nonneg hnn_s
        _ = ∑ s ∈ range (Nat.log 2 m + 1), ∑ e ∈ shellEdges d m y_i R s,
              ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                if gG cfg ∧ L_shell d b R s < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    have hper_s : ∀ s ∈ range (Nat.log 2 m + 1),
        ∑ e ∈ shellEdges d m y_i R s,
          ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ L_shell d b R s < (cL cfg e : ℝ)),
            jointWeight d l N p q cfg ≤
        (2 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d / (1 + (R : ℝ))) * (2 : ℝ) ^ (-(s : ℝ)) := by
      intro s _
      have hLs_exp : Real.exp (-c_8 d b * (L_shell d b R s) ^ (ξ_8 d)) ≤
          (2 + (2 : ℝ) ^ s * (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (2 + (2 : ℝ) ^ s * (R : ℝ)) := by
          have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ s * (R : ℝ) := by positivity
          exact Real.log_nonneg (by linarith)
        have hc8 : 0 < c_8 d b := c_8_pos (by omega) hb1
        have hξ : 0 < ξ_8 d := ξ_8_pos (by omega)
        have hLs_ge : (((d : ℝ) + 1) / c_8 d b * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ))) ^ (1 / ξ_8 d) ≤
            L_shell d b R s := le_max_right 1 _
        have hpow : ((d : ℝ) + 1) / c_8 d b * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ)) ≤
            (L_shell d b R s) ^ (ξ_8 d) := by
          have h1 := Real.rpow_le_rpow (by positivity) hLs_ge hξ.le
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hξ.ne', Real.rpow_one] at h1
          exact h1
        have hmul : ((d : ℝ) + 1) * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ)) ≤
            c_8 d b * (L_shell d b R s) ^ (ξ_8 d) := by
          have := mul_le_mul_of_nonneg_left hpow hc8.le
          rw [show c_8 d b * (((d : ℝ) + 1) / c_8 d b * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ))) =
              ((d : ℝ) + 1) * Real.log (2 + (2 : ℝ) ^ s * (R : ℝ)) by field_simp [hc8.ne']] at this
          exact this
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 + (2 : ℝ) ^ s * (R : ℝ))]
        apply Real.exp_le_exp.mpr; push_cast; linarith
      have hcard_sh : ((shellEdges d m y_i R s).card : ℝ) ≤ (d : ℝ) * (9 : ℝ) ^ d * ((2 : ℝ) ^ s * (R : ℝ)) ^ d := by
        have hsub : shellEdges d m y_i R s ⊆
            (univ.filter (fun v : TPt d m => torusDist d m v y_i ≤ 2 ^ (s + 2) * R)) ×ˢ (univ : Finset (Fin d)) :=
          fun e he => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_of_lt (mem_filter.mp he).2.2⟩, mem_univ _⟩
        have h2 : 2 * (2 ^ (s + 2) * R) + 1 ≤ 9 * (2 ^ s * R) := by
          have hR1' : 1 ≤ R := hR1
          have h2p : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
          have hpos : 1 ≤ 2 ^ s * R := Nat.mul_pos (Nat.two_pow_pos s) hR1'
          rw [h2p]; nlinarith
        have h1 : (shellEdges d m y_i R s).card ≤ d * (9 * (2 ^ s * R)) ^ d := by
          calc (shellEdges d m y_i R s).card
              ≤ (univ.filter (fun v : TPt d m => torusDist d m v y_i ≤ 2 ^ (s + 2) * R)).card * d := by
                simpa [card_product] using card_le_card hsub
            _ ≤ (9 * (2 ^ s * R)) ^ d * d :=
                Nat.mul_le_mul_right d ((card_torusBall_le d m y_i _).trans (Nat.pow_le_pow_left h2 d))
            _ = d * (9 * (2 ^ s * R)) ^ d := by ring
        have hcast : ((shellEdges d m y_i R s).card : ℝ) ≤ ((d * (9 * (2 ^ s * R)) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
        refine hcast.trans (le_of_eq ?_); push_cast; rw [mul_pow]; ring
      have hfrac : ((2 : ℝ) ^ s * (R : ℝ)) ^ d * (2 + (2 : ℝ) ^ s * (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ) ≤
          (2 / (1 + (R : ℝ))) * (2 : ℝ) ^ (-(s : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div,
          div_le_div_iff₀ (pow_pos (by positivity) _) (by positivity)]
        have h1R_le : 1 + (R : ℝ) ≤ 2 * (R : ℝ) := by
          have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
          linarith
        have h1s_le : (1 + (R : ℝ)) * (2 : ℝ) ^ s ≤ 2 * (2 + (2 : ℝ) ^ s * (R : ℝ)) := by
          have h1 : (1 + (R : ℝ)) * (2 : ℝ) ^ s ≤ (2 * (R : ℝ)) * (2 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right h1R_le (by positivity)
          linarith
        calc ((2 : ℝ) ^ s * (R : ℝ)) ^ d * ((1 + (R : ℝ)) * (2 : ℝ) ^ s)
            ≤ (2 + (2 : ℝ) ^ s * (R : ℝ)) ^ d * (2 * (2 + (2 : ℝ) ^ s * (R : ℝ))) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) d) h1s_le (by positivity) (by positivity)
          _ = 2 * (2 + (2 : ℝ) ^ s * (R : ℝ)) ^ (d + 1) := by rw [pow_succ]; ring
      calc ∑ e ∈ shellEdges d m y_i R s,
              ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ L_shell d b R s < (cL cfg e : ℝ)),
                jointWeight d l N p q cfg
          ≤ ∑ _e ∈ shellEdges d m y_i R s, (C_8 d * Real.exp (-c_8 d b * (L_shell d b R s) ^ (ξ_8 d))) :=
            Finset.sum_le_sum fun e _ =>
              detour_load_tail_Q8 hd hβ hb hN hL hM0 hp0 hp_le (jointWeight d l N p q) hw_nn hw_sum
                Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u) e (L_shell d b R s) (by linarith [L_shell_ge_1 d b R s])
        _ = ((shellEdges d m y_i R s).card : ℝ) * (C_8 d * Real.exp (-c_8 d b * (L_shell d b R s) ^ (ξ_8 d))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d : ℝ) * (9 : ℝ) ^ d * ((2 : ℝ) ^ s * (R : ℝ)) ^ d) *
              (C_8 d * (2 + (2 : ℝ) ^ s * (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ)) :=
            mul_le_mul hcard_sh (mul_le_mul_of_nonneg_left hLs_exp (C_8_pos d).le)
              (mul_nonneg (C_8_pos d).le (Real.exp_pos _).le) (by positivity)
        _ = (d : ℝ) * (9 : ℝ) ^ d * C_8 d *
              (((2 : ℝ) ^ s * (R : ℝ)) ^ d * (2 + (2 : ℝ) ^ s * (R : ℝ)) ^ (-(d + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (d : ℝ) * (9 : ℝ) ^ d * C_8 d * ((2 / (1 + (R : ℝ))) * (2 : ℝ) ^ (-(s : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by positivity) (C_8_pos d).le)
        _ = _ := by ring
    calc _ ≤ ∑ s ∈ range (Nat.log 2 m + 1), (2 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d / (1 + (R : ℝ))) * (2 : ℝ) ^ (-(s : ℝ)) :=
          hunion.trans (Finset.sum_le_sum hper_s)
      _ = (2 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d / (1 + (R : ℝ))) * ∑ s ∈ range (Nat.log 2 m + 1), (2 : ℝ) ^ (-(s : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d / (1 + (R : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left (geom_half_sum_le_two _) (by have := C_8_pos d; positivity)
      _ = _ := by ring
  -- Combine all 6 bad events via pointwise indicator union bound:
  have hcomb_pt : ∑ cfg ∈ univ.filter badPt, jointWeight d l N p q cfg ≤
      (∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => G cfg ∧ ¬ gG cfg), jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg)), jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ z : TPt d m, torusDist d m y_i z ≤ 2 * R ∧ D_star d R < rad cfg z),
        jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ e ∈ nearEdges d m y_i R, L_star d b R < (cL cfg e : ℝ)),
        jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ s ∈ range (Nat.log 2 m + 1),
        ∃ e ∈ shellEdges d m y_i R s, L_shell d b R s < (cL cfg e : ℝ)), jointWeight d l N p q cfg) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro cfg _
    have hw := hw_nn cfg
    have hnn1 : 0 ≤ if ¬ G cfg then jointWeight d l N p q cfg else 0 := by split_ifs <;> first | exact hw | exact le_rfl
    have hnn2 : 0 ≤ if G cfg ∧ ¬ gG cfg then jointWeight d l N p q cfg else 0 := by split_ifs <;> first | exact hw | exact le_rfl
    have hnn3 : 0 ≤ if gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg) then jointWeight d l N p q cfg else 0 := by split_ifs <;> first | exact hw | exact le_rfl
    have hnn4 : 0 ≤ if gG cfg ∧ ∃ z : TPt d m, torusDist d m y_i z ≤ 2 * R ∧ D_star d R < rad cfg z then jointWeight d l N p q cfg else 0 := by split_ifs <;> first | exact hw | exact le_rfl
    have hnn5 : 0 ≤ if gG cfg ∧ ∃ e ∈ nearEdges d m y_i R, L_star d b R < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 := by split_ifs <;> first | exact hw | exact le_rfl
    have hnn6 : 0 ≤ if gG cfg ∧ ∃ s ∈ range (Nat.log 2 m + 1), ∃ e ∈ shellEdges d m y_i R s, L_shell d b R s < (cL cfg e : ℝ) then jointWeight d l N p q cfg else 0 := by split_ifs <;> first | exact hw | exact le_rfl
    by_cases hbad : badPt cfg
    · rw [if_pos hbad]
      unfold badPt badPtEvent at hbad; dsimp only at hbad
      rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
      · rw [if_pos h1]; linarith
      · rw [if_pos h2]; linarith
      · rw [if_pos h3]; linarith
      · rw [if_pos h4]; linarith
      · rw [if_pos h5]; linarith
      · rw [if_pos h6]; linarith
    · rw [if_neg hbad]; linarith
  have hG_fail' : ∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N p q cfg ≤ p_G := hG_fail
  have hsum6 : (∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => G cfg ∧ ¬ gG cfg), jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg)), jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ z : TPt d m, torusDist d m y_i z ≤ 2 * R ∧ D_star d R < rad cfg z),
        jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ e ∈ nearEdges d m y_i R, L_star d b R < (cL cfg e : ℝ)),
        jointWeight d l N p q cfg) +
      (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ s ∈ range (Nat.log 2 m + 1),
        ∃ e ∈ shellEdges d m y_i R s, L_shell d b R s < (cL cfg e : ℝ)), jointWeight d l N p q cfg) ≤
      p_G +
      C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) +
      100 * C_10 d b 2 * min 1 ((h * t) ^ (-2 : ℝ)) +
      (5 : ℝ) ^ d * C_7 d / (1 + (R : ℝ)) +
      (d : ℝ) * (5 : ℝ) ^ d * C_8 d / (1 + (R : ℝ)) +
      4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d / (1 + (R : ℝ)) := by
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hG_fail' hE2) hE3) hE4) hE5) hE6
  exact (hcomb_pt.trans hsum6).trans (le_of_eq (by ring))

/-- Small-distance constant for `C_pt`. -/
noncomputable def C_small_pt (d : ℕ) : ℝ :=
  (1 + 32 * C_Dstar d) / (Real.log 2) ^ (1 / ξ_8 d + 1)

/-- Logarithmic-term constant for `C_pt`. -/
noncomputable def C_log_pt (d b : ℕ) (β : ℝ) : ℝ :=
  2 * C_hcrit_pt d b β +
    (2 / (Real.log 2) ^ (A_pt d)) *
      (C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) +
       ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d))

/-- Cutoff-term constant for `C_pt`. -/
noncomputable def C_t_pt (d b : ℕ) (β : ℝ) : ℝ :=
  2 + 8 / (9 * (p_boot β) ^ 2) + 200 * C_10 d b 2

/-- Coarse-distance constant `M_pt d β` (before fine-distance factor `4 b * 2^(A_pt)`). -/
noncomputable def M_pt (d : ℕ) (β : ℝ) : ℝ :=
  let b := b0_coarse d β
  max (max (max (4 * C_small_pt d) (4 * C_log_pt d b β)) (4 * C_t_pt d b β)) 4

/-- Final constant `C_pt d β` for the pointwise Q5 hitting-weight bound (in fine distance `R_fine`). -/
noncomputable def C_pt (d : ℕ) (β : ℝ) : ℝ :=
  M_pt d β * (4 * (b0_coarse d β : ℝ) * (2 : ℝ) ^ (A_pt d))

lemma C_pt_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_pt d β := by
  unfold C_pt M_pt; dsimp only
  have hb : 1 ≤ b0_coarse d β := le_trans (by norm_num) (b0_coarse_ge_4 d β)
  have h2 : 0 < 4 * (b0_coarse d β : ℝ) * (2 : ℝ) ^ (A_pt d) := by positivity
  exact mul_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ (4 : ℝ))) h2

/-- Required `N` threshold for the discrete pointwise Q5 bound (vanishes as `N → ∞`). -/
noncomputable def N_pt (d l : ℕ) (β q h : ℝ) : ℕ :=
  let b := b0_coarse d β
  max (max (N₀_boot d l β) b)
    (max (Nat.ceil (Real.sqrt (32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / h)) + 1)
         (Nat.ceil (((16 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
           4 * (d : ℝ) * (V d l : ℝ) * β) * Real.sqrt (q * (V d l : ℝ))) + 1))

open Classical in
/-- Helper: slice-average `P(2 * h < singlePinVal i)` over usable quiet slices. -/
private lemma slice_avg_singlePinVal_le {d l N : ℕ} {β q h : ℝ}
    (hN1 : 1 ≤ N) (hβ1 : 1 ≤ β) (hβN_half : β / (N : ℝ) ≤ 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (hN_err : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 ≤ h)
    (i x : X d l) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => 2 * h < singlePinVal x (β / (N : ℝ)) q cfg i),
      jointWeight d l N (β / (N : ℝ)) q cfg ≤
    4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
    (2 / (N : ℝ)) * ∑ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
        2 * h < singlePinVal x (β / (N : ℝ)) q cfg i), jointWeight d l N (β / (N : ℝ)) q cfg := by
  let p := β / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp_le1 : p ≤ 1 := by linarith
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp_pos.le hp_le1 hq0.le hq1
  have hNp : (N : ℝ) * p = β := mul_div_cancel₀ β hNpos.ne'
  have hpt : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
      (if 2 * h < singlePinVal x p q cfg i then jointWeight d l N p q cfg else 0) ≤
      (if ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N) then jointWeight d l N p q cfg else 0) +
      (2 / (N : ℝ)) * ∑ u : Fin N,
        if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
           2 * h < singlePinVal x p q cfg i
        then jointWeight d l N p q cfg else 0 := by
    intro cfg
    have hw := hw_nn cfg
    by_cases hgt : 2 * h < singlePinVal x p q cfg i
    · rw [if_pos hgt]
      by_cases hfor : 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N
      · rw [if_neg (not_not.mpr hfor), zero_add]
        have hcard := card_usableQuietSlices_ge x (extractExposure d l N {x} cfg.1 cfg.2)
          (extractExposure_valid d l N {x} cfg.1 cfg.2) hp_pos hβN_half hq0 hq1 hh0 (by linarith) hfor hN_err
        have hfilt_eq : univ.filter (fun u : Fin N =>
              4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
              2 * h < singlePinVal x p q cfg i) =
            (quietSlices (extractExposure d l N {x} cfg.1 cfg.2)).filter (fun u : Fin N =>
              holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
                (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
                  (extractExposure_valid d l N {x} cfg.1 cfg.2) p q (u.val * K_edge d l) y) h) ≤
                20 * h / ((N : ℝ) * p)) := by
          ext u; simp only [mem_filter, mem_univ, true_and, and_true, isUsablePt, hfor, hgt, hNp]; rfl
        set nUs : ℕ := ((quietSlices (extractExposure d l N {x} cfg.1 cfg.2)).filter (fun u : Fin N =>
            holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
              (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
                (extractExposure_valid d l N {x} cfg.1 cfg.2) p q (u.val * K_edge d l) y) h) ≤
              20 * h / ((N : ℝ) * p))).card
        have hsum_u : (∑ u : Fin N,
            if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
               2 * h < singlePinVal x p q cfg i
            then jointWeight d l N p q cfg else 0) = (nUs : ℝ) * jointWeight d l N p q cfg := by
          rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_u, ← mul_assoc]
        have hNle : (N : ℝ) ≤ 2 * (nUs : ℝ) := by exact_mod_cast hcard
        have hcoef : (1 : ℝ) ≤ (2 / (N : ℝ)) * (nUs : ℝ) := by
          rw [div_mul_eq_mul_div, one_le_div hNpos]; exact hNle
        calc jointWeight d l N p q cfg = 1 * jointWeight d l N p q cfg := (one_mul _).symm
          _ ≤ ((2 / (N : ℝ)) * (nUs : ℝ)) * jointWeight d l N p q cfg := mul_le_mul_of_nonneg_right hcoef hw
      · rw [if_pos hfor]
        have hnn : 0 ≤ (2 / (N : ℝ)) * ∑ u : Fin N,
            if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
               2 * h < singlePinVal x p q cfg i
            then jointWeight d l N p q cfg else 0 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact hw | exact le_rfl)
        linarith
    · rw [if_neg hgt]
      have h1nn : 0 ≤ if ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N) then jointWeight d l N p q cfg else 0 := by
        split_ifs <;> first | exact hw | exact le_rfl
      have h2nn : 0 ≤ (2 / (N : ℝ)) * ∑ u : Fin N,
          if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
             2 * h < singlePinVal x p q cfg i
          then jointWeight d l N p q cfg else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact hw | exact le_rfl)
      linarith
  have hβ_le_N : β ≤ (N : ℝ) := by
    have := (div_le_iff₀ hNpos).mp hβN_half; linarith
  have hfor_prob := prob_numActiveForced_gt_le (d := d) (l := l) (N := N) hN1 (by linarith) hβ_le_N hq0.le hq1 x
  have hstep_sum : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        ((if ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N) then jointWeight d l N p q cfg else 0) +
         (2 / (N : ℝ)) * ∑ u : Fin N,
           if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
              2 * h < singlePinVal x p q cfg i
           then jointWeight d l N p q cfg else 0) =
      (∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)), jointWeight d l N p q cfg) +
      (2 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
        2 * h < singlePinVal x p q cfg i), jointWeight d l N p q cfg := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
    apply congrArg (_ + ·)
    apply congrArg ((2 / (N : ℝ)) * ·)
    apply Finset.sum_congr rfl; intro u _
    exact (Finset.sum_filter _ _).symm
  calc ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => 2 * h < singlePinVal x p q cfg i),
          jointWeight d l N p q cfg
      = ∑ cfg : SwitchCfg d l N × SoftCfg d l, if 2 * h < singlePinVal x p q cfg i then jointWeight d l N p q cfg else 0 :=
        Finset.sum_filter _ _
    _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          ((if ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N) then jointWeight d l N p q cfg else 0) +
           (2 / (N : ℝ)) * ∑ u : Fin N,
             if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
                2 * h < singlePinVal x p q cfg i
             then jointWeight d l N p q cfg else 0) := Finset.sum_le_sum fun cfg _ => hpt cfg
    _ = _ := hstep_sum
    _ ≤ _ := add_le_add hfor_prob le_rfl

open Classical in
/-- Helper: deterministic event inclusion `isUsablePt ∧ 2*h < singlePinVal → badPtEvent`. -/
private lemma usable_highPotential_imp_badPt {d l N b : ℕ} [NeZero ((l + 3) / b)] {β q h : ℝ}
    (hd : 3 ≤ d) (hβ1 : 1 ≤ β) (hb1 : 1 ≤ b) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (hN1 : 1 ≤ N) (hβN_half : β / (N : ℝ) ≤ 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (x i : X d l) (u : Fin N) (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (cfg : SwitchCfg d l N × SoftCfg d l)
    (hR_ge : 32 * D_star d (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)) ≤
      torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x))
    (hh_ge : h_crit_pt d b (torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)) β ≤ h)
    (hfor : 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)
    (hus : isUsablePt β q h x cfg u)
    (hgt : 2 * h < singlePinVal x (β / (N : ℝ)) q cfg i) :
    badPtEvent hd hb1 hbM hL hN1 β q h x i G u cfg := by
  by_contra hnot_bad
  unfold badPtEvent at hnot_bad
  dsimp only at hnot_bad
  push Not at hnot_bad
  rcases hnot_bad with ⟨hG, hngG, hmean, hrad, hnear, hfar⟩
  have hgG := hngG hG
  exact not_highPotential_on_goodPt hd hβ1 hbM hL hN1 hβN_half hq0 hq1 hh0 hh1 x i u
    G cfg hR_ge hh_ge hgG (by omega) hus.2 (hmean hgG) (hrad hgG) (hnear hgG) (hfar hgG) hgt

open Classical in
/-- Helper 3a0: split `sHit` at threshold `2 * h`. -/
private lemma sHit_split_at_two_h {d l N : ℕ} {p q h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hh0 : 0 < h) (i x : X d l) :
    sHit d l N p q i x ≤ 2 * h +
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => 2 * h < singlePinVal x p q cfg i),
        jointWeight d l N p q cfg := by
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg :=
    jointWeight_nonneg d l N hp0 hp1 hq0.le hq1
  rw [sHit_eq_expect_singlePinVal hp0 hp1 hq0 hq1 x i, Finset.sum_filter]
  have hsum1 := sum_jointWeight_eq_one d l N p q
  calc ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * singlePinVal x p q cfg i
      ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (jointWeight d l N p q cfg * (2 * h) +
           if 2 * h < singlePinVal x p q cfg i then jointWeight d l N p q cfg else 0) := by
        apply Finset.sum_le_sum; intro cfg _
        have hw := hw_nn cfg
        have hbd := singlePinVal_bounds x hp0 hp1 hq0 hq1 cfg i
        by_cases hgt : 2 * h < singlePinVal x p q cfg i
        · rw [if_pos hgt]
          have h1 : jointWeight d l N p q cfg * singlePinVal x p q cfg i ≤ jointWeight d l N p q cfg :=
            mul_le_of_le_one_right hw hbd.2
          have h2 : 0 ≤ jointWeight d l N p q cfg * (2 * h) := by positivity
          linarith
        · rw [if_neg hgt, add_zero]
          exact mul_le_mul_of_nonneg_left (le_of_not_gt hgt) hw
    _ = (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg) * (2 * h) +
        ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if 2 * h < singlePinVal x p q cfg i then jointWeight d l N p q cfg else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by rw [hsum1, one_mul]

open Classical in
/-- Helper 3a1: slice-sum bound on usable high-potential events for Case 3. -/
private lemma sHit_pointwise_Q5_usable_sum_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (i x : X d l)
    (hN : N_pt d l β q (max (h_crit_pt d (b0_coarse d β) (torusDist d ((l + 3) / b0_coarse d β)
      (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) β)
      ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) ≤ N)
    (hR_small : 32 * D_star d (torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) ≤
      torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x))
    (hh_big : max (h_crit_pt d (b0_coarse d β) (torusDist d ((l + 3) / b0_coarse d β)
      (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) β)
      ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) ≤ 1 / 4) :
    let b := b0_coarse d β
    let R := torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)
    let t := q * (V d l : ℝ)
    let h := max (h_crit_pt d b R β) (t ^ (-(1 / 2 : ℝ)))
    (2 / (N : ℝ)) * ∑ u : Fin N,
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
          2 * h < singlePinVal x (β / (N : ℝ)) q cfg i), jointWeight d l N (β / (N : ℝ)) q cfg ≤
      2 * (((4 / (9 * (p_boot β) ^ 2)) * t⁻¹ + (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ)) +
      C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) +
      100 * C_10 d b 2 * min 1 ((h * t) ^ (-2 : ℝ)) +
      ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d) / (1 + (R : ℝ))) := by
  intro b R t h
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have : NeZero ((l + 3) / b) := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hβN_half : β / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]
    have h1 := Nat.le_ceil β
    have h2 : (2 * Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp_pos : 0 < β / (N : ℝ) := div_pos (by linarith) hNpos
  have hp_le1 : β / (N : ℝ) ≤ 1 := by linarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hpb_le1 : p_boot β ≤ 1 := by
    unfold p_boot; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hBk_ge1 : 1 ≤ B_boot d β * (k_boot d β : ℝ) := by
    have hB1 : 1 ≤ B_boot d β := by
      unfold B_boot; rw [one_le_div hpb_pos]; exact le_trans hpb_le1 (C0_boot_ge_one d)
    have hk1 : (1 : ℝ) ≤ (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact_mod_cast (show 1 ≤ k_boot d β by omega)
    nlinarith
  have ht1 : 1 ≤ t := by have := (div_le_iff₀ hV_pos).mp hq_lo; linarith
  have hq0 : 0 < q := by
    by_contra hle; push Not at hle
    have : q * (V d l : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hV_pos.le
    linarith
  have hR_small' : 32 * D_star d R ≤ R := hR_small
  have hR1 : 1 ≤ R := by have := D_star_ge_10 d R; omega
  have hh0 : 0 < h := lt_of_lt_of_le (h_crit_pt_pos hd hβ1 hR1) (le_max_left _ _)
  have hh_crit_le : h_crit_pt d b R β ≤ h := le_max_left _ _
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N (β / (N : ℝ)) q cfg :=
    jointWeight_nonneg d l N hp_pos.le hp_le1 hq0.le (by linarith)
  have hG_fail := prob_not_Gseam_le_inv_t hd hβ_boot hL_boot hN_boot hq_lo (by linarith)
  have hpeff0 : 0 ≤ p_eff d β := by unfold p_eff; positivity
  have hpeff_le : p_eff d β ≤ p0_coarse d b := p_eff_le_p0_coarse_of_ge hd hβ
  have hM0 : (2 * (d : ℝ)) ≤ M0_sp d := le_max_left _ _
  have hsparse : ∀ (u : Fin N) (S : Finset (X d l)),
      (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
        M0_sp d * (1 + (rad : ℝ)) ^ alpha_coarse) →
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G_seam d l N β cfg ∧ S ⊆ expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)),
        jointWeight d l N (β / (N : ℝ)) q cfg ≤ (p_eff d β) ^ S.card :=
    fun u S hS => sparsity_Gseam_expBlocked hd hβ_boot hL_boot hN_boot hq_lo (by linarith) {x} u S hS
  set B : ℝ :=
    ((4 / (9 * (p_boot β) ^ 2)) * t⁻¹ + (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ)) +
    C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) +
    100 * C_10 d b 2 * min 1 ((h * t) ^ (-2 : ℝ)) +
    ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d) / (1 + (R : ℝ))
  have hper_u : ∀ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
          2 * h < singlePinVal x (β / (N : ℝ)) q cfg i), jointWeight d l N (β / (N : ℝ)) q cfg ≤ B := by
    intro u
    have hbad := prob_not_goodPt_perSlice_le hd hβ1 le_rfl hN_b hL_200 hb1 hbM hN1 hM0 hpeff0 hpeff_le
      hq0 hq_hi hh0 hh_big x i hR1 (G_seam d l N β) hG_fail hsparse u
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun cfg _ _ => hw_nn cfg).trans hbad
    intro cfg hcfg
    rcases (mem_filter.mp hcfg).2 with ⟨hfor, hus, hgt⟩
    exact mem_filter.mpr ⟨mem_univ _,
      usable_highPotential_imp_badPt hd hβ1 hb1 hbM hL_200 hN1 hβN_half hq0 hq_hi hh0 hh_big x i u
        (G_seam d l N β) cfg hR_small hh_crit_le hfor hus hgt⟩
  have hsum1 : ∑ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
        2 * h < singlePinVal x (β / (N : ℝ)) q cfg i), jointWeight d l N (β / (N : ℝ)) q cfg ≤
      (N : ℝ) * B := by
    calc ∑ u : Fin N,
          ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
            4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
            2 * h < singlePinVal x (β / (N : ℝ)) q cfg i), jointWeight d l N (β / (N : ℝ)) q cfg
        ≤ ∑ _u : Fin N, B := Finset.sum_le_sum fun u _ => hper_u u
      _ = (N : ℝ) * B := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (2 / (N : ℝ)) * ∑ u : Fin N,
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsablePt β q h x cfg u ∧
          2 * h < singlePinVal x (β / (N : ℝ)) q cfg i), jointWeight d l N (β / (N : ℝ)) q cfg
      ≤ (2 / (N : ℝ)) * ((N : ℝ) * B) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
    _ = 2 * B := by rw [← mul_assoc, div_mul_cancel₀ _ hNpos.ne']

open Classical in
/-- Helper 3a: probabilistic + slice-average bound for Case 3 of `sHit_pointwise_Q5_coarse`. -/
private lemma sHit_pointwise_Q5_mainRegime_raw {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (i x : X d l)
    (hN : N_pt d l β q (max (h_crit_pt d (b0_coarse d β) (torusDist d ((l + 3) / b0_coarse d β)
      (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) β)
      ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) ≤ N)
    (hR_small : 32 * D_star d (torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) ≤
      torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x))
    (hh_big : max (h_crit_pt d (b0_coarse d β) (torusDist d ((l + 3) / b0_coarse d β)
      (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) β)
      ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) ≤ 1 / 4) :
    let b := b0_coarse d β
    let R := torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b x)
    let t := q * (V d l : ℝ)
    let h := max (h_crit_pt d b R β) (t ^ (-(1 / 2 : ℝ)))
    sHit d l N (β / (N : ℝ)) q i x ≤
      2 * h + 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
      2 * (((4 / (9 * (p_boot β) ^ 2)) * t⁻¹ + (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ)) +
      C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) +
      100 * C_10 d b 2 * min 1 ((h * t) ^ (-2 : ℝ)) +
      ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d) / (1 + (R : ℝ))) := by
  intro b R t h
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hβN_half : β / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]
    have h1 := Nat.le_ceil β
    have h2 : (2 * Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp_pos : 0 < β / (N : ℝ) := div_pos (by linarith) hNpos
  have hp_le1 : β / (N : ℝ) ≤ 1 := by linarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hpb_le1 : p_boot β ≤ 1 := by
    unfold p_boot; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hBk_ge1 : 1 ≤ B_boot d β * (k_boot d β : ℝ) := by
    have hB1 : 1 ≤ B_boot d β := by
      unfold B_boot; rw [one_le_div hpb_pos]; exact le_trans hpb_le1 (C0_boot_ge_one d)
    have hk1 : (1 : ℝ) ≤ (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact_mod_cast (show 1 ≤ k_boot d β by omega)
    nlinarith
  have ht1 : 1 ≤ t := by have := (div_le_iff₀ hV_pos).mp hq_lo; linarith
  have hq0 : 0 < q := by
    by_contra hle; push Not at hle
    have : q * (V d l : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hV_pos.le
    linarith
  have hq_le1 : q ≤ 1 := by linarith
  have hR_small' : 32 * D_star d R ≤ R := hR_small
  have hR1 : 1 ≤ R := by have := D_star_ge_10 d R; omega
  have hh0 : 0 < h := lt_of_lt_of_le (h_crit_pt_pos hd hβ1 hR1) (le_max_left _ _)
  have hN_err : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 ≤ h := by
    set E1 : ℝ := Real.sqrt (32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / h)
    have hE1_le : E1 ≤ (N : ℝ) := by
      have h1 : Nat.ceil E1 + 1 ≤ N :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have h2 := Nat.le_ceil E1
      have h3 : (Nat.ceil E1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) h1)
      linarith
    have hsq : 32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / h ≤ (N : ℝ) ^ 2 := by
      calc 32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / h = E1 ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE1_le 2
    have hrew : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 =
        32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / (N : ℝ) ^ 2 := by
      field_simp [hNpos.ne']
    rw [hrew, div_le_iff₀ (pow_pos hNpos 2)]
    have := (div_le_iff₀ hh0).mp hsq
    linarith
  have hsHit_split := sHit_split_at_two_h (N := N) hp_pos.le hp_le1 hq0 hq_le1 hh0 i x
  have hslice_avg := slice_avg_singlePinVal_le hN1 hβ1 hβN_half hq0 hq_le1 hh0 hh_big hN_err i x
  have hsum_u := sHit_pointwise_Q5_usable_sum_le hd hβ hL hq_lo hq_hi i x hN hR_small hh_big
  exact (hsHit_split.trans (add_le_add le_rfl (hslice_avg.trans (add_le_add le_rfl hsum_u)))).trans
    (le_of_eq (add_assoc _ _ _).symm)

open Classical in
/-- Helper 3b: algebraic assembly of Case 3 (`32 * D_star ≤ R` and `h ≤ 1/4`) of `sHit_pointwise_Q5_coarse`. -/
private lemma sHit_pointwise_Q5_mainRegime {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (i x : X d l)
    (hN : N_pt d l β q (max (h_crit_pt d (b0_coarse d β) (torusDist d ((l + 3) / b0_coarse d β)
      (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) β)
      ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) ≤ N)
    (hR_small : 32 * D_star d (torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) ≤
      torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x))
    (hh_big : max (h_crit_pt d (b0_coarse d β) (torusDist d ((l + 3) / b0_coarse d β)
      (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) β)
      ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) ≤ 1 / 4) :
    sHit d l N (β / (N : ℝ)) q i x ≤
      C_log_pt d (b0_coarse d β) β *
        ((Real.log (2 + (torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x) : ℝ))) ^ (A_pt d) /
          (1 + (torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x) : ℝ))) +
      (C_t_pt d (b0_coarse d β) β + 1) * (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  let b := b0_coarse d β
  let m := (l + 3) / b
  let R := torusDist d m (blockOf d l b i) (blockOf d l b x)
  let t : ℝ := q * (V d l : ℝ)
  let h : ℝ := max (h_crit_pt d b R β) (t ^ (-(1 / 2 : ℝ)))
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hpb_le1 : p_boot β ≤ 1 := by
    unfold p_boot; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hBk_ge1 : 1 ≤ B_boot d β * (k_boot d β : ℝ) := by
    have hB1 : 1 ≤ B_boot d β := by
      unfold B_boot; rw [one_le_div hpb_pos]; exact le_trans hpb_le1 (C0_boot_ge_one d)
    have hk1 : (1 : ℝ) ≤ (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact_mod_cast (show 1 ≤ k_boot d β by omega)
    nlinarith
  have ht1 : 1 ≤ t := by have := (div_le_iff₀ hV_pos).mp hq_lo; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log (2 + (R : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hR_small' : 32 * D_star d R ≤ R := hR_small
  have hR_small' : 32 * D_star d R ≤ R := hR_small
  have hR1 : 1 ≤ R := by have := D_star_ge_10 d R; omega
  have hh_t_le : t ^ (-(1 / 2 : ℝ)) ≤ h := le_max_right _ _
  have hstep12 : sHit d l N (β / (N : ℝ)) q i x ≤
      2 * h + 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
      2 * (((4 / (9 * (p_boot β) ^ 2)) * t⁻¹ + (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ)) +
      C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) +
      100 * C_10 d b 2 * min 1 ((h * t) ^ (-2 : ℝ)) +
      ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d) / (1 + (R : ℝ))) :=
    sHit_pointwise_Q5_mainRegime_raw hd hβ hL hq_lo hq_hi i x hN hR_small hh_big
  have hht_le : min 1 ((h * t) ^ (-2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) := by
    have hht_ge : t ^ (1 / 2 : ℝ) ≤ h * t := by
      have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
      calc t ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) * t := by rw [← Real.rpow_add_one ht_pos.ne', hexp]
        _ ≤ h * t := mul_le_mul_of_nonneg_right hh_t_le ht_pos.le
    have hsq : (h * t) ^ (-2 : ℝ) ≤ t⁻¹ := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht_pos _) hht_ge (by norm_num : (-2 : ℝ) ≤ 0)
      rw [← Real.rpow_mul ht_pos.le, show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by ring, Real.rpow_neg_one] at h1
      exact h1
    have ht_inv_le : t⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    exact (min_le_right _ _).trans (hsq.trans ht_inv_le)
  have ht_inv_le : t⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hN_err2 : (16 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) +
      4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := by
    set E2 : ℝ := ((16 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
      4 * (d : ℝ) * (V d l : ℝ) * β) * Real.sqrt t
    have hE2_le : E2 ≤ (N : ℝ) := by
      have h1 : Nat.ceil E2 + 1 ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have h2 := Nat.le_ceil E2
      have h3 : (Nat.ceil E2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) h1)
      linarith
    have hsqrt_eq : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]
    rw [hsqrt_eq, ← add_div, div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr ht_pos)]
    exact hE2_le
  have h2h_le : 2 * h ≤ 2 * C_hcrit_pt d b β * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) +
      2 * t ^ (-(1 / 2 : ℝ)) := by
    have hc := h_crit_pt_le hd hb1 hβ1 hR1
    have hmax : h ≤ C_hcrit_pt d b β * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) + t ^ (-(1 / 2 : ℝ)) := by
      dsimp only [h]; apply max_le
      · exact hc.trans (le_add_of_nonneg_right (Real.rpow_nonneg ht_pos.le _))
      · exact le_add_of_nonneg_left (mul_nonneg (C_hcrit_pt_pos hd hb1 hβ1).le
          (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith [Nat.cast_nonneg (α := ℝ) R])))
    linarith
  have h1_le_log : (1 : ℝ) / (1 + (R : ℝ)) ≤
      (1 / (Real.log 2) ^ (A_pt d)) * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) := by
    have hlog2_pow : 0 < (Real.log 2) ^ (A_pt d) := Real.rpow_pos_of_pos hlog2 _
    have hp : 1 ≤ (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (Real.log 2) ^ (A_pt d) := by
      rw [one_le_div hlog2_pow]
      exact Real.rpow_le_rpow hlog2.le hlogR (A_pt_pos hd).le
    calc (1 : ℝ) / (1 + (R : ℝ))
        = 1 * (1 / (1 + (R : ℝ))) := (one_mul _).symm
      _ ≤ ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (Real.log 2) ^ (A_pt d)) * (1 / (1 + (R : ℝ))) :=
          mul_le_mul_of_nonneg_right hp (div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) R]))
      _ = (1 / (Real.log 2) ^ (A_pt d)) * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) := by ring
  set A_geom : ℝ := C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) +
    ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d)
  have hAgeom_nn : 0 ≤ A_geom := by
    have := C_b_pos d; have := polyExpConst_pos (c_b d) (γ_b d) (d + 1)
    have := C_7_pos d; have := C_8_pos d; positivity
  have hgeom_bd : 2 * (C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) +
      ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d) / (1 + (R : ℝ))) ≤
      (2 / (Real.log 2) ^ (A_pt d)) * A_geom * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) := by
    have heq : 2 * (C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) / (1 + (R : ℝ)) +
        ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d) / (1 + (R : ℝ))) =
        2 * A_geom * (1 / (1 + (R : ℝ))) := by dsimp only [A_geom]; ring
    rw [heq]
    calc 2 * A_geom * (1 / (1 + (R : ℝ)))
        ≤ 2 * A_geom * ((1 / (Real.log 2) ^ (A_pt d)) * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1_le_log (by linarith [hAgeom_nn])
      _ = _ := by ring
  have h_t1 : 2 * ((4 / (9 * (p_boot β) ^ 2)) * t⁻¹) ≤ (8 / (9 * (p_boot β) ^ 2)) * t ^ (-(1 / 2 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left ht_inv_le (by positivity : 0 ≤ 8 / (9 * (p_boot β) ^ 2))
    exact (le_of_eq (by ring)).trans h1
  have h_t2 : 2 * (100 * C_10 d b 2 * min 1 ((h * t) ^ (-2 : ℝ))) ≤ (200 * C_10 d b 2) * t ^ (-(1 / 2 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hht_le (by have := C_10_pos d b 2; positivity : 0 ≤ 200 * C_10 d b 2)
    exact (le_of_eq (by ring)).trans h1
  have hrew_N : 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
      2 * ((8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ)) =
      (16 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) +
      4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) := by ring
  change sHit d l N (β / (N : ℝ)) q i x ≤
    C_log_pt d b β * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) + (C_t_pt d b β + 1) * t ^ (-(1 / 2 : ℝ))
  unfold C_log_pt C_t_pt
  dsimp only [A_geom] at hgeom_bd
  linarith only [hstep12, h2h_le, hgeom_bd, h_t1, h_t2, hN_err2, hrew_N]

open Classical in
/-- Discrete pointwise Q5 bound in coarse distance `R = torusDist d m (blockOf i) (blockOf x)`! -/
theorem sHit_pointwise_Q5_coarse {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (i x : X d l)
    (hN : N_pt d l β q (max (h_crit_pt d (b0_coarse d β) (torusDist d ((l + 3) / b0_coarse d β)
      (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x)) β)
      ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) ≤ N) :
    sHit d l N (β / (N : ℝ)) q i x ≤
      M_pt d β *
        ((Real.log (2 + (torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x) : ℝ))) ^ (A_pt d) /
          (1 + (torusDist d ((l + 3) / b0_coarse d β) (blockOf d l (b0_coarse d β) i) (blockOf d l (b0_coarse d β) x) : ℝ)) +
        (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  let b := b0_coarse d β
  let m := (l + 3) / b
  let R := torusDist d m (blockOf d l b i) (blockOf d l b x)
  let C_small := C_small_pt d
  let C_log := C_log_pt d b β
  let C_t := C_t_pt d b β
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have : NeZero ((l + 3) / b) := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  haveI : NeZero m := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let p := β / (N : ℝ)
  have hβN_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ hNpos]
    have h1 := Nat.le_ceil β
    have h2 : (2 * Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp_le1 : p ≤ 1 := by linarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hpb_le1 : p_boot β ≤ 1 := by
    unfold p_boot; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hBk_ge1 : 1 ≤ B_boot d β * (k_boot d β : ℝ) := by
    have hB1 : 1 ≤ B_boot d β := by
      unfold B_boot; rw [one_le_div hpb_pos]; exact le_trans hpb_le1 (C0_boot_ge_one d)
    have hk1 : (1 : ℝ) ≤ (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact_mod_cast (show 1 ≤ k_boot d β by omega)
    nlinarith
  let t : ℝ := q * (V d l : ℝ)
  have ht1 : 1 ≤ t := by have := (div_le_iff₀ hV_pos).mp hq_lo; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hq0 : 0 < q := by
    by_contra hle; push Not at hle
    have : q * (V d l : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hV_pos.le
    linarith
  have hq_le1 : q ≤ 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log (2 + (R : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hlog_pos : 0 < Real.log (2 + (R : ℝ)) := lt_of_lt_of_le hlog2 hlogR
  let M_const : ℝ := M_pt d β
  have hM_ge4 : 4 ≤ M_const := le_max_right _ _
  have hM_pos : 0 < M_const := by linarith
  have hsHit_le1 : sHit d l N p q i x ≤ 1 := by
    rw [sHit_eq_expect_singlePinVal hp_pos.le hp_le1 hq0 hq_le1 x i]
    calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * 1 :=
          Finset.sum_le_sum fun cfg _ => mul_le_mul_of_nonneg_left
            (singlePinVal_bounds x hp_pos.le hp_le1 hq0 hq_le1 cfg i).2
            (jointWeight_nonneg d l N hp_pos.le hp_le1 hq0.le hq_le1 cfg)
      _ = 1 := by simp [sum_jointWeight_eq_one]
  -- Case 1: Small coarse distance `R < 32 * D_star d R`:
  by_cases hR_small : R < 32 * D_star d R
  · have hD_bd := D_star_le_log_rpow (R := R) hd
    have hD10 : (10 : ℝ) ≤ (D_star d R : ℝ) := by exact_mod_cast D_star_ge_10 d R
    have hR_le : (R : ℝ) ≤ 32 * (D_star d R : ℝ) := by exact_mod_cast le_of_lt hR_small
    have h1R_D : 1 + (R : ℝ) ≤ 33 * (D_star d R : ℝ) := by linarith
    have h1R_le2 : 1 + (R : ℝ) ≤ M_const * (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
      have hAp_split : (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) * (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1) =
          (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
        unfold A_pt; rw [← Real.rpow_add hlog_pos]; congr 1; ring
      have hlog_pow : (Real.log 2) ^ (1 / ξ_8 d + 1) ≤ (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1) :=
        Real.rpow_le_rpow hlog2.le hlogR (by have := ξ_8_pos (d := d) (by omega); positivity)
      have h1_le_tail : (1 : ℝ) ≤ (Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1) / (Real.log 2) ^ (1 / ξ_8 d + 1) :=
        (one_le_div (Real.rpow_pos_of_pos hlog2 _)).mpr hlog_pow
      calc 1 + (R : ℝ) ≤ 33 * (D_star d R : ℝ) := h1R_D
        _ ≤ 33 * (C_Dstar d * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d)) := mul_le_mul_of_nonneg_left hD_bd (by norm_num)
        _ ≤ (4 * (1 + 32 * C_Dstar d)) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlog_pos.le _)
            have := C_Dstar_pos hd; linarith
        _ ≤ (4 * (1 + 32 * C_Dstar d)) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) *
              ((Real.log (2 + (R : ℝ))) ^ (1 / ξ_8 d + 1) / (Real.log 2) ^ (1 / ξ_8 d + 1)) := by
            have hnn : 0 ≤ (4 * (1 + 32 * C_Dstar d)) * (Real.log (2 + (R : ℝ))) ^ (1 / γ_7 d) := by
              have := C_Dstar_pos hd; positivity
            exact le_mul_of_one_le_right hnn h1_le_tail
        _ = 4 * C_small * (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
            dsimp only [C_small]; unfold C_small_pt; rw [← hAp_split]; ring
        _ ≤ M_const * (Real.log (2 + (R : ℝ))) ^ (A_pt d) := by
            have h4cs : 4 * C_small ≤ M_const := by
              dsimp only [M_const]; unfold M_pt
              exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right h4cs (Real.rpow_nonneg hlog_pos.le _)
    have h1_le : 1 ≤ M_const * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) := by
      rw [mul_div_assoc', one_le_div (by positivity : (0 : ℝ) < 1 + (R : ℝ))]
      exact h1R_le2
    have ht_nn : 0 ≤ M_const * (t ^ (-(1 / 2 : ℝ))) := mul_nonneg hM_pos.le (Real.rpow_nonneg ht_pos.le _)
    linarith [hsHit_le1]
  push Not at hR_small
  have hR_small' : 32 * D_star d R ≤ R := hR_small
  have hR_small' : 32 * D_star d R ≤ R := hR_small
  have hR1 : 1 ≤ R := by have := D_star_ge_10 d R; omega
  let h : ℝ := max (h_crit_pt d b R β) (t ^ (-(1 / 2 : ℝ)))
  have hh0 : 0 < h := lt_of_lt_of_le (h_crit_pt_pos hd hβ1 hR1) (le_max_left _ _)
  have hh_crit_le : h_crit_pt d b R β ≤ h := le_max_left _ _
  have hh_t_le : t ^ (-(1 / 2 : ℝ)) ≤ h := le_max_right _ _
  -- Case 2: Large threshold `h > 1 / 4`:
  by_cases hh_big : 1 / 4 < h
  · have h_le_sum : h ≤ C_hcrit_pt d b β * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) +
        t ^ (-(1 / 2 : ℝ)) := by
      have hc := h_crit_pt_le hd hb1 hβ1 hR1
      dsimp only [h]
      apply max_le
      · exact hc.trans (le_add_of_nonneg_right (Real.rpow_nonneg ht_pos.le _))
      · exact le_add_of_nonneg_left (mul_nonneg (C_hcrit_pt_pos hd hb1 hβ1).le
          (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith [Nat.cast_nonneg (α := ℝ) R])))
    have h4h : 1 ≤ 4 * h := by linarith
    have h4ch : 4 * C_hcrit_pt d b β ≤ M_const := by
      have h1 : 4 * C_hcrit_pt d b β ≤ 4 * C_log := by
        dsimp only [C_log]; unfold C_log_pt
        have hnn : 0 ≤ (2 / (Real.log 2) ^ (A_pt d)) *
            (C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) +
             ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d)) := by
          have := C_b_pos d; have := polyExpConst_pos (c_b d) (γ_b d) (d + 1)
          have := C_7_pos d; have := C_8_pos d; positivity
        have := C_hcrit_pt_pos hd hb1 hβ1; linarith
      exact h1.trans (by dsimp only [M_const]; unfold M_pt; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    calc sHit d l N p q i x ≤ 1 := hsHit_le1
      _ ≤ 4 * h := h4h
      _ ≤ (4 * C_hcrit_pt d b β) * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) + 4 * t ^ (-(1 / 2 : ℝ)) := by
          linarith
      _ ≤ M_const * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) + M_const * t ^ (-(1 / 2 : ℝ)) :=
          (add_le_add (mul_le_mul_of_nonneg_right h4ch (by positivity))
            (mul_le_mul_of_nonneg_right hM_ge4 (Real.rpow_nonneg ht_pos.le _)))
      _ = _ := by ring
  push Not at hh_big
  -- Case 3: Main regime `32 * D_star ≤ R` and `h ≤ 1 / 4`!
  have htot := sHit_pointwise_Q5_mainRegime hd hβ hL hq_lo hq_hi i x hN hR_small hh_big
  have hClog_le : C_log ≤ M_const := by
    have hClog_nn : 0 ≤ C_log := by
      have := C_hcrit_pt_pos hd hb1 hβ1
      have := C_b_pos d; have := polyExpConst_pos (c_b d) (γ_b d) (d + 1)
      have := C_7_pos d; have := C_8_pos d
      dsimp only [C_log]; unfold C_log_pt; positivity
    have h1 : C_log ≤ 4 * C_log := by linarith
    exact h1.trans (by dsimp only [M_const]; unfold M_pt; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hCt_le : C_t + 1 ≤ M_const := by
    have hCt_ge2 : 2 ≤ C_t := by
      dsimp only [C_t]; unfold C_t_pt
      have h1 : 0 ≤ 8 / (9 * (p_boot β) ^ 2) + 200 * C_10 d b 2 := by
        have := C_10_pos d b 2; positivity
      linarith
    have h1 : C_t + 1 ≤ 4 * C_t := by linarith
    exact h1.trans (by dsimp only [M_const]; unfold M_pt; exact (le_max_right _ _).trans (le_max_left _ _))
  refine htot.trans ?_
  change C_log * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))) + (C_t + 1) * t ^ (-(1 / 2 : ℝ)) ≤
    M_const * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) + t ^ (-(1 / 2 : ℝ)))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hClog_le (by positivity))
    (mul_le_mul_of_nonneg_right hCt_le (Real.rpow_nonneg ht_pos.le _))

open Classical in
/-- Continuous-time pointwise Q5 hitting-weight bound (in fine torus distance `R_fine`)! -/
theorem avg_hitWeightTo_pointwise_Q5 {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (i x : X d l) :
    avg d l β (fun σ => hitWeightTo σ {x} (1 - q) i) ≤
      C_pt d β * ((Real.log (2 + (torusDist d (l + 3) i x : ℝ))) ^ (A_pt d) /
                  (1 + (torusDist d (l + 3) i x : ℝ)) +
                  (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  let b := b0_coarse d β
  let m := (l + 3) / b
  let R := torusDist d m (blockOf d l b i) (blockOf d l b x)
  let Rf := torusDist d (l + 3) i x
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have : NeZero ((l + 3) / b) := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  have hLb : b ≤ l + 3 := by omega
  haveI : NeZero m := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log (2 + (R : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hlogRf : Real.log 2 ≤ Real.log (2 + (Rf : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) Rf])
  have hlogRf_pos : 0 < Real.log (2 + (Rf : ℝ)) := lt_of_lt_of_le hlog2 hlogRf
  -- Convert coarse `(log(2+R))^(A_pt) / (1+R)` to fine `(log(2+Rf))^(A_pt) / (1+Rf)`:
  have hR_le_Rf : (R : ℝ) ≤ (Rf : ℝ) + 2 := by
    have hcf : b * R ≤ Rf + 2 * b := coarse_dist_le_fine_dist hb1 hLb i x
    have h1 : b * R ≤ b * (Rf + 2) := by
      have : Rf + 2 * b ≤ b * Rf + 2 * b := Nat.add_le_add_right (Nat.le_mul_of_pos_left Rf hb1) (2 * b)
      have : b * Rf + 2 * b = b * (Rf + 2) := by ring
      omega
    exact_mod_cast Nat.le_of_mul_le_mul_left h1 hb1
  have hRf_le_R : 1 + (Rf : ℝ) ≤ 4 * (b : ℝ) * (1 + (R : ℝ)) := by
    have hfc : Rf ≤ 2 * b * (R + 1) := CoarseDirtyTail.fine_dist_le_coarse_dist hb1 hLb i x
    have h1 : 1 + Rf ≤ 4 * b * (1 + R) := by nlinarith
    have h1R : ((1 + Rf : ℕ) : ℝ) ≤ ((4 * b * (1 + R) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R; exact h1R
  have hlog_cmp : (Real.log (2 + (R : ℝ))) ^ (A_pt d) ≤
      (2 : ℝ) ^ (A_pt d) * (Real.log (2 + (Rf : ℝ))) ^ (A_pt d) := by
    have h1 : 2 + (R : ℝ) ≤ (2 + (Rf : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (Rf : ℝ) := Nat.cast_nonneg Rf
      nlinarith
    have hlg : Real.log (2 + (R : ℝ)) ≤ 2 * Real.log (2 + (Rf : ℝ)) := by
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at this; push_cast at this; linarith
    calc (Real.log (2 + (R : ℝ))) ^ (A_pt d)
        ≤ (2 * Real.log (2 + (Rf : ℝ))) ^ (A_pt d) :=
          Real.rpow_le_rpow (by linarith) hlg (A_pt_pos hd).le
      _ = (2 : ℝ) ^ (A_pt d) * (Real.log (2 + (Rf : ℝ))) ^ (A_pt d) :=
          Real.mul_rpow (by norm_num) (by linarith)
  have hfrac_cmp : (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) ≤
      (4 * (b : ℝ) * (2 : ℝ) ^ (A_pt d)) * ((Real.log (2 + (Rf : ℝ))) ^ (A_pt d) / (1 + (Rf : ℝ))) := by
    have hinv : 1 / (1 + (R : ℝ)) ≤ 4 * (b : ℝ) / (1 + (Rf : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hRf_le_R
    calc (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))
        = (Real.log (2 + (R : ℝ))) ^ (A_pt d) * (1 / (1 + (R : ℝ))) := by ring
      _ ≤ ((2 : ℝ) ^ (A_pt d) * (Real.log (2 + (Rf : ℝ))) ^ (A_pt d)) * (4 * (b : ℝ) / (1 + (Rf : ℝ))) :=
          mul_le_mul hlog_cmp hinv (by positivity) (by positivity)
      _ = _ := by ring
  have hfac_ge1 : (1 : ℝ) ≤ 4 * (b : ℝ) * (2 : ℝ) ^ (A_pt d) := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (A_pt d) := Real.one_le_rpow (by norm_num) (A_pt_pos hd).le
    have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    nlinarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hq0 : 0 < q := by
    have hBpos : 0 < B_boot d β := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb_pos
    have hkpos : (0 : ℝ) < (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos (mul_pos hBpos hkpos) hV_pos) hq_lo
  have ht_pos : 0 < q * (V d l : ℝ) := mul_pos hq0 hV_pos
  apply avg_le_of_eventually_discAvg_le d l β (by linarith)
  refine Filter.eventually_atTop.mpr ⟨N_pt d l β q (max (h_crit_pt d b R β) ((q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))), ?_⟩
  intro N hN
  have hdisc_eq : discAvg d l N β (fun σ => hitWeightTo σ {x} (1 - q) i) =
      sHit d l N (β / (N : ℝ)) q i x := rfl
  rw [hdisc_eq]
  have hmain := sHit_pointwise_Q5_coarse hd hβ hL hq_lo hq_hi i x hN
  refine hmain.trans ?_
  unfold C_pt
  have hM_nn : 0 ≤ M_pt d β := le_trans (by norm_num) (le_max_right _ (4 : ℝ))
  have hsum_le : (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
      (4 * (b : ℝ) * (2 : ℝ) ^ (A_pt d)) *
        ((Real.log (2 + (Rf : ℝ))) ^ (A_pt d) / (1 + (Rf : ℝ)) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    rw [mul_add]
    exact add_le_add hfrac_cmp (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _) hfac_ge1)
  calc M_pt d β * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))
      ≤ M_pt d β * ((4 * (b : ℝ) * (2 : ℝ) ^ (A_pt d)) *
          ((Real.log (2 + (Rf : ℝ))) ^ (A_pt d) / (1 + (Rf : ℝ)) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le hM_nn
    _ = _ := by ring

end PointwiseQ5DiscreteAndContinuous

end Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitQ5

