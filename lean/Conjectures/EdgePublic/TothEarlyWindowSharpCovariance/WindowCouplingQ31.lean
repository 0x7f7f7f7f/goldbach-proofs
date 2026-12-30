import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep

/-!
# Early-Window Coupling Q31 (Main Theorem)
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

section FixedHIntegratedBounds

private lemma maxUncut_nonneg {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) :
    0 ≤ maxUncut σ T := by
  unfold maxUncut; positivity

private lemma maxUncut_le_one {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) :
    maxUncut σ T ≤ 1 := by
  unfold maxUncut
  rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
  have hsup : (Finset.univ.filter (fun v : X d l => ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ v)).sup
      (len d l σ) ≤ V d l :=
    Finset.sup_le fun v _ => (len_spec d l σ v).2.1
  exact_mod_cast hsup

private lemma abs_unifK_le {k : ℕ} (f : Equiv.Perm (Fin k) → ℝ) :
    |unifK k f| ≤ unifK k (fun π => |f π|) := by
  unfold unifK; rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

open Classical in
/-- Fixed-`h` (`h ≤ √k / 4`) integrated error between real two-time average and Binomial(`h`, `lam`) average of `K_op^m`. -/
lemma fixed_h_two_time_sub_binom_le {d l h : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (h : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let r := r_param d l
    let k := k_param d l
    let R := R_ball_param l
    let ah := a_loc l
    let lam := lambda_ball d l (by omega) R ah a
    let η := eta_L d l a
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    let Φ_K (m : ℕ) := unifK k (fun π => F_K π * ((K_op k)^[m] F_K π))
    |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ =>
        unifK k (fun τ =>
          g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)) *
          g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * net d l h e)))))) -
      ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m| ≤
      (12 * C_p + 12) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
  intro r k R ah lam η F_K Φ_K
  change (h : ℝ) ≤ Real.sqrt (k : ℝ) / 4 at hh
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hη0 : 0 ≤ η := by linarith [spec.heta_lo]
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hinv_k_le : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hsq
  have h4h2_le : 4 * (h : ℝ) ^ 2 / (k : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have h4h : 4 * (h : ℝ) ≤ Real.sqrt (k : ℝ) := by linarith only [hh]
    have hstep : 4 * (h : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [h4h, hksq, hsqrtk_pos]
    rw [div_le_div_iff₀ hk_pos hsqrtk_pos]
    nlinarith only [hstep, Nat.cast_nonneg (α := ℝ) h]
  have hΦ_bd : ∀ m, |Φ_K m| ≤ 1 := fun m => by
    dsimp only [Φ_K]
    refine (abs_unifK_le _).trans ((unifK_mono fun π => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    have hK := K_op_iter_abs_le k F_K zero_le_one (fun τ => hg.1 _) m π
    calc |F_K π| * |(K_op k)^[m] F_K π| ≤ 1 * 1 := mul_le_mul (hg.1 _) hK (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  set B_2 : ℝ := ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m
  have hB2_bd : |B_2| ≤ 1 := by
    have hlam0 : 0 ≤ lam := (lambda_ball_bounds hd1 R ah ha0).1
    have hlam1 : 0 ≤ 1 - lam := by linarith [spec.hlam_hi]
    calc |B_2| ≤ ∑ m ∈ Finset.range (h + 1), |(Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * 1 := by
          apply Finset.sum_le_sum; intro m _
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΦ_bd m) (by positivity)
      _ = (lam + (1 - lam)) ^ h := by
          simp_rw [mul_one]; rw [add_pow]
          apply Finset.sum_congr rfl; intro m _; ring
      _ = 1 := by simp
  -- Bound the error inside `(z, t, e)` uniformly:
  let ψ_real (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    unifK k (fun τ =>
      g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)) *
      g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * net d l h e)))
  have hψ_bd : ∀ z t e σ, |ψ_real z t e σ| ≤ 1 := fun z t e σ => by
    dsimp only [ψ_real]
    refine (abs_unifK_le _).trans ((unifK_mono fun τ => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    calc |g _| * |g _| ≤ 1 * 1 := mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hper_e : ∀ z t e,
      |avg d l a (ψ_real z t e) - B_2| ≤
      2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
      2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
      2 * avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
      2 * avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
      2 * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
      ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)) := by
    intro z t e
    let sat (σ : Equiv.Perm (X d l)) : ℝ := ∑ i : Fin h,
      (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
       segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))
    have hsat_nn : ∀ σ, 0 ≤ sat σ := fun σ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (segWeightAt_nonneg _ _ _ _) (segWeightAt_nonneg _ _ _ _)
    by_cases hsep : PairSep d l R h e
    · rw [if_pos hsep, mul_zero, zero_add]
      have hB2_eq : B_2 = seqAvg d l a (fun n w => Φ_K (ballEffCount d l R ah h e n w)) :=
        (seqAvg_ball_count_eq_binom (R := R) (a_h := ah) hd1 ha0 e hsep Φ_K).symm
      rw [avg_eq_seqAvg, hB2_eq, ← seqAvg_sub d l a (B := 1) zero_le_one (fun n w => hψ_bd z t e _) (fun n w => hΦ_bd _)]
      let errFun (n : ℕ) (w : Fin n → E d l) : ℝ :=
        2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
        2 * maxUncut (net d l n w) (shiftedCut t z) +
        2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
        2 * Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
        sat (net d l n w) +
        ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ))
      have hpt : ∀ n w, |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)| ≤ errFun n w := by
        intro n w
        by_cases hgood : GoodH d l r k R ah h z t e n w
        · dsimp only [errFun, sat]; rw [if_pos hgood, mul_zero, zero_add]
          have h1 := goodH_pointwise_two_time_le hk1 spec.hR_ge8 hsep hgood hη0 g hg
          linarith
        · dsimp only [errFun]; rw [if_neg hgood, mul_one]
          have h2 : |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)| ≤ 2 := by
            calc |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)|
                ≤ |ψ_real z t e (net d l n w)| + |Φ_K (ballEffCount d l R ah h e n w)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hψ_bd z t e _) (hΦ_bd _)
              _ = 2 := by norm_num
          have hmu_nn : 0 ≤ maxUncut (net d l n w) (shiftedCut t z) := maxUncut_nonneg _ _
          have hsum_nn : 0 ≤ sat (net d l n w) := hsat_nn _
          have habs_nn : 0 ≤ |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| := abs_nonneg _
          have hrt_nn : 0 ≤ Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) :=
            Real.sqrt_nonneg _
          have hrem_nn : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
          linarith
      let B_e : ℝ := 10 + 2 * (k : ℝ) + 2 * (h : ℝ) * (k : ℝ) + (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)
      have hBe0 : 0 ≤ B_e := by positivity
      have hsw_le1 : ∀ σ j, segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j ≤ 1 := fun σ j => by
        unfold segWeight
        rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
        have h1 : inLen σ (shiftedCut t z) (shiftedCut_injective t z) j ≤ V d l :=
          (inLen_le_len _ _ _ _).trans (len_spec d l σ _).2.1
        exact_mod_cast h1
      have hsw_nn : ∀ σ j, 0 ≤ segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j := fun σ j => by
        unfold segWeight; positivity
      have hmu_bd : ∀ σ, |maxUncut σ (shiftedCut t z)| ≤ 1 := fun σ => by
        rw [abs_of_nonneg (maxUncut_nonneg _ _)]; exact maxUncut_le_one _ _
      have hcm_bd : ∀ σ, |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η| ≤ (k : ℝ) + 1 := fun σ => by
        have h1 : |cutMass σ (shiftedCut t z) (shiftedCut_injective t z)| ≤ (k : ℝ) := by
          unfold cutMass
          rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hsw_nn σ j)]
          calc ∑ j : Fin k, segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j
              ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => hsw_le1 σ j
            _ = (k : ℝ) := by simp
        have h2 : |η| ≤ 1 := by rw [abs_of_nonneg hη0]; exact spec.heta_hi
        linarith [abs_sub (cutMass σ (shiftedCut t z) (shiftedCut_injective t z)) η]
      have hrt_bd : ∀ σ, |Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)| ≤ (k : ℝ) := fun σ => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2 ≤ (k : ℝ) ^ 2 := by
          calc ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2
              ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                have := hsw_le1 σ j; have := hsw_nn σ j; nlinarith
            _ = (k : ℝ) := by simp
            _ ≤ (k : ℝ) ^ 2 := by
                have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg k))
      have hsat_bd : ∀ σ, |sat σ| ≤ 2 * (h : ℝ) * (k : ℝ) := fun σ => by
        rw [abs_of_nonneg (hsat_nn σ)]
        have hv_le : ∀ v, segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) v ≤ (k : ℝ) := fun v => by
          unfold segWeightAt
          calc ∑ j : Fin k, _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                split_ifs; exact hsw_le1 σ j; norm_num
            _ = (k : ℝ) := by simp
        calc sat σ ≤ ∑ _i : Fin h, (2 * (k : ℝ)) :=
              Finset.sum_le_sum fun i _ => by linarith [hv_le (e i).1, hv_le (edgeEnd2 (e i))]
          _ = 2 * (h : ℝ) * (k : ℝ) := by simp; ring
      have hhk_nn : (0 : ℝ) ≤ (h : ℝ) * (k : ℝ) := by positivity
      have hrem_nn : (0 : ℝ) ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
      have herr_bd : ∀ n w, |errFun n w| ≤ 2 * B_e := fun n w => by
        have hnn : 0 ≤ errFun n w := by
          dsimp only [errFun]
          have h1 : 0 ≤ maxUncut (net d l n w) (shiftedCut t z) := maxUncut_nonneg _ _
          have h2 : 0 ≤ sat (net d l n w) := hsat_nn _
          have h3 : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
          have h4 : 0 ≤ |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| := abs_nonneg _
          have h5 : 0 ≤ Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) :=
            Real.sqrt_nonneg _
          linarith
        rw [abs_of_nonneg hnn]; dsimp only [errFun, B_e]
        have h0 : (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
        have h1 := (abs_le.mp (hmu_bd (net d l n w))).2
        have h2 := hcm_bd (net d l n w)
        have h3 := (abs_le.mp (hrt_bd (net d l n w))).2
        have h4 := (abs_le.mp (hsat_bd (net d l n w))).2
        linarith [hrem_nn, hhk_nn]
      have habs_seq : |seqAvg d l a (fun n w => ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w))| ≤
          seqAvg d l a errFun := by
        have hdiff_bd : ∀ n w, |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)| ≤ 2 * B_e := fun n w => by
          have h2 := (abs_sub (ψ_real z t e (net d l n w)) (Φ_K (ballEffCount d l R ah h e n w))).trans
            (add_le_add (hψ_bd z t e (net d l n w)) (hΦ_bd (ballEffCount d l R ah h e n w)))
          dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]
        have hupper := seqAvg_le_seqAvg d l ha0 (B := 2 * B_e) (by positivity)
          hdiff_bd herr_bd (fun n w => (le_abs_self _).trans (hpt n w))
        have hlower : -seqAvg d l a errFun ≤
            seqAvg d l a (fun n w => ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)) := by
          have hneg : -seqAvg d l a errFun = seqAvg d l a (fun n w => -errFun n w) := by
            rw [show -seqAvg d l a errFun = (-1 : ℝ) * seqAvg d l a errFun by ring,
              ← seqAvg_mul_const d l a (-1) errFun]
            congr 1; funext n w; ring
          rw [hneg]
          exact seqAvg_le_seqAvg d l ha0 (B := 2 * B_e) (by positivity)
            (fun n w => by rw [abs_neg]; exact herr_bd n w) hdiff_bd
            (fun n w => by linarith [(abs_le.mp (hpt n w)).1])
        exact abs_le.mpr ⟨hlower, hupper⟩
      refine habs_seq.trans_eq ?_
      dsimp only [errFun]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w); have h3 := hrt_bd (net d l n w)
          have h4 := hsat_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) +
            2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
            2 * Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
            sat (net d l n w) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have hs_nn := hsat_nn (net d l n w)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, abs_le.mp h4, hhk_nn, hrem_nn])
        (fun _ _ => by
          rw [abs_of_nonneg hrem_nn]; dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w); have h3 := hrt_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) +
            2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
            2 * Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, hhk_nn, hrem_nn])
        (fun n w => (hsat_bd (net d l n w)).trans (by dsimp only [B_e]; linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]))]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) +
            2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, hhk_nn, hrem_nn])
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have := hrt_bd (net d l n w); dsimp only [B_e]
          linarith [hhk_nn, hrem_nn])]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num), abs_abs]
          have := hcm_bd (net d l n w); dsimp only [B_e]
          linarith [hhk_nn, hrem_nn])]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have := hmu_bd (net d l n w); dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])]
      simp only [seqAvg_mul_const, seqAvg_const]
      rw [← avg_eq_seqAvg d l a (fun σ => maxUncut σ (shiftedCut t z)),
        ← avg_eq_seqAvg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|),
        ← avg_eq_seqAvg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)),
        ← avg_eq_seqAvg d l a sat]
    · rw [if_neg hsep, mul_one]
      have h2 : |avg d l a (ψ_real z t e) - B_2| ≤ 2 := by
        have havg_bd : |avg d l a (ψ_real z t e)| ≤ 1 :=
          (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) (hψ_bd z t e)).trans_eq (avg_const d l a 1))
        linarith [abs_sub (avg d l a (ψ_real z t e)) B_2]
      have hnn_good : 0 ≤ seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by
        calc (0 : ℝ) = seqAvg d l a (fun _ _ => 0) := (seqAvg_const d l a 0).symm
          _ ≤ _ := seqAvg_le_seqAvg d l ha0 (B := 1) zero_le_one (fun _ _ => by simp)
              (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      have hnn_mu : 0 ≤ avg d l a (fun σ => maxUncut σ (shiftedCut t z)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
      have hnn_cm : 0 ≤ avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => abs_nonneg _
      have hnn_rt : 0 ≤ avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => Real.sqrt_nonneg _
      have hnn_sat : 0 ≤ avg d l a sat := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ hsat_nn
      have hnn_rem : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
      linarith
  -- Average `hper_e` over `(z, t, e)`:
  have hconst_B2 : B_2 = boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun _ => B_2)) := by
    rw [edgeAvg_const d l h hd1, boxCutAvg_const spec.hr_le spec.hkr]
  rw [hconst_B2, ← boxCutAvg_sub]
  have hsep_bd : edgeAvg d l h (fun e =>
      if PairSep d l R h e then (0 : ℝ) else 1) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1)
        ≤ (h : ℝ) ^ 2 * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := edgeAvg_not_pairSep_le hd1
      _ ≤ (h : ℝ) ^ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hball_ovl (sq_nonneg _)
      _ = (h : ℝ) ^ 2 / (k : ℝ) := by ring
      _ ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
          have hnn : 0 ≤ (h : ℝ) ^ 2 / (k : ℝ) := by positivity
          have h4eq : 4 * (h : ℝ) ^ 2 / (k : ℝ) = 4 * ((h : ℝ) ^ 2 / (k : ℝ)) := by ring
          linarith only [h4h2_le, hnn, h4eq]
  have hCp_nn : 0 ≤ C_p := by
    have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) := by
      calc (0 : ℝ) = boxCutAvg d l r k (fun _ _ => 0) := (boxCutAvg_const spec.hr_le spec.hkr 0).symm
        _ ≤ _ := boxCutAvg_mono fun z t => by
            calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
              _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
    have h1 : (0 : ℝ) ≤ C_p / Real.sqrt (k : ℝ) := h0.trans spec.huncut
    by_contra hc; push Not at hc
    have hneg : C_p / Real.sqrt (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hsqrtk_pos
    linarith only [h1, hneg]
  have hsat_avg : boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) ≤
      2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ (z : X d l) (t : BoxInj d l r k), edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
        (2 * (h : ℝ)) * avg d l a (fun σ =>
          ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun z t => by
      have hcomm : edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
          avg d l a (fun σ => edgeAvg d l h (fun e => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) := by
        unfold edgeAvg; rw [← avg_sum, ← avg_mul_const]
      rw [hcomm, ← avg_mul_const]
      apply congrArg (avg d l a); funext σ
      exact edgeAvg_sum_segWeightAt hd1 σ (shiftedCut t z) (shiftedCut_injective t z)
    simp_rw [hzt]; rw [boxCutAvg_smul]
    calc (2 * (h : ℝ)) * boxCutAvg d l r k (fun z t => avg d l a _)
        ≤ (2 * (h : ℝ)) * (C_p / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hwsq (by positivity)
      _ = (2 * C_p * (h : ℝ)) * (1 / (k : ℝ)) := by ring
      _ ≤ (2 * C_p * (h : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_k_le (by positivity)
      _ = 2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hgood_bd := prob_not_goodH_le hd ha0 spec hh
  have hineff_bd : (h : ℝ) * (ah : ℝ) / (V d l : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc (h : ℝ) * (ah : ℝ) / (V d l : ℝ)
        = (h : ℝ) * ((ah : ℝ) / (V d l : ℝ)) := by ring
      _ ≤ (h : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hineff_shift (Nat.cast_nonneg h)
      _ ≤ (h : ℝ) * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_k_le (Nat.cast_nonneg h)
      _ = (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  calc |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (ψ_real z t e)) -
          edgeAvg d l h (fun _ => B_2))|
      ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => |avg d l a (ψ_real z t e) - B_2|)) := by
        refine (boxCutAvg_abs_le _).trans (boxCutAvg_mono fun z t => ?_)
        rw [← edgeAvg_sub]; exact edgeAvg_abs_le _
    _ ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
          2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
          2 * avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
          2 * avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
          2 * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
          avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
          ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)))) :=
        boxCutAvg_mono fun z t => edgeAvg_mono (hper_e z t)
    _ = 2 * edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1) +
        2 * boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
          Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) +
        ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)) := by
        have hr_le : r ≤ l + 3 := spec.hr_le
        have hkr : k ≤ r ^ d := spec.hkr
        simp only [edgeAvg_add, edgeAvg_smul, edgeAvg_const d l h hd1]
        simp only [boxCutAvg_add, boxCutAvg_smul, boxCutAvg_const hr_le hkr]
    _ ≤ 2 * ((h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * ((2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) +
        ((h : ℝ) / Real.sqrt (k : ℝ) + (h : ℝ) / Real.sqrt (k : ℝ)) := by
        have h1 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤ C_p / Real.sqrt (k : ℝ) := spec.huncut
        have h2 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) ≤ C_p / Real.sqrt (k : ℝ) := spec.hmass
        have h3 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤ C_p / Real.sqrt (k : ℝ) := spec.hsqrt_wsq
        change boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) ≤ (2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ) at hgood_bd
        linarith only [hsep_bd, hgood_bd, h1, h2, h3, hsat_avg, hineff_bd, h4h2_le]
    _ = (6 * C_p + (6 * C_p + 12) * (h : ℝ)) / Real.sqrt (k : ℝ) := by ring
    _ ≤ (12 * C_p + 12) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) h]

open Classical in
/-- Fixed-`h` (`h ≤ √k / 4`) integrated error for the single-time mean at `t` vs `unifK k F_K`. -/
lemma fixed_h_one_time_sub_unifK_le {d l h : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (h : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let r := r_param d l
    let k := k_param d l
    let η := eta_L d l a
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ =>
        unifK k (fun τ =>
          g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * net d l h e)))))) -
      unifK k F_K| ≤
      (12 * C_p + 12) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
  intro r k η F_K
  change (h : ℝ) ≤ Real.sqrt (k : ℝ) / 4 at hh
  set R := R_ball_param l
  set ah := a_loc l
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hη0 : 0 ≤ η := by linarith [spec.heta_lo]
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hinv_k_le : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hsq
  have h4h2_le : 4 * (h : ℝ) ^ 2 / (k : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have h4h : 4 * (h : ℝ) ≤ Real.sqrt (k : ℝ) := by linarith only [hh]
    have hstep : 4 * (h : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [h4h, hksq, hsqrtk_pos]
    rw [div_le_div_iff₀ hk_pos hsqrtk_pos]
    nlinarith only [hstep, Nat.cast_nonneg (α := ℝ) h]
  set B_1 : ℝ := unifK k F_K
  have hB1_bd : |B_1| ≤ 1 := by
    dsimp only [B_1]
    exact (abs_unifK_le _).trans ((unifK_mono fun π => hg.1 _).trans_eq (unifK_const k 1))
  let ψ_one (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    unifK k (fun τ =>
      g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * net d l h e)))
  have hψ_bd : ∀ z t e σ, |ψ_one z t e σ| ≤ 1 := fun z t e σ => by
    dsimp only [ψ_one]
    exact (abs_unifK_le _).trans ((unifK_mono fun τ => hg.1 _).trans_eq (unifK_const k 1))
  have hper_e : ∀ z t e,
      |avg d l a (ψ_one z t e) - B_1| ≤
      2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
      2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
      avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
      avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
      avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
      (h : ℝ) * (ah : ℝ) / (V d l : ℝ) := by
    intro z t e
    let sat (σ : Equiv.Perm (X d l)) : ℝ := ∑ i : Fin h,
      (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
       segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))
    have hsat_nn : ∀ σ, 0 ≤ sat σ := fun σ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (segWeightAt_nonneg _ _ _ _) (segWeightAt_nonneg _ _ _ _)
    by_cases hsep : PairSep d l R h e
    · rw [if_pos hsep, mul_zero, zero_add]
      rw [avg_eq_seqAvg, ← seqAvg_const d l a B_1,
        ← seqAvg_sub d l a (B := 1) zero_le_one (fun n w => hψ_bd z t e _) (fun _ _ => hB1_bd)]
      let errFun (n : ℕ) (w : Fin n → E d l) : ℝ :=
        2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
        maxUncut (net d l n w) (shiftedCut t z) +
        |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
        Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
        sat (net d l n w) +
        (h : ℝ) * (ah : ℝ) / (V d l : ℝ)
      have hpt : ∀ n w, |ψ_one z t e (net d l n w) - B_1| ≤ errFun n w := by
        intro n w
        by_cases hgood : GoodH d l r k R ah h z t e n w
        · dsimp only [errFun, sat]; rw [if_pos hgood, mul_zero, zero_add]
          have h1 := goodH_pointwise_one_time_le hk1 spec.hR_ge8 hsep hgood hη0 g hg
          linarith
        · dsimp only [errFun]; rw [if_neg hgood, mul_one]
          have h2 : |ψ_one z t e (net d l n w) - B_1| ≤ 2 := by
            linarith [abs_sub (ψ_one z t e (net d l n w)) B_1, hψ_bd z t e (net d l n w), hB1_bd]
          have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
          have hsum_nn := hsat_nn (net d l n w)
          have hrem_nn : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) := by positivity
          linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η),
            Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)]
      let B_e : ℝ := 10 + 2 * (k : ℝ) + 2 * (h : ℝ) * (k : ℝ) + (h : ℝ) * (ah : ℝ) / (V d l : ℝ)
      have hsw_le1 : ∀ σ j, segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j ≤ 1 := fun σ j => by
        unfold segWeight; rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
        exact_mod_cast (inLen_le_len _ _ _ _).trans (len_spec d l σ _).2.1
      have hsw_nn : ∀ σ j, 0 ≤ segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j := fun σ j => by
        unfold segWeight; positivity
      have hmu_bd : ∀ σ, |maxUncut σ (shiftedCut t z)| ≤ 1 := fun σ => by
        rw [abs_of_nonneg (maxUncut_nonneg _ _)]; exact maxUncut_le_one _ _
      have hcm_bd : ∀ σ, |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η| ≤ (k : ℝ) + 1 := fun σ => by
        have h1 : |cutMass σ (shiftedCut t z) (shiftedCut_injective t z)| ≤ (k : ℝ) := by
          unfold cutMass; rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hsw_nn σ j)]
          exact (Finset.sum_le_sum fun j _ => hsw_le1 σ j).trans_eq (by simp)
        have h2 : |η| ≤ 1 := by rw [abs_of_nonneg hη0]; exact spec.heta_hi
        linarith [abs_sub (cutMass σ (shiftedCut t z) (shiftedCut_injective t z)) η]
      have hrt_bd : ∀ σ, |Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)| ≤ (k : ℝ) := fun σ => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2 ≤ (k : ℝ) ^ 2 := by
          calc ∑ j : Fin k, _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                have := hsw_le1 σ j; have := hsw_nn σ j; nlinarith
            _ = (k : ℝ) := by simp
            _ ≤ (k : ℝ) ^ 2 := by
                have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg k))
      have hsat_bd : ∀ σ, |sat σ| ≤ 2 * (h : ℝ) * (k : ℝ) := fun σ => by
        rw [abs_of_nonneg (hsat_nn σ)]
        have hv_le : ∀ v, segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) v ≤ (k : ℝ) := fun v => by
          unfold segWeightAt
          calc ∑ j : Fin k, _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                split_ifs; exact hsw_le1 σ j; norm_num
            _ = (k : ℝ) := by simp
        calc sat σ ≤ ∑ _i : Fin h, (2 * (k : ℝ)) :=
              Finset.sum_le_sum fun i _ => by linarith [hv_le (e i).1, hv_le (edgeEnd2 (e i))]
          _ = 2 * (h : ℝ) * (k : ℝ) := by simp; ring
      have hhk_nn : (0 : ℝ) ≤ (h : ℝ) * (k : ℝ) := by positivity
      have hrem_nn : (0 : ℝ) ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) := by positivity
      have herr_bd : ∀ n w, |errFun n w| ≤ 2 * B_e := fun n w => by
        have hnn : 0 ≤ errFun n w := by
          dsimp only [errFun]
          have h1 := maxUncut_nonneg (net d l n w) (shiftedCut t z)
          have h2 := hsat_nn (net d l n w)
          have h3 : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
          linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2), hrem_nn]
        rw [abs_of_nonneg hnn]; dsimp only [errFun, B_e]
        have h0 : (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
        linarith [(abs_le.mp (hmu_bd (net d l n w))).2, hcm_bd (net d l n w),
          (abs_le.mp (hrt_bd (net d l n w))).2, (abs_le.mp (hsat_bd (net d l n w))).2, hhk_nn, hrem_nn]
      have habs_seq : |seqAvg d l a (fun n w => ψ_one z t e (net d l n w) - B_1)| ≤ seqAvg d l a errFun := by
        have hdiff_bd : ∀ n w, |ψ_one z t e (net d l n w) - B_1| ≤ 2 * B_e := fun n w =>
          (abs_sub _ _).trans (by dsimp only [B_e]; linarith [hψ_bd z t e (net d l n w), hB1_bd, Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])
        have hupper := seqAvg_le_seqAvg d l ha0 (B := 2 * B_e) (by positivity)
          hdiff_bd herr_bd (fun n w => (le_abs_self _).trans (hpt n w))
        have hlower : -seqAvg d l a errFun ≤ seqAvg d l a (fun n w => ψ_one z t e (net d l n w) - B_1) := by
          have hneg : -seqAvg d l a errFun = seqAvg d l a (fun n w => -errFun n w) := by
            rw [show -seqAvg d l a errFun = (-1 : ℝ) * seqAvg d l a errFun by ring,
              ← seqAvg_mul_const d l a (-1) errFun]
            congr 1; funext n w; ring
          rw [hneg]
          exact seqAvg_le_seqAvg d l ha0 (B := 2 * B_e) (by positivity)
            (fun n w => by rw [abs_neg]; exact herr_bd n w) hdiff_bd
            (fun n w => by linarith [(abs_le.mp (hpt n w)).1])
        exact abs_le.mpr ⟨hlower, hupper⟩
      refine habs_seq.trans_eq ?_
      dsimp only [errFun]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w); have h3 := hrt_bd (net d l n w)
          have h4 := hsat_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            maxUncut (net d l n w) (shiftedCut t z) +
            |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
            Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
            sat (net d l n w) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have hs_nn := hsat_nn (net d l n w)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, abs_le.mp h4, hhk_nn, hrem_nn])
        (fun _ _ => by
          rw [abs_of_nonneg hrem_nn]; dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w); have h3 := hrt_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            maxUncut (net d l n w) (shiftedCut t z) +
            |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
            Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, hhk_nn, hrem_nn])
        (fun n w => (hsat_bd (net d l n w)).trans (by dsimp only [B_e]; linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]))]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            maxUncut (net d l n w) (shiftedCut t z) +
            |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, hhk_nn, hrem_nn])
        (fun n w => (hrt_bd (net d l n w)).trans (by dsimp only [B_e]; linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]))]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            maxUncut (net d l n w) (shiftedCut t z) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])
        (fun n w => by
          rw [abs_abs]
          exact (hcm_bd (net d l n w)).trans (by dsimp only [B_e]; linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]))]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])
        (fun n w => (hmu_bd (net d l n w)).trans (by dsimp only [B_e]; linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]))]
      simp only [seqAvg_mul_const, seqAvg_const]
      rw [← avg_eq_seqAvg d l a (fun σ => maxUncut σ (shiftedCut t z)),
        ← avg_eq_seqAvg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|),
        ← avg_eq_seqAvg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)),
        ← avg_eq_seqAvg d l a sat]
    · rw [if_neg hsep, mul_one]
      have h2 : |avg d l a (ψ_one z t e) - B_1| ≤ 2 := by
        have havg_bd : |avg d l a (ψ_one z t e)| ≤ 1 :=
          (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) (hψ_bd z t e)).trans_eq (avg_const d l a 1))
        linarith [abs_sub (avg d l a (ψ_one z t e)) B_1]
      have hnn_good : 0 ≤ seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by
        calc (0 : ℝ) = seqAvg d l a (fun _ _ => 0) := (seqAvg_const d l a 0).symm
          _ ≤ _ := seqAvg_le_seqAvg d l ha0 (B := 1) zero_le_one (fun _ _ => by simp)
              (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      have hnn_mu : 0 ≤ avg d l a (fun σ => maxUncut σ (shiftedCut t z)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
      have hnn_cm : 0 ≤ avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => abs_nonneg _
      have hnn_rt : 0 ≤ avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => Real.sqrt_nonneg _
      have hnn_sat : 0 ≤ avg d l a sat := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ hsat_nn
      have hnn_rem : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) := by positivity
      linarith
  have hconst_B1 : B_1 = boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun _ => B_1)) := by
    rw [edgeAvg_const d l h hd1, boxCutAvg_const spec.hr_le spec.hkr]
  rw [hconst_B1, ← boxCutAvg_sub]
  have hsep_bd : edgeAvg d l h (fun e =>
      if PairSep d l R h e then (0 : ℝ) else 1) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1)
        ≤ (h : ℝ) ^ 2 * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := edgeAvg_not_pairSep_le hd1
      _ ≤ (h : ℝ) ^ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hball_ovl (sq_nonneg _)
      _ = (h : ℝ) ^ 2 / (k : ℝ) := by ring
      _ ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
          have hnn : 0 ≤ (h : ℝ) ^ 2 / (k : ℝ) := by positivity
          have h4eq : 4 * (h : ℝ) ^ 2 / (k : ℝ) = 4 * ((h : ℝ) ^ 2 / (k : ℝ)) := by ring
          linarith only [h4h2_le, hnn, h4eq]
  have hCp_nn : 0 ≤ C_p := by
    have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) := by
      calc (0 : ℝ) = boxCutAvg d l r k (fun _ _ => 0) := (boxCutAvg_const spec.hr_le spec.hkr 0).symm
        _ ≤ _ := boxCutAvg_mono fun z t => by
            calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
              _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
    have h1 : (0 : ℝ) ≤ C_p / Real.sqrt (k : ℝ) := h0.trans spec.huncut
    by_contra hc; push Not at hc
    have hneg : C_p / Real.sqrt (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hsqrtk_pos
    linarith only [h1, hneg]
  have hsat_avg : boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) ≤
      2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ (z : X d l) (t : BoxInj d l r k), edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
        (2 * (h : ℝ)) * avg d l a (fun σ =>
          ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun z t => by
      have hcomm : edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
          avg d l a (fun σ => edgeAvg d l h (fun e => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) := by
        unfold edgeAvg; rw [← avg_sum, ← avg_mul_const]
      rw [hcomm, ← avg_mul_const]
      apply congrArg (avg d l a); funext σ
      exact edgeAvg_sum_segWeightAt hd1 σ (shiftedCut t z) (shiftedCut_injective t z)
    simp_rw [hzt]; rw [boxCutAvg_smul]
    calc (2 * (h : ℝ)) * boxCutAvg d l r k (fun z t => avg d l a _)
        ≤ (2 * (h : ℝ)) * (C_p / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hwsq (by positivity)
      _ = (2 * C_p * (h : ℝ)) * (1 / (k : ℝ)) := by ring
      _ ≤ (2 * C_p * (h : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_k_le (by positivity)
      _ = 2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hgood_bd := prob_not_goodH_le hd ha0 spec hh
  have hineff_bd : (h : ℝ) * (ah : ℝ) / (V d l : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc (h : ℝ) * (ah : ℝ) / (V d l : ℝ) = (h : ℝ) * ((ah : ℝ) / (V d l : ℝ)) := by ring
      _ ≤ (h : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hineff_shift (Nat.cast_nonneg h)
      _ ≤ (h : ℝ) * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_k_le (Nat.cast_nonneg h)
      _ = (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  calc |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (ψ_one z t e)) -
          edgeAvg d l h (fun _ => B_1))|
      ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => |avg d l a (ψ_one z t e) - B_1|)) := by
        refine (boxCutAvg_abs_le _).trans (boxCutAvg_mono fun z t => ?_)
        rw [← edgeAvg_sub]; exact edgeAvg_abs_le _
    _ ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
          2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
          avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
          avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
          avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
          avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
          (h : ℝ) * (ah : ℝ) / (V d l : ℝ))) :=
        boxCutAvg_mono fun z t => edgeAvg_mono (hper_e z t)
    _ = 2 * edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1) +
        2 * boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) +
        boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) +
        boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) +
        boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
          Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) +
        (h : ℝ) * (ah : ℝ) / (V d l : ℝ) := by
        have hr_le : r ≤ l + 3 := spec.hr_le
        have hkr : k ≤ r ^ d := spec.hkr
        simp only [edgeAvg_add, edgeAvg_smul, edgeAvg_const d l h hd1]
        simp only [boxCutAvg_add, boxCutAvg_smul, boxCutAvg_const hr_le hkr]
    _ ≤ 2 * ((h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * ((2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ)) +
        C_p / Real.sqrt (k : ℝ) +
        C_p / Real.sqrt (k : ℝ) +
        C_p / Real.sqrt (k : ℝ) +
        2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) +
        (h : ℝ) / Real.sqrt (k : ℝ) := by
        have h1 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤ C_p / Real.sqrt (k : ℝ) := spec.huncut
        have h2 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) ≤ C_p / Real.sqrt (k : ℝ) := spec.hmass
        have h3 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤ C_p / Real.sqrt (k : ℝ) := spec.hsqrt_wsq
        change boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) ≤ (2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ) at hgood_bd
        linarith only [hsep_bd, hgood_bd, h1, h2, h3, hsat_avg, hineff_bd]
    _ = (3 * C_p + (6 * C_p + 11) * (h : ℝ)) / Real.sqrt (k : ℝ) := by ring
    _ ≤ (12 * C_p + 12) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) h]

end FixedHIntegratedBounds

section MainCouplingQ31

/-- Poisson-summed comparison for a sequence `A h` vs `B h` bounded by `1`, with
`|A h - B h| ≤ C * (1 + h) / √k` for all `h ≤ ⌊√k / 4⌋`. -/
private lemma poisson_series_diff_le {u C k_r : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C) (hk : 16 ≤ k_r)
    (A B : ℕ → ℝ) (hA : ∀ h, |A h| ≤ 1) (hB : ∀ h, |B h| ≤ 1)
    (hsmall : ∀ h : ℕ, (h : ℝ) ≤ Real.sqrt k_r / 4 → |A h - B h| ≤ C * (1 + (h : ℝ)) / Real.sqrt k_r) :
    |Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * A h -
     Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * B h| ≤
      (C + 8) * (1 + u) / Real.sqrt k_r := by
  have hk_pos : 0 < k_r := by linarith
  have hsqrtk_pos : 0 < Real.sqrt k_r := Real.sqrt_pos.mpr hk_pos
  set H : ℕ := Nat.floor (Real.sqrt k_r / 4)
  have hH_gt : Real.sqrt k_r / 4 < ((H + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt k_r / 4)
    push_cast; exact this
  have hsA : Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) * A h) :=
    Summable.of_norm_bounded (g := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hA h)
  have hsB : Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) * B h) :=
    Summable.of_norm_bounded (g := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hB h)
  have hs_diff : Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) * |A h - B h|) :=
    Summable.of_norm_bounded (g := fun h => (u ^ h / (h.factorial : ℝ)) * 2)
      ((Real.summable_pow_div_factorial u).mul_right 2) fun h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (A h) (B h), hA h, hB h]) (by positivity)
  have hs_1h : Summable (fun h : ℕ => (C / Real.sqrt k_r) * ((u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ)))) := by
    apply Summable.mul_left
    have hs1 : Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) * (h : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine ((Real.summable_pow_div_factorial u).mul_left u).congr fun m => ?_
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hm]
    have hadd := (Real.summable_pow_div_factorial u).add hs1
    refine hadd.congr fun h => by ring
  have hs_tail : Summable (fun h : ℕ => 2 * (if H < h then u ^ h / (h.factorial : ℝ) else 0)) :=
    (Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
      (fun h => by split_ifs; exact le_rfl; positivity)
      (Real.summable_pow_div_factorial u)).mul_left 2
  have hpt : ∀ h : ℕ, (u ^ h / (h.factorial : ℝ)) * |A h - B h| ≤
      (C / Real.sqrt k_r) * ((u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ))) +
      2 * (if H < h then u ^ h / (h.factorial : ℝ) else 0) := by
    intro h
    by_cases hh : H < h
    · rw [if_pos hh]
      have h2 : |A h - B h| ≤ 2 := by linarith [abs_sub (A h) (B h), hA h, hB h]
      have h1 : (u ^ h / (h.factorial : ℝ)) * |A h - B h| ≤ 2 * (u ^ h / (h.factorial : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ u ^ h / (h.factorial : ℝ) by positivity]
      have hnn : 0 ≤ (C / Real.sqrt k_r) * ((u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ))) := by positivity
      linarith
    · rw [if_neg hh, mul_zero, add_zero]
      have hle_H : h ≤ H := Nat.le_of_not_lt hh
      have hle_r : (h : ℝ) ≤ Real.sqrt k_r / 4 :=
        (Nat.cast_le.mpr hle_H).trans (Nat.floor_le (by positivity))
      calc (u ^ h / (h.factorial : ℝ)) * |A h - B h|
          ≤ (u ^ h / (h.factorial : ℝ)) * (C * (1 + (h : ℝ)) / Real.sqrt k_r) :=
            mul_le_mul_of_nonneg_left (hsmall h hle_r) (by positivity)
        _ = (C / Real.sqrt k_r) * ((u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ))) := by ring
  have hsub_eq : Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * A h -
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * B h =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * (A h - B h) := by
    rw [← mul_sub, ← hsA.tsum_sub hsB]
    congr 1; apply tsum_congr; intro h; ring
  rw [hsub_eq, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have habs_tsum : |∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * (A h - B h)| ≤
      ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * |A h - B h| := by
    have hnn : ∀ h : ℕ, 0 ≤ u ^ h / (h.factorial : ℝ) := fun h => by positivity
    have hnorm := norm_tsum_le_tsum_norm (f := fun h : ℕ => (u ^ h / (h.factorial : ℝ)) * (A h - B h))
      (hs_diff.congr fun h => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn h)])
    refine (Real.norm_eq_abs _ ▸ hnorm).trans_eq (tsum_congr fun h => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn h)]
  have htail_bd : Real.exp (-u) * ∑' h : ℕ, (if H < h then u ^ h / (h.factorial : ℝ) else 0) ≤
      4 * u / Real.sqrt k_r := by
    calc Real.exp (-u) * ∑' h : ℕ, (if H < h then u ^ h / (h.factorial : ℝ) else 0)
        ≤ u / ((H + 1 : ℕ) : ℝ) := poisson_tail_le hu H
      _ ≤ u / (Real.sqrt k_r / 4) := div_le_div_of_nonneg_left hu (by positivity) hH_gt.le
      _ = 4 * u / Real.sqrt k_r := by ring
  calc Real.exp (-u) * |∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * (A h - B h)|
      ≤ Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * |A h - B h| :=
        mul_le_mul_of_nonneg_left habs_tsum (Real.exp_pos _).le
    _ ≤ Real.exp (-u) * ∑' h : ℕ,
          ((C / Real.sqrt k_r) * ((u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ))) +
           2 * (if H < h then u ^ h / (h.factorial : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (hs_diff.tsum_le_tsum hpt (hs_1h.add hs_tail)) (Real.exp_pos _).le
    _ = (C / Real.sqrt k_r) * (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ))) +
        2 * (Real.exp (-u) * ∑' h : ℕ, (if H < h then u ^ h / (h.factorial : ℝ) else 0)) := by
        rw [hs_1h.tsum_add hs_tail, tsum_mul_left, tsum_mul_left]; ring
    _ ≤ (C / Real.sqrt k_r) * (1 + u) + 2 * (4 * u / Real.sqrt k_r) := by
        rw [poisson_one_add_h u]; linarith
    _ = (C * (1 + u) + 8 * u) / Real.sqrt k_r := by ring
    _ ≤ (C + 8) * (1 + u) / Real.sqrt k_r := by
        apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
        nlinarith

/-- Box-reconnection Poisson expansion helper for two-time expectations (free `r, k` to keep `whnf` fast). -/
private lemma boxCut_two_time_poisson_eq {d l r k : ℕ} (hd1 : 1 ≤ d) {a t : ℝ} (ha0 : 0 ≤ a)
    (hat : a ≤ t) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let u := (d : ℝ) * (V d l : ℝ) * (t - a)
    let F_real (σ : Equiv.Perm (X d l)) : ℝ :=
      g (ranks d l σ) * avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t_c =>
        (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
          avg d l a (fun σ => F_real (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ))) =
    Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
      boxCutAvg d l r k (fun z t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
        unifK k (fun τ =>
          g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) := by
  intro u F_real
  have hV_pos : 0 < V d l := V_pos d l
  have hta : 0 ≤ t - a := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hF_exp : ∀ σ' : Equiv.Perm (X d l),
      F_real σ' = Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => g (ranks d l σ') * g (ranks d l (σ' * net d l h e))) := fun σ' => by
    dsimp only [F_real, u]
    have hcomm : (fun ρ : Equiv.Perm (X d l) => g (ranks d l (ρ * σ'))) =
        fun ρ => g (ranks d l (σ' * ρ)) := by funext ρ; rw [ranks_mul_comm]
    rw [hcomm, avg_eq_poisson_edgeAvg d l hd1 (t - a) (fun ρ => g (ranks d l (σ' * ρ)))]
    rw [← mul_assoc, mul_comm (g (ranks d l σ')) (Real.exp (-((d : ℝ) * (V d l : ℝ) * (t - a)))), mul_assoc, ← tsum_mul_left]
    congr 1; apply tsum_congr; intro h
    rw [edgeAvg_smul]; ring
  have hsum_h : ∀ (z : X d l) (t_c : BoxInj d l r k) (τ : Equiv.Perm (Fin k)),
      Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) *
        avg d l a (fun σ => edgeAvg d l h (fun e =>
          g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))) := fun z t_c τ =>
    Summable.of_norm_bounded (g := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right (by positivity) ?_
        refine (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun σ => ?_).trans_eq (avg_const d l a 1))
        refine edgeAvg_le_of_bound hd1 fun e => ?_
        rw [abs_mul]; exact (mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hinner : ∀ (z : X d l) (t_c : BoxInj d l r k) (τ : Equiv.Perm (Fin k)),
      avg d l a (fun σ => F_real (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        avg d l a (fun σ => edgeAvg d l h (fun e =>
          g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) := fun z t_c τ => by
    simp_rw [hF_exp, avg_mul_const]
    congr 1
    rw [avg_tsum_of_bounded d l (B := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) _ (fun h σ => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right (by positivity) (edgeAvg_le_of_bound hd1 fun e => ?_)
        rw [abs_mul]; exact (mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))]
    apply tsum_congr; intro h; rw [avg_mul_const]
  simp_rw [hinner]
  have hswap1 : ∀ (z : X d l) (t_c : BoxInj d l r k),
      (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
        Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
          avg d l a (fun σ => edgeAvg d l h (fun e =>
            g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))) := fun z t_c => by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (k.factorial : ℝ)) (Real.exp (-u)), mul_assoc]
    congr 1
    rw [← Summable.tsum_finsetSum (fun τ _ => hsum_h z t_c τ), ← tsum_mul_left]
    apply tsum_congr; intro h
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (k.factorial : ℝ)), mul_assoc]
    congr 1
    have h1 : ∀ τ, avg d l a (fun σ => edgeAvg d l h (fun e =>
        g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
        g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) =
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) := fun τ => by
      unfold edgeAvg; rw [avg_mul_const, avg_sum]
    simp_rw [h1, ← edgeAvg_sum, ← edgeAvg_smul]
    congr 1; funext e
    unfold unifK; rw [avg_mul_const, avg_sum]
  simp_rw [hswap1]
  have hsum_zt : ∀ (z : X d l) (t_c : BoxInj d l r k),
      Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) := fun z t_c =>
    Summable.of_norm_bounded (g := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right (by positivity) (edgeAvg_le_of_bound hd1 fun e => ?_)
        refine (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun σ => ?_).trans_eq (avg_const d l a 1))
        refine (abs_unifK_le _).trans ((unifK_mono fun τ => ?_).trans_eq (unifK_const k 1))
        rw [abs_mul]; exact (mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hswap2 : ∀ z : X d l,
      boxInjAvg d l r k (fun t_c => Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        boxInjAvg d l r k (fun t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) := fun z => by
    unfold boxInjAvg
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / ((Fintype.card (BoxInj d l r k) : ℝ))) (Real.exp (-u)), mul_assoc]
    congr 1
    rw [← Summable.tsum_finsetSum (fun t_c _ => hsum_zt z t_c), ← tsum_mul_left]
    apply tsum_congr; intro h; rw [← Finset.mul_sum]; ring
  simp_rw [hswap2]
  have hsum_z : ∀ z : X d l,
      Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) *
        boxInjAvg d l r k (fun t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))))) := fun z => by
    have h1 := summable_sum (s := (Finset.univ : Finset (BoxInj d l r k))) (fun t_c _ => hsum_zt z t_c)
    refine (h1.mul_left (1 / (Fintype.card (BoxInj d l r k) : ℝ))).congr fun h => ?_
    unfold boxInjAvg; rw [← Finset.mul_sum]; ring
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (V d l : ℝ)) (Real.exp (-u)), mul_assoc]
  congr 1
  rw [← Summable.tsum_finsetSum (fun z _ => hsum_z z), ← tsum_mul_left]
  apply tsum_congr; intro h
  unfold boxCutAvg; rw [← Finset.mul_sum]; ring

/-- Two-time expectation comparison between `covReal`'s first term and `covK`'s first term. -/
private lemma two_time_expectation_diff_le {d l : ℕ} (hd : 3 ≤ d) {a t M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (hat : a ≤ t) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hCp : 0 ≤ C_p) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let k := k_param d l
    let lam := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
    let η := eta_L d l a
    let u := (d : ℝ) * (V d l : ℝ) * (t - a)
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    |avg d l a (fun σ => g (ranks d l σ) * avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))) -
     unifK k (fun π => F_K π * P_t k (lam * u) F_K π)| ≤
      (12 * C_p + 23) * (1 + u) / Real.sqrt (k : ℝ) := by
  intro k lam η u F_K
  set r := r_param d l
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hV_pos : 0 < V d l := V_pos d l
  have hta : 0 ≤ t - a := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
  let F_real (σ : Equiv.Perm (X d l)) : ℝ :=
    g (ranks d l σ) * avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))
  have hF_bd : ∀ σ, |F_real σ| ≤ 1 := fun σ => by
    dsimp only [F_real]; rw [abs_mul]
    have h2 : |avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))| ≤ 1 :=
      (avg_abs_le d l hta _).trans
        ((avg_mono d l (t - a) hta _ (fun _ => 1) fun _ => hg.1 _).trans_eq (avg_const d l (t - a) 1))
    calc |g _| * |avg d l (t - a) _| ≤ 1 * 1 := mul_le_mul (hg.1 _) h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hq25 := spec.hQ25 F_real hF_bd
  let A_2 (h : ℕ) : ℝ :=
    boxCutAvg d l r k (fun z t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
      unifK k (fun τ =>
        g (ranks d l (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) *
        g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))))
  let Φ_K (m : ℕ) : ℝ := unifK k (fun π => F_K π * ((K_op k)^[m] F_K π))
  let B_2 (h : ℕ) : ℝ := ∑ m ∈ Finset.range (h + 1),
    (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m
  have hA2_bd : ∀ h, |A_2 h| ≤ 1 := fun h => by
    dsimp only [A_2]
    refine (boxCutAvg_abs_le _).trans ((boxCutAvg_mono fun z t_c => ?_).trans_eq (boxCutAvg_const spec.hr_le spec.hkr 1))
    refine edgeAvg_le_of_bound hd1 fun e => ?_
    refine (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun σ => ?_).trans_eq (avg_const d l a 1))
    refine (abs_unifK_le _).trans ((unifK_mono fun τ => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    exact (mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hΦ_bd : ∀ m, |Φ_K m| ≤ 1 := fun m => by
    dsimp only [Φ_K]
    refine (abs_unifK_le _).trans ((unifK_mono fun π => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    exact (mul_le_mul (hg.1 _) (K_op_iter_abs_le k F_K zero_le_one (fun τ => hg.1 _) m π)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hB2_bd : ∀ h, |B_2 h| ≤ 1 := fun h => by
    dsimp only [B_2]
    have hlam0 : 0 ≤ lam := (lambda_ball_bounds hd1 (R_ball_param l) (a_loc l) ha0).1
    have hlam1 : 0 ≤ 1 - lam := by linarith [spec.hlam_hi]
    calc |∑ m ∈ Finset.range (h + 1), _|
        ≤ ∑ m ∈ Finset.range (h + 1), |(Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * 1 := by
          apply Finset.sum_le_sum; intro m _
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΦ_bd m) (by positivity)
      _ = (lam + (1 - lam)) ^ h := by
          simp_rw [mul_one]; rw [add_pow]; apply Finset.sum_congr rfl; intro m _; ring
      _ = 1 := by simp
  have hEbox_eq := boxCut_two_time_poisson_eq (l := l) (r := r) (k := k) hd1 ha0 hat g hg
  -- Express `E_K_2` as the Poisson(`u`) series of `B_2 h` via `poisson_binom_thinning`:
  have hEK_eq : unifK k (fun π => F_K π * P_t k (lam * u) F_K π) =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * B_2 h := by
    have hlam0 : 0 ≤ lam := (lambda_ball_bounds hd1 (R_ball_param l) (a_loc l) ha0).1
    rw [poisson_binom_thinning hu0 hlam0 spec.hlam_hi zero_le_one Φ_K hΦ_bd]
    unfold unifK P_t
    have hsum_π : ∀ π : Equiv.Perm (Fin k),
        Summable (fun m : ℕ => F_K π * (((lam * u) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π))) := fun π =>
      (P_t_summable k (lam * u) F_K π).mul_left (F_K π)
    have hpull : ∀ π : Equiv.Perm (Fin k),
        F_K π * (Real.exp (-(lam * u)) * ∑' m : ℕ, ((lam * u) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π)) =
        Real.exp (-(lam * u)) * ∑' m : ℕ, F_K π * (((lam * u) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π)) := fun π => by
      rw [← mul_assoc, mul_comm (F_K π) (Real.exp (-(lam * u))), mul_assoc, ← tsum_mul_left]
    simp_rw [hpull]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (k.factorial : ℝ)) (Real.exp (-(lam * u))), mul_assoc]
    congr 1
    rw [← Summable.tsum_finsetSum (fun π _ => hsum_π π), ← tsum_mul_left]
    apply tsum_congr; intro m
    dsimp only [Φ_K]; unfold unifK
    have hre : ∀ π : Equiv.Perm (Fin k),
        F_K π * (((lam * u) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π)) =
        ((lam * u) ^ m / (m.factorial : ℝ)) * (F_K π * ((K_op k)^[m] F_K π)) := fun _ => by ring
    simp_rw [hre, ← Finset.mul_sum]; ring
  have hseries := poisson_series_diff_le hu0 (by linarith : 0 ≤ 12 * C_p + 12)
    (by exact_mod_cast spec.hk_ge16 : (16 : ℝ) ≤ (k : ℝ)) A_2 B_2 hA2_bd hB2_bd
    (fun h hh => fixed_h_two_time_sub_binom_le hd ha0 spec hh g hg)
  rw [hEbox_eq] at hq25
  rw [hEK_eq]
  have htri := abs_sub_le (avg d l a F_real)
    (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * A_2 h)
    (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * B_2 h)
  rw [abs_sub_comm (avg d l a F_real) (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * A_2 h)] at htri
  have h3le : 3 / Real.sqrt (k : ℝ) ≤ 3 * (1 + u) / Real.sqrt (k : ℝ) := by
    apply div_le_div_of_nonneg_right _ hsqrtk_pos.le; linarith
  have h12 : (12 * C_p + 12 + 8) * (1 + u) / Real.sqrt (k : ℝ) = (12 * C_p + 20) * (1 + u) / Real.sqrt (k : ℝ) := by ring
  calc |avg d l a F_real - Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * B_2 h|
      ≤ 3 / Real.sqrt (k : ℝ) + (12 * C_p + 12 + 8) * (1 + u) / Real.sqrt (k : ℝ) := by linarith
    _ ≤ 3 * (1 + u) / Real.sqrt (k : ℝ) + (12 * C_p + 20) * (1 + u) / Real.sqrt (k : ℝ) := by linarith only [h3le, h12]
    _ = (12 * C_p + 23) * (1 + u) / Real.sqrt (k : ℝ) := by ring

/-- Box-reconnection Poisson expansion helper for single-time expectations at `t`. -/
private lemma boxCut_one_time_poisson_eq {d l r k : ℕ} (hd1 : 1 ≤ d) {a t : ℝ} (ha0 : 0 ≤ a)
    (hat : a ≤ t) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let u := (d : ℝ) * (V d l : ℝ) * (t - a)
    let F_one (σ : Equiv.Perm (X d l)) : ℝ := avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t_c =>
        (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
          avg d l a (fun σ => F_one (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ))) =
    Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
      boxCutAvg d l r k (fun z t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
        unifK k (fun τ =>
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) := by
  intro u F_one
  have hV_pos : 0 < V d l := V_pos d l
  have hta : 0 ≤ t - a := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hF_exp : ∀ σ' : Equiv.Perm (X d l),
      F_one σ' = Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => g (ranks d l (σ' * net d l h e))) := fun σ' => by
    dsimp only [F_one, u]
    have hcomm : (fun ρ : Equiv.Perm (X d l) => g (ranks d l (ρ * σ'))) =
        fun ρ => g (ranks d l (σ' * ρ)) := by funext ρ; rw [ranks_mul_comm]
    rw [hcomm, avg_eq_poisson_edgeAvg d l hd1 (t - a) (fun ρ => g (ranks d l (σ' * ρ)))]
  have hsum_h : ∀ (z : X d l) (t_c : BoxInj d l r k) (τ : Equiv.Perm (Fin k)),
      Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) *
        avg d l a (fun σ => edgeAvg d l h (fun e =>
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))) := fun z t_c τ =>
    Summable.of_norm_bounded (g := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right (by positivity) ?_
        refine (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun σ => ?_).trans_eq (avg_const d l a 1))
        exact edgeAvg_le_of_bound hd1 fun e => hg.1 _
  have hinner : ∀ (z : X d l) (t_c : BoxInj d l r k) (τ : Equiv.Perm (Fin k)),
      avg d l a (fun σ => F_one (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ)) =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        avg d l a (fun σ => edgeAvg d l h (fun e =>
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) := fun z t_c τ => by
    simp_rw [hF_exp, avg_mul_const]
    congr 1
    rw [avg_tsum_of_bounded d l (B := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) _ (fun h σ => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (edgeAvg_le_of_bound hd1 fun e => hg.1 _))]
    apply tsum_congr; intro h; rw [avg_mul_const]
  simp_rw [hinner]
  have hswap1 : ∀ (z : X d l) (t_c : BoxInj d l r k),
      (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
        Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
          avg d l a (fun σ => edgeAvg d l h (fun e =>
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))) := fun z t_c => by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (k.factorial : ℝ)) (Real.exp (-u)), mul_assoc]
    congr 1
    rw [← Summable.tsum_finsetSum (fun τ _ => hsum_h z t_c τ), ← tsum_mul_left]
    apply tsum_congr; intro h
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (k.factorial : ℝ)), mul_assoc]
    congr 1
    have h1 : ∀ τ, avg d l a (fun σ => edgeAvg d l h (fun e =>
        g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) =
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))) := fun τ => by
      unfold edgeAvg; rw [avg_mul_const, avg_sum]
    simp_rw [h1, ← edgeAvg_sum, ← edgeAvg_smul]
    congr 1; funext e
    unfold unifK; rw [avg_mul_const, avg_sum]
  simp_rw [hswap1]
  have hsum_zt : ∀ (z : X d l) (t_c : BoxInj d l r k),
      Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) := fun z t_c =>
    Summable.of_norm_bounded (g := fun h => u ^ h / (h.factorial : ℝ))
      (Real.summable_pow_div_factorial u) fun h => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right (by positivity) (edgeAvg_le_of_bound hd1 fun e => ?_)
        refine (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun σ => ?_).trans_eq (avg_const d l a 1))
        exact (abs_unifK_le _).trans ((unifK_mono fun τ => hg.1 _).trans_eq (unifK_const k 1))
  have hswap2 : ∀ z : X d l,
      boxInjAvg d l r k (fun t_c => Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) =
      Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
        boxInjAvg d l r k (fun t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e)))))) := fun z => by
    unfold boxInjAvg
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / ((Fintype.card (BoxInj d l r k) : ℝ))) (Real.exp (-u)), mul_assoc]
    congr 1
    rw [← Summable.tsum_finsetSum (fun t_c _ => hsum_zt z t_c), ← tsum_mul_left]
    apply tsum_congr; intro h; rw [← Finset.mul_sum]; ring
  simp_rw [hswap2]
  have hsum_z : ∀ z : X d l,
      Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) *
        boxInjAvg d l r k (fun t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
          unifK k (fun τ =>
            g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))))) := fun z => by
    have h1 := summable_sum (s := (Finset.univ : Finset (BoxInj d l r k))) (fun t_c _ => hsum_zt z t_c)
    refine (h1.mul_left (1 / (Fintype.card (BoxInj d l r k) : ℝ))).congr fun h => ?_
    unfold boxInjAvg; rw [← Finset.mul_sum]; ring
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (V d l : ℝ)) (Real.exp (-u)), mul_assoc]
  congr 1
  rw [← Summable.tsum_finsetSum (fun z _ => hsum_z z), ← tsum_mul_left]
  apply tsum_congr; intro h
  unfold boxCutAvg; rw [← Finset.mul_sum]; ring

/-- Single-time expectation comparison at `t` via `avg_split_left` vs `unifK k F_K` (same `η = eta_L d l a`!). -/
private lemma avg_at_t_sub_unifK_le {d l : ℕ} (hd : 3 ≤ d) {a t M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (hat : a ≤ t) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hCp : 0 ≤ C_p) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let k := k_param d l
    let η := eta_L d l a
    let u := (d : ℝ) * (V d l : ℝ) * (t - a)
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    |avg d l t (fun σ => g (ranks d l σ)) - unifK k F_K| ≤
      (12 * C_p + 23) * (1 + u) / Real.sqrt (k : ℝ) := by
  intro k η u F_K
  set r := r_param d l
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hV_pos : 0 < V d l := V_pos d l
  have hta : 0 ≤ t - a := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
  have hsplit : avg d l t (fun σ => g (ranks d l σ)) =
      avg d l a (fun σ => avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))) := by
    have ht_eq : a + (t - a) = t := by ring
    simpa [ht_eq] using avg_split_left d l ha0 hta (fun σ => g (ranks d l σ))
  rw [hsplit]
  let F_one (σ : Equiv.Perm (X d l)) : ℝ := avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))
  have hF_bd : ∀ σ, |F_one σ| ≤ 1 := fun σ =>
    (avg_abs_le d l hta _).trans
      ((avg_mono d l (t - a) hta _ (fun _ => 1) fun _ => hg.1 _).trans_eq (avg_const d l (t - a) 1))
  have hq25 := spec.hQ25 F_one hF_bd
  let A_1 (h : ℕ) : ℝ :=
    boxCutAvg d l r k (fun z t_c => edgeAvg d l h (fun e => avg d l a (fun σ =>
      unifK k (fun τ =>
        g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l h e))))))
  have hA1_bd : ∀ h, |A_1 h| ≤ 1 := fun h => by
    dsimp only [A_1]
    refine (boxCutAvg_abs_le _).trans ((boxCutAvg_mono fun z t_c => ?_).trans_eq (boxCutAvg_const spec.hr_le spec.hkr 1))
    refine edgeAvg_le_of_bound hd1 fun e => ?_
    refine (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun σ => ?_).trans_eq (avg_const d l a 1))
    exact (abs_unifK_le _).trans ((unifK_mono fun τ => hg.1 _).trans_eq (unifK_const k 1))
  have hUK_bd : |unifK k F_K| ≤ 1 :=
    (abs_unifK_le _).trans ((unifK_mono fun π => hg.1 _).trans_eq (unifK_const k 1))
  have hEbox_eq := boxCut_one_time_poisson_eq (l := l) (r := r) (k := k) hd1 ha0 hat g hg
  have hconst_ser : unifK k F_K = Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * unifK k F_K := by
    rw [tsum_mul_right, show (∑' h : ℕ, u ^ h / (h.factorial : ℝ)) = Real.exp u by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hseries := poisson_series_diff_le hu0 (by linarith : 0 ≤ 12 * C_p + 12)
    (by exact_mod_cast spec.hk_ge16 : (16 : ℝ) ≤ (k : ℝ)) A_1 (fun _ => unifK k F_K) hA1_bd (fun _ => hUK_bd)
    (fun h hh => fixed_h_one_time_sub_unifK_le hd ha0 spec hh g hg)
  rw [hEbox_eq] at hq25
  rw [hconst_ser]
  have htri := abs_sub_le (avg d l a F_one)
    (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * A_1 h)
    (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * unifK k F_K)
  rw [abs_sub_comm (avg d l a F_one) (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * A_1 h)] at htri
  have h3le : 3 / Real.sqrt (k : ℝ) ≤ 3 * (1 + u) / Real.sqrt (k : ℝ) := by
    apply div_le_div_of_nonneg_right _ hsqrtk_pos.le; linarith
  have h12 : (12 * C_p + 12 + 8) * (1 + u) / Real.sqrt (k : ℝ) = (12 * C_p + 20) * (1 + u) / Real.sqrt (k : ℝ) := by ring
  calc |avg d l a F_one - Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * unifK k F_K|
      ≤ 3 / Real.sqrt (k : ℝ) + (12 * C_p + 12 + 8) * (1 + u) / Real.sqrt (k : ℝ) := by linarith
    _ ≤ 3 * (1 + u) / Real.sqrt (k : ℝ) + (12 * C_p + 20) * (1 + u) / Real.sqrt (k : ℝ) := by linarith only [h3le, h12]
    _ = (12 * C_p + 23) * (1 + u) / Real.sqrt (k : ℝ) := by ring

/-- Main Q31 Coupling Theorem: uniform covariance comparison between the finite-torus
interchange process `covReal d l a t g` and the finite symmetric-group split-merge process
`covK k (lam * u) η g`. -/
theorem cov_approx_covK_Q31 {d : ℕ} (hd : 3 ≤ d) :
    ∃ b_0 : ℝ, β₀_Q5 d + 1 ≤ b_0 ∧ ∀ {M : ℝ}, b_0 < M →
      ∃ C_Q31 c_lam_lo : ℝ, ∃ N_Q31 : ℕ, 0 < C_Q31 ∧ 0 < c_lam_lo ∧ c_lam_lo ≤ 1 ∧
        ∀ (l : ℕ) (a t : ℝ), N_Q31 ≤ l → b_0 ≤ a → a ≤ t → t ≤ M →
          let k := k_param d l
          let lam := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
          let η := eta_L d l a
          let u := (d : ℝ) * (V d l : ℝ) * (t - a)
          16 ≤ k ∧ c_lam_lo ≤ lam ∧ lam ≤ 1 ∧ (1 / 4 : ℝ) ≤ η ∧ η ≤ 1 ∧
          1 / Real.sqrt (k : ℝ) ≤ C_Q31 * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
          Real.sqrt (k : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d) ∧
          ∀ g : (ℕ → ℝ) → ℝ, bl g →
            |covReal d l a t g - covK k (lam * u) η g| ≤
              C_Q31 * (1 + u) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
  obtain ⟨b_0, hb_0, hall⟩ := exists_window_params_spec hd
  refine ⟨b_0, hb_0, ?_⟩
  intro M hM
  obtain ⟨C_p, c_lam_lo, N_p, hCp_pos, hclam_pos, hclam_le1, hspec⟩ := hall hM
  refine ⟨max C_p ((27 * C_p + 49) * C_p), c_lam_lo, N_p,
    lt_of_lt_of_le hCp_pos (le_max_left _ _), hclam_pos, hclam_le1, ?_⟩
  intro l a t hl ha_lo hat ht_hi k lam η u
  have spec := hspec l a hl ha_lo (hat.trans ht_hi)
  have ha0 : 0 ≤ a := by linarith [sixteen_le_β₀_Q5 d]
  have hV_pos : 0 < V d l := V_pos d l
  have hta : 0 ≤ t - a := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
  have hZV_pos : 0 < Z_fn (V d l : ℝ) := Z_fn_pos (Nat.cast_nonneg _)
  refine ⟨spec.hk_ge16, spec.hlam_lo, spec.hlam_hi, spec.heta_lo, spec.heta_hi,
    spec.hinv_sqrt_k.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hZV_pos.le _)),
    spec.hsqrt_k_le, ?_⟩
  intro g hg
  let F_K (π : Equiv.Perm (Fin k)) : ℝ := g (fun i => η * ranksK k π i)
  have h2 := two_time_expectation_diff_le hd ha0 hat spec hCp_pos.le g hg
  have ha1 := avg_at_a_sub_unifK_le hd ha0 spec g hg
  have ht1 := avg_at_t_sub_unifK_le hd ha0 hat spec hCp_pos.le g hg
  have havg_a_bd : |avg d l a (fun σ => g (ranks d l σ))| ≤ 1 :=
    (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun _ => hg.1 _).trans_eq (avg_const d l a 1))
  have hUK_bd : |unifK k F_K| ≤ 1 :=
    (abs_unifK_le _).trans ((unifK_mono fun π => hg.1 _).trans_eq (unifK_const k 1))
  have hprod_diff : |avg d l a (fun σ => g (ranks d l σ)) * avg d l t (fun σ => g (ranks d l σ)) -
      unifK k F_K * unifK k F_K| ≤
      |avg d l a (fun σ => g (ranks d l σ)) - unifK k F_K| +
      |avg d l t (fun σ => g (ranks d l σ)) - unifK k F_K| := by
    set x₁ := avg d l a (fun σ => g (ranks d l σ))
    set y₁ := avg d l t (fun σ => g (ranks d l σ))
    set z₀ := unifK k F_K
    calc |x₁ * y₁ - z₀ * z₀| = |x₁ * (y₁ - z₀) + (x₁ - z₀) * z₀| := by ring_nf
      _ ≤ |x₁ * (y₁ - z₀)| + |(x₁ - z₀) * z₀| := abs_add_le _ _
      _ = |x₁| * |y₁ - z₀| + |x₁ - z₀| * |z₀| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |y₁ - z₀| + |x₁ - z₀| * 1 := add_le_add (mul_le_mul_of_nonneg_right havg_a_bd (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hUK_bd (abs_nonneg _))
      _ = |x₁ - z₀| + |y₁ - z₀| := by ring
  have hha1_u : (3 + 3 * C_p) / Real.sqrt (k : ℝ) ≤ (3 + 3 * C_p) * (1 + u) / Real.sqrt (k : ℝ) := by
    apply div_le_div_of_nonneg_right _ hsqrtk_pos.le; nlinarith
  have hcov_diff : |covReal d l a t g - covK k (lam * u) η g| ≤
      (27 * C_p + 49) * (1 + u) / Real.sqrt (k : ℝ) := by
    unfold covReal covK
    have hsub : (avg d l a (fun σ => g (ranks d l σ) * avg d l (t - a) (fun τ => g (ranks d l (τ * σ)))) -
        avg d l a (fun σ => g (ranks d l σ)) * avg d l t (fun σ => g (ranks d l σ))) -
        (unifK k (fun π => F_K π * P_t k (lam * u) F_K π) - unifK k F_K * unifK k F_K) =
        (avg d l a (fun σ => g (ranks d l σ) * avg d l (t - a) (fun τ => g (ranks d l (τ * σ)))) -
          unifK k (fun π => F_K π * P_t k (lam * u) F_K π)) -
        (avg d l a (fun σ => g (ranks d l σ)) * avg d l t (fun σ => g (ranks d l σ)) -
          unifK k F_K * unifK k F_K) := by ring
    change |(avg d l a (fun σ => g (ranks d l σ) * avg d l (t - a) (fun τ => g (ranks d l (τ * σ)))) -
        avg d l a (fun σ => g (ranks d l σ)) * avg d l t (fun σ => g (ranks d l σ))) -
        (unifK k (fun π => F_K π * P_t k (lam * u) F_K π) - unifK k F_K * unifK k F_K)| ≤ _
    rw [hsub]
    calc |_| ≤ |avg d l a (fun σ => g (ranks d l σ) * avg d l (t - a) (fun τ => g (ranks d l (τ * σ)))) -
            unifK k (fun π => F_K π * P_t k (lam * u) F_K π)| +
          |avg d l a (fun σ => g (ranks d l σ)) * avg d l t (fun σ => g (ranks d l σ)) -
            unifK k F_K * unifK k F_K| := abs_sub _ _
      _ ≤ (12 * C_p + 23) * (1 + u) / Real.sqrt (k : ℝ) +
          ((3 + 3 * C_p) * (1 + u) / Real.sqrt (k : ℝ) +
           (12 * C_p + 23) * (1 + u) / Real.sqrt (k : ℝ)) := by linarith
      _ = (27 * C_p + 49) * (1 + u) / Real.sqrt (k : ℝ) := by ring
  calc |covReal d l a t g - covK k (lam * u) η g|
      ≤ (27 * C_p + 49) * (1 + u) * (1 / Real.sqrt (k : ℝ)) := by
        simpa [div_eq_mul_inv] using hcov_diff
    _ ≤ (27 * C_p + 49) * (1 + u) * (C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) :=
        mul_le_mul_of_nonneg_left spec.hinv_sqrt_k (by positivity)
    _ = ((27 * C_p + 49) * C_p) * (1 + u) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by ring
    _ ≤ max C_p ((27 * C_p + 49) * C_p) * (1 + u) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hZV_pos.le _)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end MainCouplingQ31

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
