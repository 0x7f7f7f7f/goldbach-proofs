import Mathlib
import Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.LayeredNetwork
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ExposureKernel
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ExposureSchur
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.DiscreteHeat
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.NashDecay
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ConfinedExit
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.SliceFlows
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.TorusBootstrap
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.DelayedTail
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ExposedJumpL1
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.OffDiagSchur
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ImprovedBootstrap

/-!
# Section 16.2 Two-Sided Delayed Smoothing & Finite-Torus Two-Point Truncation

This module combines `OffDiagSchur`, `ImprovedBootstrap`, `ExposedJumpL1`, and the pre-built
`Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing` theorem to establish the sharp finite-torus
two-point (and single-point) comparison bound at scale `err = WindowSmoothing.scale d β`.
-/

namespace TothNCO

open scoped Matrix
open Classical

noncomputable section

/-! ## Section 1: Elementary Algebraic & Lifting Helpers -/

private lemma redT_liftZ {d L : ℕ} [NeZero L] (z : Tor d L) :
    redT (L := L) (fun i : Fin d => ((z i).val : ℤ)) = z := by
  ext i; simp [redT]

private lemma dirichletT_eq_ip_sub_transpose {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (ω : SwCfg d L N hd) (v : Tor d L → ℝ) :
    dirichletT hL hd hN β q s₀ T₀ ω v =
      ipT v (v - (Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ v) := by
  unfold dirichletT
  set U := Uext hL hd hN β q s₀ T₀ ω
  have hsym : ipT v (U *ᵥ v) = ipT v (Uᵀ *ᵥ v) := by
    rw [ipT_comm, ipT_mulVec]
  unfold ipT at hsym ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ x : Tor d L, v x * (1 / 2 * (U *ᵥ v) x) = (1 / 2 : ℝ) * ∑ x : Tor d L, v x * (U *ᵥ v) x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  have h2 : ∑ x : Tor d L, v x * (1 / 2 * (Uᵀ *ᵥ v) x) = (1 / 2 : ℝ) * ∑ x : Tor d L, v x * (Uᵀ *ᵥ v) x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  linarith only [hsym, h1, h2]

private lemma sum_comp_le_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (emb : α → β) (hemb : Function.Injective emb) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a : α, f (emb a) ≤ ∑ b : β, f b := by
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hemb h)]
  exact Finset.sum_le_univ_sum_of_nonneg hf

private lemma matrix_mul_pow_comm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (n : ℕ) : M * M ^ n = M ^ n * M := by
  rw [← pow_succ', ← pow_succ]

private lemma ipT_pow_split {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (u w : Tor d L → ℝ) (n : ℕ) :
    ipT ((M ^ (2 * n)) *ᵥ u) w = ipT ((M ^ n) *ᵥ u) ((Mᵀ ^ n) *ᵥ w) := by
  rw [two_mul, pow_add, ← Matrix.mulVec_mulVec, ipT_mulVec, Matrix.transpose_pow]

private lemma Kext_transpose_pow_eq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) (k : ℕ) :
    (Kext hL hd hN β s₀ T₀ ω)ᵀ ^ k =
      (extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (2 * d * (k * N)))ᵀ := by
  rw [← Matrix.transpose_pow, Kext_pow_eq_extSegMat]

/-! ## Section 2: Unified Forward/Backward Slice-Pairing Average for `v = (Uᵀ)^n *ᵥ f` -/

set_option maxHeartbeats 1200000 in
/-- Unified averaged slice-pairing bound (both `bwd = false` and `bwd = true`) for `v ω = (Uᵀ)^n *ᵥ f`,
yielding the two coupled inequalities of Section 16.2 lines 2356–2364. -/
theorem two_sided_delayed_tail_ineqs {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β q C_A regErr_n : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hCA_all : bt.A₀_all ≤ C_A) (hCA_prop : bt.C_prop ≤ C_A)
    (hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp)
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty) (hT₀_card : T₀.card ≤ 2)
    (n : ℕ) (hn : 1 ≤ n)
    (hLA_n : 100 * ((n : ℝ) * (C_A * β) + 1) ≤ (L : ℝ))
    (hreg_nn : 0 ≤ regErr_n)
    (hReg_n : ∀ (x₀ : Fin d → ℤ) (s_l : Fin (numLayers d N)),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar
          (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) s_l ω))
          x₀ ((n : ℝ) * (C_A * β))) ≤ regErr_n)
    (hL_absorb : (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤
      Real.sqrt (β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2))) :
    let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    let U := fun ω => Uext hL bt.hd hN β q s₀ T₀ ω
    let f := fun ω => (mkKilledData hL bt.hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f
    let v := fun ω => ((U ω)ᵀ ^ n) *ᵥ f ω
    let E_val := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => dirichletT hL bt.hd hN β q s₀ T₀ ω (v ω))
    let L_val := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ipT (((U ω) ^ (2 * n)) *ᵥ etaT T₀) (f ω))
    let A_n : ℝ := (n : ℝ) * (C_A * β)
    let exit_n : ℝ := (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
    let tail_n : ℝ := β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2)
    let errBad : ℝ := exit_n + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr_n)
    0 ≤ E_val ∧ 0 ≤ L_val ∧
    E_val ≤ 2 * errBad + (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val ∧
    L_val ≤ 2 * errBad + (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
  let hd := bt.hd
  intro hβpos U f v E_val L_val A_n exit_n tail_n errBad
  let P := softPins d L N ∪ testPins s₀ T₀
  let K := fun ω => Kext hL hd hN β s₀ T₀ ω
  let A₁ : ℝ := C_A * β
  let s_n : ℝ := Real.sqrt ((n : ℝ) * β)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCA1 : 1 ≤ C_A := bt.hC_prop.trans hCA_prop
  have hA₁_prop : bt.C_prop * β ≤ A₁ := mul_le_mul_of_nonneg_right hCA_prop hβpos.le
  have hA_all : bt.A₀_all ≤ A_n := by
    have h1 : C_A ≤ A₁ := le_mul_of_one_le_right (by linarith) hβ1
    exact hCA_all.trans (h1.trans (le_mul_of_one_le_left (by positivity) hn_ge1))
  have hs_ge1 : 1 ≤ s_n := by
    unfold s_n
    have h1 : (1 : ℝ) ≤ (n : ℝ) * β := by nlinarith
    simpa using Real.sqrt_le_sqrt h1
  have hs_leA : s_n ≤ A_n := by
    have hnb : (1 : ℝ) ≤ (n : ℝ) * β := by nlinarith
    have hsq : s_n ≤ (n : ℝ) * β := by
      have h1 : s_n ^ 2 ≤ ((n : ℝ) * β) ^ 2 := by
        unfold s_n; rw [Real.sq_sqrt (by positivity)]; nlinarith
      have hsn0 : 0 ≤ s_n := Real.sqrt_nonneg _
      nlinarith
    have h2 : (n : ℝ) * β ≤ A_n := by
      dsimp only [A_n]
      calc (n : ℝ) * β = (n : ℝ) * (1 * β) := by ring
        _ ≤ (n : ℝ) * (C_A * β) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCA1 hβpos.le) hn_pos.le
    linarith
  have hp0 : 0 ≤ β ^ (-(9 : ℝ) / 10) := Real.rpow_nonneg hβpos.le _
  have herr_nn : 0 ≤ errBad := by dsimp only [errBad, exit_n]; positivity
  have htail_nn : 0 ≤ tail_n := by dsimp only [tail_n]; positivity
  have hTcard_le2 : (T₀.card : ℝ) ≤ 2 := by exact_mod_cast hT₀_card
  -- Basic bounds on `U`, `K`, `v`:
  have hU_pow_le_K : ∀ ω k a b, 0 ≤ ((U ω) ^ k) a b ∧ ((U ω) ^ k) a b ≤ ((K ω) ^ k) a b := by
    intro ω k a b
    have hKnn : ∀ m x y, 0 ≤ ((K ω) ^ m) x y := by
      intro m; induction m with
      | zero => intro x y; by_cases h : x = y <;> simp [h]
      | succ m ih =>
        intro x y; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg (fun z _ => mul_nonneg ((Kext_doubly_stoch hL hd hN hβpos s₀ T₀ ω).1 x z) (ih z y))
    rw [show (U ω) ^ k = (1 - q) ^ k • (K ω) ^ k from Uext_pow_eq_smul_Kext_pow hL hd hN β q s₀ T₀ ω k]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h1q0 : 0 ≤ (1 - q) ^ k := pow_nonneg (by linarith) k
    have h1q1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact ⟨mul_nonneg h1q0 (hKnn k a b), mul_le_of_le_one_left (hKnn k a b) h1q1⟩
  have hK_pow_row : ∀ ω k a, ∑ b : Tor d L, ((K ω) ^ k) a b = 1 := by
    intro ω k; induction k with
    | zero => intro a; simp [Matrix.one_apply]
    | succ k ih =>
      intro a; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
      calc ∑ z : Tor d L, ∑ b : Tor d L, K ω a z * ((K ω) ^ k) z b
          = ∑ z : Tor d L, K ω a z * ∑ b : Tor d L, ((K ω) ^ k) z b := by
            apply Finset.sum_congr rfl; intro z _; rw [← Finset.mul_sum]
        _ = ∑ z : Tor d L, K ω a z := by
            apply Finset.sum_congr rfl; intro z _; rw [ih z, mul_one]
        _ = 1 := (Kext_doubly_stoch hL hd hN hβpos s₀ T₀ ω).2.1 a
  have hK_pow_col : ∀ ω k b, ∑ a : Tor d L, ((K ω) ^ k) a b = 1 := by
    intro ω k; induction k with
    | zero => intro b; simp [Matrix.one_apply]
    | succ k ih =>
      intro b; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
      calc ∑ z : Tor d L, ∑ a : Tor d L, K ω a z * ((K ω) ^ k) z b
          = ∑ z : Tor d L, (∑ a : Tor d L, K ω a z) * ((K ω) ^ k) z b := by
            apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
        _ = ∑ z : Tor d L, ((K ω) ^ k) z b := by
            apply Finset.sum_congr rfl; intro z _; rw [(Kext_doubly_stoch hL hd hN hβpos s₀ T₀ ω).2.2 z, one_mul]
        _ = 1 := ih b
  have hv_bd : ∀ ω z, 0 ≤ v ω z ∧ v ω z ≤ 1 := by
    intro ω z
    have htr : ((U ω)ᵀ ^ n) = ((U ω) ^ n)ᵀ := (Matrix.transpose_pow (U ω) n).symm
    dsimp only [v]; rw [htr]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    constructor
    · exact Finset.sum_nonneg (fun u _ => mul_nonneg (hU_pow_le_K ω n u z).1
        ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds u).1)
    · calc ∑ u : Tor d L, ((U ω) ^ n) u z * f ω u
          ≤ ∑ u : Tor d L, ((K ω) ^ n) u z := by
            apply Finset.sum_le_sum; intro u _
            have hf1 := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds u
            have hUk := hU_pow_le_K ω n u z
            calc ((U ω) ^ n) u z * f ω u ≤ ((U ω) ^ n) u z * 1 := mul_le_mul_of_nonneg_left hf1.2 hUk.1
              _ = ((U ω) ^ n) u z := mul_one _
              _ ≤ ((K ω) ^ n) u z := hUk.2
        _ = 1 := hK_pow_col ω n z
  have hE_nn : 0 ≤ E_val := by
    apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
    have hco := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hD_coercive (v ω)
    have hip_nn : 0 ≤ ipT (v ω) (v ω) := Finset.sum_nonneg (fun z _ => mul_self_nonneg (v ω z))
    nlinarith only [hco, hip_nn, hq0]
  have hL_nn : 0 ≤ L_val := by
    apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
    unfold ipT; apply Finset.sum_nonneg; intro z _
    apply mul_nonneg
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (hU_pow_le_K ω (2 * n) z u).1
        (by unfold etaT; split_ifs <;> norm_num))
    · exact ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds z).1
  have hnorm_v_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (v ω)) ≤ E_val / q := by
    rw [le_div_iff₀ hq0, mul_comm, ← cfgExp_const_mul]
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    have hsq : normSqT (v ω) = ipT (v ω) (v ω) := by unfold normSqT ipT; simp_rw [sq]
    rw [hsq]; exact (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hD_coercive (v ω)
  -- Pointwise domination of `dirichletT ω (v ω)` by `ipT ((Kᵀ)^n *ᵥ etaT T₀) (v ω)` and
  -- of `ipT (U^(2n) *ᵥ etaT T₀) (f ω)` by `ipT (K^n *ᵥ etaT T₀) (v ω)`:
  have hE_le_Kt : E_val ≤ cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => ipT (((K ω)ᵀ ^ n) *ᵥ etaT T₀) (v ω)) := by
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    rw [dirichletT_eq_ip_sub_transpose]
    have hdiff : v ω - (U ω)ᵀ *ᵥ v ω = ((U ω)ᵀ ^ n) *ᵥ (f ω - (U ω)ᵀ *ᵥ f ω) := by
      dsimp only [v]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, matrix_mul_pow_comm]
    rw [hdiff, ipT_comm]
    have hrho_le : ∀ u, (f ω - (U ω)ᵀ *ᵥ f ω) u ≤ etaT T₀ u := by
      intro u
      have hUt_nn : 0 ≤ ((U ω)ᵀ *ᵥ f ω) u := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_nonneg (fun w _ => mul_nonneg (by simpa [pow_one] using (hU_pow_le_K ω 1 w u).1)
          ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds w).1)
      by_cases hu : u ∈ T₀
      · simp only [Pi.sub_apply, etaT, hu, ite_true]
        have hf1 := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_on_T u hu
        change f ω u = 1 at hf1; linarith
      · simp only [Pi.sub_apply, etaT, hu, ite_false]
        have hfo := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_off_T u hu
        change f ω u = ((U ω)ᵀ *ᵥ f ω) u at hfo; linarith
    unfold ipT; apply Finset.sum_le_sum; intro z _
    apply mul_le_mul_of_nonneg_right _ (hv_bd ω z).1
    rw [← Matrix.transpose_pow, ← Matrix.transpose_pow]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    apply Finset.sum_le_sum; intro u _
    have hUk := hU_pow_le_K ω n u z
    have heta_nn : 0 ≤ etaT T₀ u := by unfold etaT; split_ifs <;> norm_num
    calc ((U ω) ^ n) u z * (f ω - (U ω)ᵀ *ᵥ f ω) u
        ≤ ((U ω) ^ n) u z * etaT T₀ u := mul_le_mul_of_nonneg_left (hrho_le u) hUk.1
      _ ≤ ((K ω) ^ n) u z * etaT T₀ u := mul_le_mul_of_nonneg_right hUk.2 heta_nn
  have hL_le_K : L_val ≤ cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => ipT (((K ω) ^ n) *ᵥ etaT T₀) (v ω)) := by
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    rw [ipT_pow_split (U ω) (etaT T₀) (f ω) n]
    unfold ipT; apply Finset.sum_le_sum; intro z _
    apply mul_le_mul_of_nonneg_right _ (hv_bd ω z).1
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_le_sum; intro u _
    have heta_nn : 0 ≤ etaT T₀ u := by unfold etaT; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right (hU_pow_le_K ω n z u).2 heta_nn
  -- Averaged slice pairing over `M3 = N / 3` slices, parameterized by `bwd : Bool`:
  obtain ⟨k6, hk6⟩ := hN6
  set M3 : ℕ := N / 3
  have hM3_ge2 : 2 ≤ M3 := by omega
  have hM3_pos : 0 < M3 := by omega
  have hM3_posR : (0 : ℝ) < (M3 : ℝ) := Nat.cast_pos.mpr hM3_pos
  have hM3_cast : (M3 : ℝ) = (N : ℝ) / 3 := by
    have h3 : 3 * M3 = N := by omega
    have hcast : 3 * (M3 : ℝ) = (N : ℝ) := by exact_mod_cast h3
    linarith
  have havg_bound : ∀ bwd : Bool,
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT ((if bwd then (K ω)ᵀ ^ n else (K ω) ^ n) *ᵥ etaT T₀) (v ω)) ≤
      2 * errBad + (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
    intro bwd
    let target := cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT ((if bwd then (K ω)ᵀ ^ n else (K ω) ^ n) *ᵥ etaT T₀) (v ω))
    let E_raw : Fin M3 → ℝ := fun u =>
      let r_sh := M3 + u.val
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        if bwd then
          if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r_sh)) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r_sh)) ω)
              (extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) *ᵥ v ω)
          else 0
        else
          if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r_sh))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r_sh))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r_sh))) (2 * d * r_sh))ᵀ *ᵥ v ω)
          else 0)
    have hEraw_nn : ∀ u : Fin M3, 0 ≤ E_raw u := fun u =>
      cfgExp_nonneg hβpos hN hq0.le hq1.le (fun ω => by
        cases bwd
        · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl]
        · simp only [ite_true]; split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
    have hslice : ∀ u : Fin M3,
        target ≤ (T₀.card : ℝ) * errBad +
          Real.sqrt ((T₀.card : ℝ) ^ 2 * bt.fc.C_dual * s_n ^ ((2 : ℝ) - (d : ℝ)) * E_raw u) +
          bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := by
      intro u
      let r_sh := M3 + u.val
      let R_lg := n * N - r_sh
      have hr_sh_lt : r_sh < N := by omega
      have hR_ge : n * M3 ≤ R_lg := by
        have h1 : r_sh < 2 * M3 := by omega
        have h3 : 3 * M3 = N := by omega
        have h4 : 3 * (n * M3) = n * N := by rw [← h3]; ring
        have h5 : M3 ≤ n * M3 := Nat.le_mul_of_pos_left M3 (by omega)
        dsimp only [R_lg]; omega
      have hR_ge2 : 2 ≤ R_lg := by
        have : M3 ≤ n * M3 := Nat.le_mul_of_pos_left M3 (by omega)
        omega
      have hR_le : R_lg ≤ n * N := Nat.sub_le _ _
      have hScale : ((R_lg : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
          (3 : ℝ) ^ ((d : ℝ) / 2) * s_n ^ (-(d : ℝ)) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hR_cast : (n : ℝ) * ((N : ℝ) / 3) ≤ (R_lg : ℝ) := by
          rw [← hM3_cast]; exact_mod_cast hR_ge
        have hratio : (n : ℝ) * β / 3 ≤ (R_lg : ℝ) * β / (N : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hNpos]; nlinarith
        have hR_pos : (0 : ℝ) < (R_lg : ℝ) := Nat.cast_pos.mpr (by omega)
        have hneg : -(d : ℝ) / 2 < 0 := by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; linarith
        have h1 : ((R_lg : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
            ((n : ℝ) * β / 3) ^ (-(d : ℝ) / 2) :=
          (Real.rpow_le_rpow_iff_of_neg (div_pos (mul_pos hR_pos hβpos) hNpos)
            (div_pos (mul_pos hn_pos hβpos) (by norm_num)) hneg).mpr hratio
        have h2 : ((n : ℝ) * β / 3) ^ (-(d : ℝ) / 2) =
            (3 : ℝ) ^ ((d : ℝ) / 2) * s_n ^ (-(d : ℝ)) := by
          unfold s_n
          rw [Real.div_rpow (mul_nonneg hn_pos.le hβpos.le) (by norm_num : (0 : ℝ) ≤ 3), neg_div,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm,
            Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hn_pos.le hβpos.le)]
          congr 2; ring
        linarith
      cases bwd with
      | false =>
        let s_mid := cycLayer s₀ (2 * d * R_lg)
        let s_blk := cycLayer s₀ (2 * d * (N - 1 - r_sh))
        have hs_mid_eq : s_mid = cycLayer s₀ (2 * d * (N - r_sh)) := by
          dsimp only [s_mid]
          have hsplit : 2 * d * R_lg = (n - 1) * numLayers d N + 2 * d * (N - r_sh) := by
            unfold numLayers
            have : R_lg = (n - 1) * N + (N - r_sh) := by
              have : n * N = (n - 1) * N + N := by
                cases n with
                | zero => omega
                | succ m => simp [Nat.add_mul]
              omega
            rw [this]; ring
          rw [hsplit, ← cycLayer_add_val, cycLayer_mul_numLayers]
        let Y_raw : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
          (extSegMat hL hd hN β P ω s_mid (2 * d * r_sh))ᵀ *ᵥ v ω
        have hY_bd : ∀ ω z, |Y_raw ω z| ≤ 1 := by
          intro ω z; simp only [Y_raw, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          calc |∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) w z * v ω w|
              ≤ ∑ w : Tor d L, |extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) w z * v ω w| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) w z := by
                apply Finset.sum_le_sum; intro w _
                have hds := (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * r_sh)).1 w z
                rw [abs_mul, abs_of_nonneg hds, abs_of_nonneg (hv_bd ω w).1]
                exact mul_le_of_le_one_right hds (hv_bd ω w).2
            _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * r_sh)).2.2 z
        have hY_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) ≤ E_val / q :=
          (cfgExp_mono hβpos hN hq0.le hq1.le
            (fun ω => extSegMat_transpose_normSq_le hL hd hN hβpos P ω s_mid (2 * d * r_sh) (v ω))).trans hnorm_v_le
        have hBlkEq : ∀ ω, JumpFreeRound hL hd hN P ω s_blk →
            blockedAtLayer hL hd hN P s_blk ω = blockedAtLayer hL hd hN P s_mid ω := by
          intro ω hjf
          have hstep := blockedAtLayer_const_of_jumpFreeRound hL hd hN s₀ T₀ ω s_blk hjf (2 * d) le_rfl
          have hcyc : cycLayer s_blk (2 * d) = s_mid := by
            rw [hs_mid_eq]; dsimp only [s_blk]; rw [cycLayer_add_val]; congr 1
            have : N - 1 - r_sh + 1 = N - r_sh := by omega
            calc 2 * d * (N - 1 - r_sh) + 2 * d = 2 * d * (N - 1 - r_sh + 1) := by ring
              _ = 2 * d * (N - r_sh) := by rw [this]
          rw [hcyc] at hstep; exact hstep.symm
        have hpair := cfgExp_slice_pairing_improved bt hL hN hβpos hq0.le hq1.le hN_big hA_all
          hs_ge1 hs_leA hLA_n hp0 hp_le hBoot_all s₀ T₀ T₀ false s₀ s_blk hR_ge2 hScale hBlkEq
          (fun ω z hz => testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hz)
          hReg_n
          (exitBound := exit_n)
          (fun x₀ => by simpa [A_n, A₁, exit_n] using (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P x₀ hA₁_prop s₀ n hR_le).1)
          Y_raw hY_bd
        simp only [Bool.false_eq_true, ite_false] at hpair
        have htarget_eq : target = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ipT (extSegMat hL hd hN β P ω s₀ (2 * d * R_lg) *ᵥ etaT T₀) (Y_raw ω)) := by
          dsimp only [target, Y_raw, K]; simp only [Bool.false_eq_true, ite_false]
          unfold cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
          dsimp only
          rw [Kext_pow_eq_extSegMat]
          have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (n * N)) =
              extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) *
                extSegMat hL hd hN β P ω s₀ (2 * d * R_lg) := by
            rw [extSegMat_add]; congr 1
            have : R_lg + r_sh = n * N := by omega
            calc 2 * d * (n * N) = 2 * d * (R_lg + r_sh) := by rw [this]
              _ = 2 * d * R_lg + 2 * d * r_sh := by ring
          rw [hseg, ipT_mul_mulVec_l]
        have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            if JumpFreeRound hL hd hN P ω s_blk then
              dirAll (blockedAtLayer hL hd hN P s_blk ω) (Y_raw ω)
            else 0) = E_raw u := by
          dsimp only [E_raw, Y_raw, s_blk, r_sh]; rw [hs_mid_eq]; simp only [Bool.false_eq_true, ite_false]; rfl
        rw [htarget_eq]; rw [hE_eq] at hpair
        have hterm3 : bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω))) ≤
            bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_norm)
            (mul_nonneg (mul_nonneg bt.fc.hC_dual.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
        linarith only [hpair, hterm3]
      | true =>
        let s_mid := cycLayer s₀ (2 * d * r_sh)
        let Y_raw : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
          extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) *ᵥ v ω
        have hY_bd : ∀ ω z, |Y_raw ω z| ≤ 1 := by
          intro ω z; simp only [Y_raw, Matrix.mulVec, dotProduct]
          calc |∑ w : Tor d L, extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) z w * v ω w|
              ≤ ∑ w : Tor d L, |extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) z w * v ω w| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ w : Tor d L, extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) z w := by
                apply Finset.sum_le_sum; intro w _
                have hds := (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * r_sh)).1 z w
                rw [abs_mul, abs_of_nonneg hds, abs_of_nonneg (hv_bd ω w).1]
                exact mul_le_of_le_one_right hds (hv_bd ω w).2
            _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * r_sh)).2.1 z
        have hY_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) ≤ E_val / q :=
          (cfgExp_mono hβpos hN hq0.le hq1.le
            (fun ω => extSegMat_normSq_le hL hd hN hβpos P ω s₀ (2 * d * r_sh) (v ω))).trans hnorm_v_le
        have hcyc_end : cycLayer s_mid (2 * d * R_lg) = s₀ := by
          dsimp only [s_mid]; rw [cycLayer_add_val]
          have hsum : 2 * d * r_sh + 2 * d * R_lg = n * numLayers d N := by
            unfold numLayers
            have : r_sh + R_lg = n * N := by omega
            calc 2 * d * r_sh + 2 * d * R_lg = 2 * d * (r_sh + R_lg) := by ring
              _ = 2 * d * (n * N) := by rw [this]
              _ = n * (2 * d * N) := by ring
          rw [hsum, cycLayer_mul_numLayers]
        have hpair := cfgExp_slice_pairing_improved bt hL hN hβpos hq0.le hq1.le hN_big hA_all
          hs_ge1 hs_leA hLA_n hp0 hp_le hBoot_all s₀ T₀ T₀ true s_mid s_mid hR_ge2 hScale
          (fun _ _ => rfl)
          (fun ω z hz => by simp only [ite_true, hcyc_end]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hz)
          hReg_n
          (exitBound := exit_n)
          (fun x₀ => by simpa [A_n, A₁, exit_n] using (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P x₀ hA₁_prop s_mid n hR_le).2)
          Y_raw hY_bd
        simp only [ite_true] at hpair
        have htarget_eq : target = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ipT ((extSegMat hL hd hN β P ω s_mid (2 * d * R_lg))ᵀ *ᵥ etaT T₀) (Y_raw ω)) := by
          dsimp only [target, Y_raw, K]; simp only [ite_true]
          unfold cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
          dsimp only
          rw [Kext_transpose_pow_eq]
          have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (n * N)) =
              extSegMat hL hd hN β P ω s_mid (2 * d * R_lg) *
                extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) := by
            rw [extSegMat_add]; congr 1
            have : r_sh + R_lg = n * N := by omega
            calc 2 * d * (n * N) = 2 * d * (r_sh + R_lg) := by rw [this]
              _ = 2 * d * r_sh + 2 * d * R_lg := by ring
          rw [hseg, Matrix.transpose_mul, ipT_mul_mulVec_l, Matrix.transpose_transpose]
        have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            if JumpFreeRound hL hd hN P ω s_mid then
              dirAll (blockedAtLayer hL hd hN P s_mid ω) (Y_raw ω)
            else 0) = E_raw u := by
          dsimp only [E_raw, Y_raw, s_mid, r_sh]; simp only [ite_true]
        rw [htarget_eq]; rw [hE_eq] at hpair
        have hterm3 : bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω))) ≤
            bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_norm)
            (mul_nonneg (mul_nonneg bt.fc.hC_dual.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
        linarith only [hpair, hterm3]
    -- Bound `(β / N) * ∑ u, E_raw u ≤ 4 * E_val`:
    have hsum_E : (β / (N : ℝ)) * ∑ u : Fin M3, E_raw u ≤ 4 * E_val := by
      let emb : Fin M3 → Fin N := fun u => ⟨M3 + u.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h => by
        have := congrArg Fin.val h; dsimp only [emb] at this; exact Fin.ext (by omega)
      have hpt : ∀ ω : SwCfg d L N hd,
          (β / (N : ℝ)) * ∑ u : Fin M3,
            (if bwd then
              if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (M3 + u.val))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (M3 + u.val))) ω)
                  (extSegMat hL hd hN β P ω s₀ (2 * d * (M3 + u.val)) *ᵥ v ω)
              else 0
            else
              if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) ω)
                  ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ v ω)
              else 0) ≤ 4 * dirichletT hL hd hN β q s₀ T₀ ω (v ω) := by
        intro ω
        cases bwd with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine le_trans ?_ (sum_jumpFree_dirAll_bwd_le_dirichletT hL hd hN hβpos hq0.le hq1.le hN_big s₀ T₀ ω (v ω))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_comp_le_univ emb hemb_inj (fun r : Fin N =>
            if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
              dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
                ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ v ω)
            else 0) (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
        | true =>
          simp only [ite_true]
          refine le_trans ?_ (sum_jumpFree_dirAll_fwd_le_dirichletT hL hd hN hβpos hq0.le hq1.le hN_big s₀ T₀ ω (v ω))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_comp_le_univ emb hemb_inj (fun r : Fin N =>
            if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
              dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
                (extSegMat hL hd hN β P ω s₀ (2 * d * r.val) *ᵥ v ω)
            else 0) (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
      have hExp := cfgExp_mono hβpos hN hq0.le hq1.le hpt
      rw [cfgExp_const_mul, cfgExp_const_mul, cfgExp_sum_fin] at hExp
      exact hExp
    have havg_E : (∑ u : Fin M3, E_raw u) / (M3 : ℝ) ≤ 12 * E_val / β := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [hM3_cast, div_div_eq_mul_div, div_le_div_iff₀ hNpos hβpos]
      have hmul := (mul_le_mul_iff_right₀ hNpos).mpr hsum_E
      have h1 : (β / (N : ℝ)) * (∑ u : Fin M3, E_raw u) * (N : ℝ) = β * ∑ u : Fin M3, E_raw u := by
        field_simp
      nlinarith only [hmul, h1]
    let a_c : ℝ := (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * s_n ^ ((2 : ℝ) - (d : ℝ))
    have ha_nn : 0 ≤ a_c := by
      have := bt.fc.hC_dual; dsimp only [a_c]; exact mul_nonneg (mul_nonneg (sq_nonneg _) this.le)
        (Real.rpow_nonneg (by linarith only [hs_ge1]) _)
    have havg_sqrt : (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) ≤
        Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
      have hcs : (∑ u : Fin M3, (1 : ℝ) * Real.sqrt (a_c * E_raw u)) ^ 2 ≤
          (∑ _u : Fin M3, (1 : ℝ) ^ 2) * ∑ u : Fin M3, (Real.sqrt (a_c * E_raw u)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hsq_eq : ∑ u : Fin M3, (Real.sqrt (a_c * E_raw u)) ^ 2 = a_c * ∑ u : Fin M3, E_raw u := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        exact Real.sq_sqrt (mul_nonneg ha_nn (hEraw_nn u))
      rw [hsq_eq] at hcs
      have hdiv_sq : ((∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ)) ^ 2 ≤
          a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hM3_posR)]
        have h1 : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) * (M3 : ℝ) ^ 2 =
            (M3 : ℝ) * (a_c * ∑ u : Fin M3, E_raw u) := by field_simp
        linarith only [hcs, h1]
      have hsn_div : s_n ^ ((2 : ℝ) - (d : ℝ)) / β = tail_n := by
        dsimp only [s_n, tail_n]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hn_pos.le hβpos.le),
          Real.mul_rpow hn_pos.le hβpos.le,
          show (1 / 2 : ℝ) * (2 - (d : ℝ)) = 1 - (d : ℝ) / 2 by ring,
          mul_div_assoc, div_eq_mul_inv (β ^ _), ← Real.rpow_neg_one β,
          ← Real.rpow_add hβpos, mul_comm]
        congr 2; ring
      have hprod_le : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) ≤
          (Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val) ^ 2 := by
        have h1 : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) ≤ a_c * (12 * E_val / β) :=
          mul_le_mul_of_nonneg_left havg_E ha_nn
        have hcard_sq : (T₀.card : ℝ) ^ 2 ≤ 4 := by
          nlinarith only [hTcard_le2, Nat.cast_nonneg (α := ℝ) T₀.card]
        have h2 : a_c * (12 * E_val / β) = 12 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * tail_n * E_val := by
          dsimp only [a_c]; rw [← hsn_div]; ring
        have h3 : (Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val) ^ 2 =
            48 * bt.fc.C_dual * tail_n * E_val := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by have := bt.fc.hC_dual; positivity),
            Real.sq_sqrt htail_nn, Real.sq_sqrt hE_nn]
        rw [h3]
        have h4 : 12 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * tail_n * E_val ≤
            48 * bt.fc.C_dual * tail_n * E_val := by
          have hnn : 0 ≤ bt.fc.C_dual * tail_n * E_val :=
            mul_nonneg (mul_nonneg bt.fc.hC_dual.le htail_nn) hE_nn
          nlinarith only [hcard_sq, hnn]
        linarith only [h1, h2, h4]
      have hLHS_nn : 0 ≤ (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun u _ => Real.sqrt_nonneg _)) hM3_posR.le
      have hRHS_nn : 0 ≤ Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by positivity
      have hsq_le := hdiv_sq.trans hprod_le
      nlinarith only [hsq_le, hLHS_nn, hRHS_nn]
    have hsum_slice := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M3))) (fun u _ => hslice u)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_slice
    have hdiv := div_le_div_of_nonneg_right hsum_slice hM3_posR.le
    have hdiv_lhs : (M3 : ℝ) * target / (M3 : ℝ) = target := mul_div_cancel_left₀ target hM3_posR.ne'
    have hdiv_rhs : ((M3 : ℝ) * ((T₀.card : ℝ) * errBad) +
        ∑ u : Fin M3, Real.sqrt (a_c * E_raw u) +
        (M3 : ℝ) * (bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q))) /
        (M3 : ℝ) =
        (T₀.card : ℝ) * errBad + (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) +
        bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := by
      have hne := hM3_posR.ne'; field_simp
    rw [hdiv_lhs, hdiv_rhs] at hdiv
    have hT_err : (T₀.card : ℝ) * errBad ≤ 2 * errBad := mul_le_mul_of_nonneg_right hTcard_le2 herr_nn
    have hL_term : bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) ≤
        2 * bt.fc.C_dual * Real.sqrt tail_n * Real.sqrt E_val := by
      rw [Real.sqrt_div hE_nn]
      calc bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt E_val / Real.sqrt q)
          = (bt.fc.C_dual * (T₀.card : ℝ)) * ((L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) * Real.sqrt E_val := by ring
        _ ≤ (bt.fc.C_dual * 2) * Real.sqrt tail_n * Real.sqrt E_val := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hTcard_le2 bt.fc.hC_dual.le)
              hL_absorb (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) (Real.sqrt_nonneg _))
              (mul_nonneg bt.fc.hC_dual.le (by norm_num))
        _ = 2 * bt.fc.C_dual * Real.sqrt tail_n * Real.sqrt E_val := by ring
    linarith only [hdiv, hT_err, havg_sqrt, hL_term]
  refine ⟨hE_nn, hL_nn, ?_, ?_⟩
  · exact hE_le_Kt.trans (by simpa using havg_bound true)
  · exact hL_le_K.trans (by simpa using havg_bound false)

/-! ## Section 3: Sharp Off-Diagonal Pointwise & Midpoint Comparison Bounds -/

/-- Pointwise upper bound on `((K ω)^k) (redT b₀) a` for any `k ≥ 1`, `a : Tor d L`, and
`b₀ : Fin d → ℤ` with `redT b₀ ∈ T₀`, keeping the sharp `(k * β)^(-d/2)` decay! -/
lemma Kext_pow_pt_bound {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β C_A : ℝ} (hβ1 : 1 ≤ β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hCA_all : bt.A₀_all ≤ C_A) (hCA_prop : bt.C_prop ≤ C_A)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (k : ℕ) (hk1 : 1 ≤ k)
    (hLA_k : 100 * ((k : ℝ) * (C_A * β) + 1) ≤ (L : ℝ))
    (a : Tor d L) (b₀ : Fin d → ℤ) (hb₀ : redT (L := L) b₀ ∈ T₀) (ω : SwCfg d L N bt.hd) :
    let hd := bt.hd
    let P := softPins d L N ∪ testPins s₀ T₀
    let A_k : ℝ := (k : ℝ) * (C_A * β)
    let R : ℕ := k * (N / 2)
    let s_mid := cycLayer s₀ (2 * d * R)
    ((Kext hL hd hN β s₀ T₀ ω) ^ k) (redT b₀) a ≤
      bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((k : ℝ) * β) ^ (-(d : ℝ) / 2) +
        exitMassBwd hL hd hN β P ω b₀ A_k s_mid (2 * d * R) (redT b₀) +
        (if ¬ nashGood hL hd hN P b₀ A_k bt.M_nash s_mid R ω then (1 : ℝ) else 0) := by
  let hd := bt.hd
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  intro hd' P A_k R s_mid
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hCA1 : 1 ≤ C_A := bt.hC_prop.trans hCA_prop
  have hA_nash : bt.A₀_nash ≤ A_k := by
    have h1 : bt.A₀_nash ≤ C_A := (le_max_left _ _).trans hCA_all
    have h2 : C_A ≤ C_A * β := le_mul_of_one_le_right (by linarith) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) hk_ge1))
  have hA_nn : 0 ≤ A_k := by dsimp only [A_k]; positivity
  have hR_lift_ge : A_k + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have hL4 : (L : ℝ) / 4 - 1 ≤ ((L / 4 : ℕ) : ℝ) := by
      have : 4 * (L / 4) + 3 ≥ L := by omega
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) + 3 ≥ (L : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  have hR_lift_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL4 : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  obtain ⟨k6, hk6⟩ := hN6
  have h2R : 2 * R = k * N := by
    dsimp only [R]; have : 2 * (N / 2) = N := by omega
    calc 2 * (k * (N / 2)) = k * (2 * (N / 2)) := by ring
      _ = k * N := by rw [this]
  have hR_ge2 : 2 ≤ R := by
    have hN2 : 3 ≤ N / 2 := by omega
    have : 3 ≤ k * (N / 2) := by nlinarith
    omega
  have h2dR_pos : 0 < 2 * d * R := by positivity
  have hcyc_mid : cycLayer s_mid (2 * d * R) = s₀ := by
    dsimp only [s_mid]; rw [cycLayer_add_val]
    have hmul : 2 * d * R + 2 * d * R = k * numLayers d N := by
      unfold numLayers
      calc 2 * d * R + 2 * d * R = 2 * d * (2 * R) := by ring
        _ = 2 * d * (k * N) := by rw [h2R]
        _ = k * (2 * d * N) := by ring
    rw [hmul, cycLayer_mul_numLayers]
  have hScale_R : ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * ((k : ℝ) * β) ^ (-(d : ℝ) / 2) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hR_cast : (R : ℝ) = (k : ℝ) * (N : ℝ) / 2 := by
      have hcast : 2 * (R : ℝ) = (k : ℝ) * (N : ℝ) := by exact_mod_cast h2R
      linarith
    have heq : (R : ℝ) * β / (N : ℝ) = ((k : ℝ) * β) / 2 := by
      rw [hR_cast]; field_simp
    rw [heq, Real.div_rpow (mul_nonneg hk_pos.le hβpos.le) (by norm_num : (0 : ℝ) ≤ 2), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  set b : Tor d L := redT b₀
  let u_ext : Tor d L → ℝ := extSegMat hL hd hN β P ω s₀ (2 * d * R) *ᵥ etaT ({a} : Finset (Tor d L))
  let v_ext : Tor d L → ℝ := (extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT ({b} : Finset (Tor d L))
  have hK_split : ((Kext hL hd hN β s₀ T₀ ω) ^ k) b a = ipT u_ext v_ext := by
    rw [Kext_pow_eq_extSegMat]
    have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (k * N)) =
        extSegMat hL hd hN β P ω s_mid (2 * d * R) * extSegMat hL hd hN β P ω s₀ (2 * d * R) := by
      have hlen : 2 * d * (k * N) = 2 * d * R + 2 * d * R := by
        calc 2 * d * (k * N) = 2 * d * (2 * R) := by rw [h2R]
          _ = 2 * d * R + 2 * d * R := by ring
      rw [hlen, extSegMat_add]
    calc extSegMat hL hd hN β P ω s₀ (2 * d * (k * N)) b a
        = (extSegMat hL hd hN β P ω s₀ (2 * d * (k * N)) *ᵥ etaT ({a} : Finset (Tor d L))) b := by
          rw [mulVec_eta_singleton]
      _ = ipT (extSegMat hL hd hN β P ω s₀ (2 * d * (k * N)) *ᵥ etaT ({a} : Finset (Tor d L)))
            (etaT ({b} : Finset (Tor d L))) := by
          rw [ipT_eta_singleton_right]
      _ = ipT u_ext v_ext := by rw [hseg, ipT_mul_mulVec_l]
  have hu_nn : ∀ z, 0 ≤ u_ext z := fun z => by
    dsimp only [u_ext]; rw [mulVec_eta_singleton]
    exact (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).1 z a
  have hu_sum : ∑ z : Tor d L, u_ext z = 1 := by
    dsimp only [u_ext]; simp_rw [mulVec_eta_singleton]
    exact (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).2.2 a
  have hu_le1 : ∀ z, u_ext z ≤ 1 := fun z => by
    have h1 := Finset.single_le_sum (fun w _ => hu_nn w) (Finset.mem_univ z)
    rwa [hu_sum] at h1
  let v_box : Tor d L → ℝ := fun z => (extSegBox hL hd hN β P ω b₀ A_k s_mid (2 * d * R))ᵀ z b
  let v_out : Tor d L → ℝ := fun z => v_ext z - v_box z
  have hv_box_nn : ∀ z, 0 ≤ v_box z := fun z =>
    extSegBox_nonneg hL hd hN hβpos P ω b₀ A_k s_mid (2 * d * R) b z
  have hv_out_nn : ∀ z, 0 ≤ v_out z := fun z => by
    dsimp only [v_out, v_ext, v_box]; rw [mulVec_eta_singleton, Matrix.transpose_apply, Matrix.transpose_apply]
    linarith only [extSegBox_le_extSegMat hL hd hN hβpos P ω b₀ A_k s_mid (2 * d * R) b z]
  have hv_out_sum : ∑ z : Tor d L, v_out z = exitMassBwd hL hd hN β P ω b₀ A_k s_mid (2 * d * R) b := by
    dsimp only [v_out, v_ext, v_box, exitMassBwd]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ z : Tor d L, ((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT ({b} : Finset (Tor d L))) z = 1 := by
      simp_rw [mulVec_eta_singleton, Matrix.transpose_apply]
      exact (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).2.1 b
    have h2 : ∑ z : Tor d L, (extSegBox hL hd hN β P ω b₀ A_k s_mid (2 * d * R))ᵀ z b =
        ∑ z ∈ boxT b₀ A_k, (extSegBox hL hd hN β P ω b₀ A_k s_mid (2 * d * R))ᵀ z b := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro z _ hz
      exact extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω b₀ A_k s_mid h2dR_pos hz (y := b)
    rw [h1, h2]
  have hb_mem : b ∈ boxT b₀ A_k := by
    simp [b, boxT, rhoT_self, hA_nn]
  rw [hK_split]
  have hsplit_ip : ipT u_ext v_ext ≤ ∑ z : Tor d L, u_ext z * v_box z +
      exitMassBwd hL hd hN β P ω b₀ A_k s_mid (2 * d * R) b := by
    rw [← hv_out_sum]; unfold ipT
    calc ∑ z : Tor d L, u_ext z * v_ext z
        = ∑ z : Tor d L, u_ext z * v_box z + ∑ z : Tor d L, u_ext z * v_out z := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _; dsimp only [v_out]; ring
      _ ≤ ∑ z : Tor d L, u_ext z * v_box z + ∑ z : Tor d L, v_out z := by
          exact add_le_add le_rfl (Finset.sum_le_sum (fun z _ => mul_le_of_le_one_left (hv_out_nn z) (hu_le1 z)))
  refine hsplit_ip.trans ?_
  by_cases hng : nashGood hL hd hN P b₀ A_k bt.M_nash s_mid R ω
  · simp only [hng, not_true_eq_false, ite_false, add_zero]
    have hvbox_le : ∀ z, v_box z ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((k : ℝ) * β) ^ (-(d : ℝ) / 2) := by
      intro z
      by_cases hz : z ∈ boxT b₀ A_k
      · by_cases hzb : z ∈ blockedAtLayer hL hd hN P s_mid ω
        · have hb_nb : ∀ w ∈ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω,
              etaT ({b} : Finset (Tor d L)) w = 0 := by
            intro w hw; rw [hcyc_mid] at hw
            unfold etaT; split_ifs with hwb
            · exfalso; rw [Finset.mem_singleton] at hwb; subst hwb
              exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hb₀ hw
            · rfl
          have hvb0 := extSegBox_transpose_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω b₀ A_k s_mid
            (2 * d * R) (etaT ({b} : Finset (Tor d L))) hb_nb z hzb
          rw [mulVec_eta_singleton] at hvb0
          change v_box z = 0 at hvb0; rw [hvb0]; have := bt.hC_pt; positivity
        · have hb_nb : b ∉ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω := by
            rw [hcyc_mid]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hb₀
          have h1 := bt.hNash hL hN hβpos hN_big s₀ T₀ ω b₀ hA_nash hR_lift_ge hR_lift_lt
            s_mid hR_ge2 hng z hz b hb_mem hzb hb_nb
          rw [hScale_R] at h1
          exact h1.trans (le_of_eq (by ring))
      · have hvb0 := extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω b₀ A_k s_mid h2dR_pos hz (y := b)
        change v_box z = 0 at hvb0; rw [hvb0]; have := bt.hC_pt; positivity
    have hsum_box : ∑ z : Tor d L, u_ext z * v_box z ≤
        bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((k : ℝ) * β) ^ (-(d : ℝ) / 2) := by
      calc ∑ z : Tor d L, u_ext z * v_box z
          ≤ ∑ z : Tor d L, u_ext z * (bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((k : ℝ) * β) ^ (-(d : ℝ) / 2)) :=
            Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hvbox_le z) (hu_nn z))
        _ = (∑ z : Tor d L, u_ext z) * _ := (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [hu_sum, one_mul]
    linarith only [hsum_box]
  · simp only [hng, not_false_eq_true, ite_true]
    have hbox_le1 : ∑ z : Tor d L, u_ext z * v_box z ≤ 1 := by
      calc ∑ z : Tor d L, u_ext z * v_box z
          ≤ ∑ z : Tor d L, v_box z := Finset.sum_le_sum (fun z _ => mul_le_of_le_one_left (hv_box_nn z) (hu_le1 z))
        _ ≤ 1 := extSegBox_row_sum_le hL hd hN hβpos P ω b₀ A_k s_mid (2 * d * R) b
    have hnn : 0 ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((k : ℝ) * β) ^ (-(d : ℝ) / 2) := by
      have := bt.hC_pt; positivity
    linarith only [hbox_le1, hnn]

/-- Sharp off-diagonal midpoint-splitting comparison for any `j ≥ 1` and any `x₀, y₀ : Fin d → ℤ`
with `redT x₀ ∈ T₀`, `redT y₀ ∈ T₀`. -/
theorem cfgExp_Kext_pow_sub_rwPeriodMat_offdiag_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β q C₁ A₀_rw C_rw C_A regErr_j : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hC₁ : 0 < C₁) (hA0rw : 1 ≤ A₀_rw) (hCrw : 0 < C_rw)
    (hCA_all : bt.A₀_all ≤ C_A) (hCA_rw : A₀_rw ≤ C_A) (hCA_prop : bt.C_prop ≤ C_A)
    (hRwNash : ∀ (ω : SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A : ℝ}, A₀_rw ≤ A →
      ∀ {R_lift : ℕ}, A + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
      ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, 2 ≤ R →
      ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
        extSegBox hL bt.hd hN β Finset.univ ω x₀ A s_start (2 * d * R) y x ≤
          C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2))
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL bt.hd hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (T₀ : Finset (Tor d L)) (j : ℕ) (hj1 : 1 ≤ j)
    (hLA_j : 100 * ((j : ℝ) * (C_A * β) + 1) ≤ (L : ℝ))
    (hReg_j : ∀ (x₀ : Fin d → ℤ) (s_l : Fin (numLayers d N)),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar
          (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN
            (softPins d L N ∪ testPins ⟨0, numLayers_pos bt.hd hN⟩ T₀) s_l ω))
          x₀ ((j : ℝ) * (C_A * β))) ≤ regErr_j)
    (x₀ y₀ : Fin d → ℤ) (_hx₀ : redT (L := L) x₀ ∈ T₀) (hy₀ : redT (L := L) y₀ ∈ T₀) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
    let A_j : ℝ := (j : ℝ) * (C_A * β)
    let exit_j : ℝ := (j : ℝ) * ((2 * Nat.floor A_j + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
    cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      |((Kext hL bt.hd hN β s₀ T₀ ω) ^ j) (redT y₀) (redT x₀) -
       ((rwPeriodMat (L := L) bt.hd hN β) ^ j) (redT y₀) (redT x₀)|) ≤
    12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2) *
      (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2)) +
      2 * exit_j +
      10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr_j) := by
  let hd := bt.hd
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  intro s₀ A_j exit_j
  let P := softPins d L N ∪ testPins s₀ T₀
  set x : Tor d L := redT x₀
  set y : Tor d L := redT y₀
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hCA1 : 1 ≤ C_A := bt.hC_prop.trans hCA_prop
  have hA₁_prop : bt.C_prop * β ≤ C_A * β := mul_le_mul_of_nonneg_right hCA_prop hβpos.le
  have hA_nash : bt.A₀_nash ≤ A_j := by
    have h1 : bt.A₀_nash ≤ C_A := (le_max_left _ _).trans hCA_all
    have h2 : C_A ≤ C_A * β := le_mul_of_one_le_right (by linarith) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) hj_ge1))
  have hA_rw : A₀_rw ≤ A_j := by
    have h2 : C_A ≤ C_A * β := le_mul_of_one_le_right (by linarith) hβ1
    exact hCA_rw.trans (h2.trans (le_mul_of_one_le_left (by positivity) hj_ge1))
  have hA_nn : 0 ≤ A_j := by dsimp only [A_j]; positivity
  have hR_lift_ge : A_j + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have hL4 : (L : ℝ) / 4 - 1 ≤ ((L / 4 : ℕ) : ℝ) := by
      have : 4 * (L / 4) + 3 ≥ L := by omega
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) + 3 ≥ (L : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  have hR_lift_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL4 : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  obtain ⟨k6, hk6⟩ := hN6
  let R : ℕ := j * (N / 2)
  have h2R : 2 * R = j * N := by
    dsimp only [R]; have : 2 * (N / 2) = N := by omega
    calc 2 * (j * (N / 2)) = j * (2 * (N / 2)) := by ring
      _ = j * N := by rw [this]
  have hR_ge2 : 2 ≤ R := by
    have hN2 : 3 ≤ N / 2 := by omega
    have : 3 ≤ j * (N / 2) := by nlinarith
    omega
  have hR_le : R ≤ j * N := by omega
  have h2dR_pos : 0 < 2 * d * R := by positivity
  let s_mid := cycLayer s₀ (2 * d * R)
  have hcyc_mid : cycLayer s_mid (2 * d * R) = s₀ := by
    dsimp only [s_mid]; rw [cycLayer_add_val]
    have hmul : 2 * d * R + 2 * d * R = j * numLayers d N := by
      unfold numLayers
      calc 2 * d * R + 2 * d * R = 2 * d * (2 * R) := by ring
        _ = 2 * d * (j * N) := by rw [h2R]
        _ = j * (2 * d * N) := by ring
    rw [hmul, cycLayer_mul_numLayers]
  have hScale_R : ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hR_cast : (R : ℝ) = (j : ℝ) * (N : ℝ) / 2 := by
      have hcast : 2 * (R : ℝ) = (j : ℝ) * (N : ℝ) := by exact_mod_cast h2R
      linarith
    have heq : (R : ℝ) * β / (N : ℝ) = ((j : ℝ) * β) / 2 := by rw [hR_cast]; field_simp
    rw [heq, Real.div_rpow (mul_nonneg hj_pos.le hβpos.le) (by norm_num : (0 : ℝ) ≤ 2), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  -- Deterministic RW objects centered at `x₀`:
  let ω₀ : SwCfg d L N hd := fun _ => false
  let u_rw : Tor d L → ℝ := rwSegMat hd β s₀ (2 * d * R) *ᵥ etaT ({x} : Finset (Tor d L))
  let v_rw : Tor d L → ℝ := (rwSegMat hd β s_mid (2 * d * R))ᵀ *ᵥ etaT ({y} : Finset (Tor d L))
  let u_box : Tor d L → ℝ := fun z => extSegBox hL hd hN β Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) z x
  let u_out : Tor d L → ℝ := fun z => u_rw z - u_box z
  have hx_mem : x ∈ boxT x₀ A_j := by simp [x, boxT, rhoT_self, hA_nn]
  have hy_mem : y ∈ boxT y₀ A_j := by simp [y, boxT, rhoT_self, hA_nn]
  have hu_box_le : ∀ z : Tor d L, u_box z ≤ C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
    intro z
    by_cases hz : z ∈ boxT x₀ A_j
    · have h1 := hRwNash ω₀ x₀ hA_rw hR_lift_ge hR_lift_lt s₀ hR_ge2 x hx_mem z hz
      rw [hScale_R] at h1; exact h1.trans (le_of_eq (by ring))
    · have h0 := extSegBox_zero_of_not_mem_boxT_left hL hd hN β Finset.univ ω₀ x₀ A_j s₀ h2dR_pos hz (x := x)
      change u_box z = 0 at h0; rw [h0]; positivity
  have hu_out_nn : ∀ z : Tor d L, 0 ≤ u_out z := fun z => by
    dsimp only [u_out, u_rw, u_box]; rw [mulVec_eta_singleton, ← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀]
    linarith only [extSegBox_le_extSegMat hL hd hN hβpos Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) z x]
  have hu_out_sum : ∑ z : Tor d L, u_out z ≤ exit_j := by
    have hsum_eq : ∑ z : Tor d L, u_out z = exitMass hL hd hN β Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) x := by
      dsimp only [u_out, u_rw, u_box, exitMass]; rw [Finset.sum_sub_distrib]
      have h1 : ∑ z : Tor d L, (rwSegMat hd β s₀ (2 * d * R) *ᵥ etaT ({x} : Finset (Tor d L))) z = 1 := by
        simp_rw [mulVec_eta_singleton]; exact (rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).2.2 x
      have h2 : ∑ z : Tor d L, extSegBox hL hd hN β Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) z x =
          ∑ z ∈ boxT x₀ A_j, extSegBox hL hd hN β Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) z x := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro z _ hz
        exact extSegBox_zero_of_not_mem_boxT_left hL hd hN β Finset.univ ω₀ x₀ A_j s₀ h2dR_pos hz (x := x)
      rw [h1, h2]
    rw [hsum_eq]
    have hconst_exit : ∀ ω : SwCfg d L N hd,
        exitMass hL hd hN β Finset.univ ω x₀ A_j s₀ (2 * d * R) x =
        exitMass hL hd hN β Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) x := by
      intro ω
      have hbox_eq : ∀ m, extSegBox hL hd hN β Finset.univ ω x₀ A_j s₀ m =
          extSegBox hL hd hN β Finset.univ ω₀ x₀ A_j s₀ m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          change extLayerBox hL hd hN β Finset.univ ω x₀ A_j (cycLayer s₀ m) *
              extSegBox hL hd hN β Finset.univ ω x₀ A_j s₀ m =
            extLayerBox hL hd hN β Finset.univ ω₀ x₀ A_j (cycLayer s₀ m) *
              extSegBox hL hd hN β Finset.univ ω₀ x₀ A_j s₀ m
          rw [ih]; congr 1; ext a b; unfold extLayerBox
          rw [extLayerMat_univ_eq_rwLayerMat, extLayerMat_univ_eq_rwLayerMat]
      unfold exitMass; rw [hbox_eq]
    have hexp_eq : exitMass hL hd hN β Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) x =
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          exitMass hL hd hN β Finset.univ ω x₀ A_j s₀ (2 * d * R) x) := by
      unfold cfgExp; simp_rw [hconst_exit]; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
    rw [hexp_eq]
    simpa [A_j, exit_j, x] using (bt.hExitMulti hL hN hβ1 hq0.le hq1.le Finset.univ x₀ hA₁_prop s₀ j hR_le).1
  have hrw_split : ((rwPeriodMat (L := L) hd hN β) ^ j) y x = ipT u_rw v_rw := by
    rw [rwPeriodMat_pow_eq_rwSegMat hL]
    have hseg : rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) =
        rwSegMat (L := L) hd β s_mid (2 * d * R) * rwSegMat (L := L) hd β s₀ (2 * d * R) := by
      have hlen : 2 * d * (j * N) = 2 * d * R + 2 * d * R := by
        calc 2 * d * (j * N) = 2 * d * (2 * R) := by rw [h2R]
          _ = 2 * d * R + 2 * d * R := by ring
      rw [hlen, rwSegMat_add hL hd hN]
    calc rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) y x
        = (rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) *ᵥ etaT ({x} : Finset (Tor d L))) y := by
          rw [mulVec_eta_singleton]
      _ = ipT (rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) *ᵥ etaT ({x} : Finset (Tor d L)))
            (etaT ({y} : Finset (Tor d L))) := by rw [ipT_eta_singleton_right]
      _ = ipT u_rw v_rw := by rw [hseg, ipT_mul_mulVec_l]
  have hvrw_bd : ∀ z : Tor d L, 0 ≤ v_rw z ∧ v_rw z ≤ 1 := fun z => by
    dsimp only [v_rw]; rw [mulVec_eta_singleton, Matrix.transpose_apply]
    refine ⟨(rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).1 y z, ?_⟩
    have h1 := Finset.single_le_sum (fun w _ => (rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).1 y w)
      (Finset.mem_univ z)
    rwa [(rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).2.1 y] at h1
  let u_ext : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
    extSegMat hL hd hN β P ω s₀ (2 * d * R) *ᵥ etaT ({x} : Finset (Tor d L))
  let v_ext : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
    (extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT ({y} : Finset (Tor d L))
  have hpt_cmp : ∀ ω : SwCfg d L N hd,
      |((Kext hL hd hN β s₀ T₀ ω) ^ j) y x - ((rwPeriodMat (L := L) hd hN β) ^ j) y x| ≤
      bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
        (∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ
          etaT ({x} : Finset (Tor d L))) z|) +
      C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
        (∑ z : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ
          etaT ({y} : Finset (Tor d L))) z|) +
      exitMassBwd hL hd hN β P ω y₀ A_j s_mid (2 * d * R) y +
      exit_j +
      (if ¬ nashGood hL hd hN P y₀ A_j bt.M_nash s_mid R ω then (1 : ℝ) else 0) := by
    intro ω
    have hK_split : ((Kext hL hd hN β s₀ T₀ ω) ^ j) y x = ipT (u_ext ω) (v_ext ω) := by
      rw [Kext_pow_eq_extSegMat]
      have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) =
          extSegMat hL hd hN β P ω s_mid (2 * d * R) * extSegMat hL hd hN β P ω s₀ (2 * d * R) := by
        have hlen : 2 * d * (j * N) = 2 * d * R + 2 * d * R := by
          calc 2 * d * (j * N) = 2 * d * (2 * R) := by rw [h2R]
            _ = 2 * d * R + 2 * d * R := by ring
        rw [hlen, extSegMat_add]
      calc extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) y x
          = (extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) *ᵥ etaT ({x} : Finset (Tor d L))) y := by
            rw [mulVec_eta_singleton]
        _ = ipT (extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) *ᵥ etaT ({x} : Finset (Tor d L)))
              (etaT ({y} : Finset (Tor d L))) := by rw [ipT_eta_singleton_right]
        _ = ipT (u_ext ω) (v_ext ω) := by rw [hseg, ipT_mul_mulVec_l]
    rw [hK_split, hrw_split]
    have htri : |ipT (u_ext ω) (v_ext ω) - ipT u_rw v_rw| ≤
        |ipT (u_ext ω - u_rw) (v_ext ω)| + |ipT u_rw (v_ext ω - v_rw)| := by
      have heq : ipT (u_ext ω) (v_ext ω) - ipT u_rw v_rw =
          ipT (u_ext ω - u_rw) (v_ext ω) + ipT u_rw (v_ext ω - v_rw) := by
        unfold ipT; simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq]; exact abs_add_le _ _
    have hu_diff_bd : ∀ z, |u_ext ω z - u_rw z| ≤ 1 := by
      intro z
      have h1 : 0 ≤ u_ext ω z ∧ u_ext ω z ≤ 1 := by
        dsimp only [u_ext]; rw [mulVec_eta_singleton]
        refine ⟨(extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).1 z x, ?_⟩
        have h := Finset.single_le_sum (fun w _ => (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).1 w x)
          (Finset.mem_univ z)
        rwa [(extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).2.2 x] at h
      have h2 : 0 ≤ u_rw z ∧ u_rw z ≤ 1 := by
        dsimp only [u_rw]; rw [mulVec_eta_singleton]
        refine ⟨(rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).1 z x, ?_⟩
        have h := Finset.single_le_sum (fun w _ => (rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).1 w x)
          (Finset.mem_univ z)
        rwa [(rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).2.2 x] at h
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hv_diff_bd : ∀ z, |v_ext ω z - v_rw z| ≤ 1 := by
      intro z
      have h1 : 0 ≤ v_ext ω z ∧ v_ext ω z ≤ 1 := by
        dsimp only [v_ext]; rw [mulVec_eta_singleton, Matrix.transpose_apply]
        refine ⟨(extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).1 y z, ?_⟩
        have h := Finset.single_le_sum (fun w _ => (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).1 y w)
          (Finset.mem_univ z)
        rwa [(extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).2.1 y] at h
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, (hvrw_bd z).1, (hvrw_bd z).2]
    let v_box : Tor d L → ℝ := fun z => (extSegBox hL hd hN β P ω y₀ A_j s_mid (2 * d * R))ᵀ z y
    let v_out : Tor d L → ℝ := fun z => v_ext ω z - v_box z
    have hv_box_nn : ∀ z, 0 ≤ v_box z := fun z =>
      extSegBox_nonneg hL hd hN hβpos P ω y₀ A_j s_mid (2 * d * R) y z
    have hv_out_nn : ∀ z, 0 ≤ v_out z := fun z => by
      dsimp only [v_out, v_ext, v_box]; rw [mulVec_eta_singleton, Matrix.transpose_apply, Matrix.transpose_apply]
      linarith only [extSegBox_le_extSegMat hL hd hN hβpos P ω y₀ A_j s_mid (2 * d * R) y z]
    have hv_out_sum : ∑ z : Tor d L, v_out z = exitMassBwd hL hd hN β P ω y₀ A_j s_mid (2 * d * R) y := by
      dsimp only [v_out, v_ext, v_box, exitMassBwd]; rw [Finset.sum_sub_distrib]
      have h1 : ∑ z : Tor d L, ((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT ({y} : Finset (Tor d L))) z = 1 := by
        simp_rw [mulVec_eta_singleton, Matrix.transpose_apply]
        exact (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).2.1 y
      have h2 : ∑ z : Tor d L, (extSegBox hL hd hN β P ω y₀ A_j s_mid (2 * d * R))ᵀ z y =
          ∑ z ∈ boxT y₀ A_j, (extSegBox hL hd hN β P ω y₀ A_j s_mid (2 * d * R))ᵀ z y := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro z _ hz
        exact extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω y₀ A_j s_mid h2dR_pos hz (y := y)
      rw [h1, h2]
    have hT1 : |ipT (u_ext ω - u_rw) (v_ext ω)| ≤
        bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
          (∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ
            etaT ({x} : Finset (Tor d L))) z|) +
        exitMassBwd hL hd hN β P ω y₀ A_j s_mid (2 * d * R) y +
        (if ¬ nashGood hL hd hN P y₀ A_j bt.M_nash s_mid R ω then (1 : ℝ) else 0) := by
      have hsplit1 : |ipT (u_ext ω - u_rw) (v_ext ω)| ≤
          ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z + ∑ z : Tor d L, v_out z := by
        calc |ipT (u_ext ω - u_rw) (v_ext ω)|
            ≤ ∑ z : Tor d L, |(u_ext ω z - u_rw z) * v_ext ω z| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z +
              ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_out z := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _
              have hvnn : 0 ≤ v_ext ω z := by linarith only [hv_box_nn z, hv_out_nn z]
              rw [abs_mul, abs_of_nonneg hvnn]; dsimp only [v_out]; ring
          _ ≤ _ := add_le_add le_rfl
              (Finset.sum_le_sum (fun z _ => mul_le_of_le_one_left (hv_out_nn z) (hu_diff_bd z)))
      rw [hv_out_sum] at hsplit1
      refine hsplit1.trans ?_
      by_cases hng : nashGood hL hd hN P y₀ A_j bt.M_nash s_mid R ω
      · simp only [hng, not_true_eq_false, ite_false, add_zero]
        have hvbox_le : ∀ z, v_box z ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
          intro z
          by_cases hz : z ∈ boxT y₀ A_j
          · by_cases hzb : z ∈ blockedAtLayer hL hd hN P s_mid ω
            · have hy_nb : ∀ w ∈ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω,
                  etaT ({y} : Finset (Tor d L)) w = 0 := by
                intro w hw; rw [hcyc_mid] at hw
                unfold etaT; split_ifs with hwy
                · exfalso; rw [Finset.mem_singleton] at hwy; subst hwy
                  exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hy₀ hw
                · rfl
              have hvb0 := extSegBox_transpose_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω y₀ A_j s_mid
                (2 * d * R) (etaT ({y} : Finset (Tor d L))) hy_nb z hzb
              rw [mulVec_eta_singleton] at hvb0
              change v_box z = 0 at hvb0; rw [hvb0]; have := bt.hC_pt; positivity
            · have hy_nb : y ∉ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω := by
                rw [hcyc_mid]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hy₀
              have h1 := bt.hNash hL hN hβpos hN_big s₀ T₀ ω y₀ hA_nash hR_lift_ge hR_lift_lt
                s_mid hR_ge2 hng z hz y hy_mem hzb hy_nb
              rw [hScale_R] at h1; exact h1.trans (le_of_eq (by ring))
          · have hvb0 := extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω y₀ A_j s_mid h2dR_pos hz (y := y)
            change v_box z = 0 at hvb0; rw [hvb0]; have := bt.hC_pt; positivity
        have hbox_sum : ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z ≤
            bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
              ∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ
                etaT ({x} : Finset (Tor d L))) z| := by
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z _
          rw [Matrix.sub_mulVec, Pi.sub_apply, mul_comm]
          exact mul_le_mul_of_nonneg_right (hvbox_le z) (abs_nonneg _)
        linarith only [hbox_sum]
      · simp only [hng, not_false_eq_true, ite_true]
        have hbox_le1 : ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z ≤ 1 := by
          calc ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z
              ≤ ∑ z : Tor d L, v_box z :=
                Finset.sum_le_sum (fun z _ => mul_le_of_le_one_left (hv_box_nn z) (hu_diff_bd z))
            _ ≤ 1 := extSegBox_row_sum_le hL hd hN hβpos P ω y₀ A_j s_mid (2 * d * R) y
        have hnn_term : 0 ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
            ∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ
              etaT ({x} : Finset (Tor d L))) z| :=
          mul_nonneg (by have := bt.hC_pt; positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        linarith only [hbox_le1, hnn_term]
    have hT2 : |ipT u_rw (v_ext ω - v_rw)| ≤
        C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
          (∑ z : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ
            etaT ({y} : Finset (Tor d L))) z|) +
        exit_j := by
      have hu_box_nn : ∀ z, 0 ≤ u_box z := fun z =>
        extSegBox_nonneg hL hd hN hβpos Finset.univ ω₀ x₀ A_j s₀ (2 * d * R) z x
      calc |ipT u_rw (v_ext ω - v_rw)|
          ≤ ∑ z : Tor d L, |u_rw z * (v_ext ω z - v_rw z)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : Tor d L, u_box z * |v_ext ω z - v_rw z| +
            ∑ z : Tor d L, u_out z * |v_ext ω z - v_rw z| := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _
            have hunn : 0 ≤ u_rw z := by linarith only [hu_box_nn z, hu_out_nn z]
            rw [abs_mul, abs_of_nonneg hunn]; dsimp only [u_out]; ring
        _ ≤ ∑ z : Tor d L, (C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)) *
              |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ
                etaT ({y} : Finset (Tor d L))) z| +
            ∑ z : Tor d L, u_out z := by
            apply add_le_add
            · apply Finset.sum_le_sum; intro z _
              rw [Matrix.sub_mulVec, Pi.sub_apply]
              exact mul_le_mul_of_nonneg_right (hu_box_le z) (abs_nonneg _)
            · exact Finset.sum_le_sum (fun z _ => mul_le_of_le_one_right (hu_out_nn z) (hv_diff_bd z))
        _ = C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
              (∑ z : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ
                etaT ({y} : Finset (Tor d L))) z|) +
            ∑ z : Tor d L, u_out z := by rw [← Finset.mul_sum]
        _ ≤ _ := add_le_add le_rfl hu_out_sum
    linarith only [htri, hT1, hT2]
  refine (cfgExp_mono hβpos hN hq0.le hq1.le hpt_cmp).trans ?_
  rw [cfgExp_add, cfgExp_add, cfgExp_add, cfgExp_add, cfgExp_const_mul, cfgExp_const_mul,
    cfgExp_indicator_eq_cfgProb]
  have hconst_exit : cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => exit_j) = exit_j := by
    unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
  rw [hconst_exit]
  have heta_x_nn : ∀ z, 0 ≤ etaT ({x} : Finset (Tor d L)) z := fun z => by unfold etaT; split_ifs <;> norm_num
  have heta_x_sum : ∑ z : Tor d L, etaT ({x} : Finset (Tor d L)) z = 1 := by unfold etaT; simp
  have heta_y_nn : ∀ z, 0 ≤ etaT ({y} : Finset (Tor d L)) z := fun z => by unfold etaT; split_ifs <;> norm_num
  have heta_y_sum : ∑ z : Tor d L, etaT ({y} : Finset (Tor d L)) z = 1 := by unfold etaT; simp
  have hl1_fwd := (cfgExp_l1_extSeg_rwSeg_le hL bt.hd3 hN hβpos hq0.le hq1.le hN_big hBlk1 hRet2
    s₀ T₀ s₀ (2 * d * R)).1 (etaT ({x} : Finset (Tor d L))) heta_x_nn heta_x_sum
  have hl1_bwd := (cfgExp_l1_extSeg_rwSeg_le hL bt.hd3 hN hβpos hq0.le hq1.le hN_big hBlk1 hRet2
    s₀ T₀ s_mid (2 * d * R)).2 (etaT ({y} : Finset (Tor d L))) heta_y_nn heta_y_sum
  have h2dR_val : ((2 * d * R : ℕ) : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) =
      12 * (d : ℝ) * C₁ * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h2R_cast : (2 : ℝ) * (R : ℝ) = (j : ℝ) * (N : ℝ) := by exact_mod_cast h2R
    have hβ1pow : β * β ^ (-(d : ℝ) / 2) = β ^ (1 - (d : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβpos]; congr 1; ring
    push_cast
    calc 2 * (d : ℝ) * (R : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))
        = (2 * (R : ℝ)) * (12 * (d : ℝ) * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) := by ring
      _ = ((j : ℝ) * (N : ℝ)) * (12 * (d : ℝ) * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) := by rw [h2R_cast]
      _ = 12 * (d : ℝ) * C₁ * (j : ℝ) * (β * β ^ (-(d : ℝ) / 2)) := by field_simp
      _ = 12 * (d : ℝ) * C₁ * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) := by rw [hβ1pow]
  rw [h2dR_val] at hl1_fwd hl1_bwd
  have hexit_bwd : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => exitMassBwd hL hd hN β P ω y₀ A_j s_mid (2 * d * R) y) ≤ exit_j := by
    simpa [A_j, exit_j, y] using (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P y₀ hA₁_prop s_mid j hR_le).2
  have hng_prob : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => ¬ nashGood hL hd hN P y₀ A_j bt.M_nash s_mid R ω) ≤
      10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr_j) :=
    cfgProb_not_nashGood_of_reg bt hL hN hβpos hq0.le hq1.le s₀ T₀ y₀ (hReg_j y₀) s_mid (R := R) (by omega)
  have hterm1 := mul_le_mul_of_nonneg_left hl1_fwd
    (by have := bt.hC_pt; positivity : 0 ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2))
  have hterm2 := mul_le_mul_of_nonneg_left hl1_bwd
    (by positivity : 0 ≤ C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2))
  linarith only [hterm1, hterm2, hexit_bwd, hng_prob]


end
end TothNCO
