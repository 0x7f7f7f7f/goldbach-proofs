import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion

/-!
# Smoothed Cycle Count `F_q`, Variance Bound (eq 32), Exact Swap Identity, and `seqAvg` Cauchy-Schwarz

Pure Mathlib (finite sums + elementary telescoping, no MeasureTheory):
1. `F_q`, `Z_cond`, `bL_cont`, `bL_cont_le_half`, `var_Zcond_cont_le`, finite Minkowski `avg_minkowski_finset`,
   and `var_Fq_le` (`Var(F_q) ≤ 64 * q * V`, eq (32)).
2. Exact cycle-merge / cycle-split swap identity for `F_q (σ * Equiv.swap i j) - F_q σ` (`i ≠ j`),
   matching `P_ξ(i ∉ blockedSeam ∧ j ∉ blockedSeam | σ)` and `hitWeightTo`.
3. `seqAvg_cs_sq`: Cauchy-Schwarz inequality for bounded observables under `seqAvg`.
-/

section SmoothedCycleCountAndVariance

/-- Smoothed cycle count `F_q(σ) = ∑_C (1 - (1 - q)^|C|) = ∑_x (1 - (1 - q)^(len x)) / (len x)`. -/
noncomputable def F_q (d l : ℕ) (q : ℝ) (σ : Equiv.Perm (X d l)) : ℝ :=
  ∑ x : X d l, (1 - (1 - q) ^ (len d l σ x)) / (len d l σ x : ℝ)

/-- Conditional expected blocked fraction given `σ`: `Z_cond(σ) = (1 / V) * ∑_x (1 - q)^(len x)`. -/
noncomputable def Z_cond (d l : ℕ) (q : ℝ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (1 / (V d l : ℝ)) * ∑ x : X d l, (1 - q) ^ (len d l σ x)

/-- Continuous-time expected blocked fraction `b_L(q) = E[Z_cond]`. -/
noncomputable def bL_cont (d l : ℕ) (β q : ℝ) : ℝ :=
  avg d l β (Z_cond d l q)

lemma Z_cond_bounds {d l : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : Equiv.Perm (X d l)) :
    0 ≤ Z_cond d l q σ ∧ Z_cond d l q σ ≤ 1 := by
  unfold Z_cond
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => pow_nonneg (by linarith) _)
  · calc (1 / (V d l : ℝ)) * ∑ x : X d l, (1 - q) ^ (len d l σ x)
        ≤ (1 / (V d l : ℝ)) * ∑ _x : X d l, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => pow_le_one₀ (by linarith) (by linarith)) (by positivity)
      _ = (1 / (V d l : ℝ)) * (V d l : ℝ) := by
          rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul, mul_one]
      _ = 1 := one_div_mul_cancel hVpos.ne'

lemma bL_eq_discAvg_Z_cond (d l N : ℕ) (β q : ℝ) :
    bL d l N (β / (N : ℝ)) q = discAvg d l N β (Z_cond d l q) := by
  rw [bL_eq_avg_bVertex]
  unfold bVertex discAvg Z_cond
  simp_rw [len_eq_cycleLen]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ω _
  rw [← Finset.mul_sum]; ring

lemma tendsto_bL_cont (d l : ℕ) {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) :
    Filter.Tendsto (fun N : ℕ => bL d l N (β / (N : ℝ)) q) Filter.atTop (nhds (bL_cont d l β q)) := by
  simp_rw [bL_eq_discAvg_Z_cond]
  exact tendsto_discAvg_avg d l β hβ (Z_cond d l q)

lemma bL_cont_bounds {d l : ℕ} {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ bL_cont d l β q ∧ bL_cont d l β q ≤ 1 := by
  unfold bL_cont
  exact ⟨avg_nonneg d l hβ fun σ => (Z_cond_bounds hq0 hq1 σ).1,
    (avg_mono d l β hβ _ (fun _ => 1) fun σ => (Z_cond_bounds hq0 hq1 σ).2).trans_eq (avg_const d l β 1)⟩

/-- Continuous-time `bL_cont ≤ 1 / 2` from `SparsityBootstrap.bL_le_half_of_q_ge`! -/
theorem bL_cont_le_half {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1) :
    bL_cont d l β q ≤ 1 / 2 := by
  have hβ16 : 16 ≤ β := le_trans (β₀_boot_ge_16 d) hβ
  apply avg_le_of_eventually_discAvg_le d l β (by linarith)
  refine Filter.eventually_atTop.mpr ⟨N₀_boot d l β, fun N hN => ?_⟩
  rw [← bL_eq_discAvg_Z_cond]
  exact (bL_le_half_of_q_ge hd hβ hL hN hq_lo hq_hi).2

lemma softWeight_expect_blockedFrac (d l : ℕ) (σ : Equiv.Perm (X d l)) (q : ℝ) :
    ∑ ξ : SoftCfg d l, softWeight d l q ξ * (((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) =
      Z_cond d l q σ := by
  have hcard : ∀ ξ : SoftCfg d l, ((blockedSeam d l σ ξ).card : ℝ) =
      ∑ x : X d l, if x ∈ blockedSeam d l σ ξ then (1 : ℝ) else 0 := fun ξ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp
  have hsingle : ∀ x : X d l,
      (∑ ξ : SoftCfg d l, if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0) =
        (1 - q) ^ len d l σ x := by
    intro x
    have h1 := sum_softWeight_subset_blockedSeam d l σ {x} q
    have hsub : ∀ ξ, ({x} : Finset (X d l)) ⊆ blockedSeam d l σ ξ ↔ x ∈ blockedSeam d l σ ξ := fun _ =>
      Finset.singleton_subset_iff
    simp_rw [hsub] at h1
    rw [h1]
    have hfilt : (permCycles σ).filter (fun C => ¬ Disjoint C ({x} : Finset (X d l))) = {cycleFinset σ x} := by
      ext C; simp only [mem_filter, mem_singleton, Finset.not_disjoint_iff, mem_singleton]
      constructor
      · rintro ⟨hC, y, hyC, rfl⟩
        rcases mem_image.mp hC with ⟨r, _, rfl⟩
        exact (cycleFinset_eq_of_mem σ hyC).symm
      · rintro rfl
        exact ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩, x, mem_cycleFinset_self σ x, rfl⟩
    rw [hfilt, Finset.prod_singleton, card_cycleFinset, len_eq_cycleLen]
  calc ∑ ξ : SoftCfg d l, softWeight d l q ξ * (((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ))
      = (1 / (V d l : ℝ)) * ∑ ξ : SoftCfg d l, ∑ x : X d l,
          if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ξ _
        rw [hcard ξ, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    _ = (1 / (V d l : ℝ)) * ∑ x : X d l,
          ∑ ξ : SoftCfg d l, if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0 := by
        rw [Finset.sum_comm]
    _ = Z_cond d l q σ := by
        unfold Z_cond; congr 1; exact Finset.sum_congr rfl fun x _ => hsingle x

/-- Continuous-time variance bound for `Z_cond`: `Var(Z_cond) ≤ 4 / (q * V)` for all `0 < q ≤ 1`! -/
theorem var_Zcond_cont_le (d l : ℕ) {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    avg d l β (fun σ => (Z_cond d l q σ - bL_cont d l β q) ^ 2) ≤ 4 / (q * (V d l : ℝ)) := by
  have hvar_eq : avg d l β (fun σ => (Z_cond d l q σ - bL_cont d l β q) ^ 2) =
      avg d l β (fun σ => (Z_cond d l q σ) ^ 2) - (bL_cont d l β q) ^ 2 := by
    have hfun : (fun σ => (Z_cond d l q σ - bL_cont d l β q) ^ 2) =
        fun σ => (Z_cond d l q σ) ^ 2 - (2 * bL_cont d l β q) * Z_cond d l q σ + (bL_cont d l β q) ^ 2 := by
      funext σ; ring
    rw [hfun, avg_add, avg_sub, avg_mul_const, avg_const]
    change _ - 2 * bL_cont d l β q * bL_cont d l β q + (bL_cont d l β q) ^ 2 = _
    ring
  rw [hvar_eq]
  have htend1 : Filter.Tendsto (fun N : ℕ => discAvg d l N β (fun σ => (Z_cond d l q σ) ^ 2) - (bL d l N (β / (N : ℝ)) q) ^ 2)
      Filter.atTop (nhds (avg d l β (fun σ => (Z_cond d l q σ) ^ 2) - (bL_cont d l β q) ^ 2)) :=
    (tendsto_discAvg_avg d l β hβ (fun σ => (Z_cond d l q σ) ^ 2)).sub ((tendsto_bL_cont d l hβ q).pow 2)
  have htend2 : Filter.Tendsto (fun N : ℕ => 4 / (q * (V d l : ℝ)) + 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ))
      Filter.atTop (nhds (4 / (q * (V d l : ℝ)) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have hinv : Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul (8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2)
  rw [add_zero] at htend2
  apply le_of_tendsto_of_tendsto htend1 htend2
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil β + 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp0 : 0 ≤ β / (N : ℝ) := div_nonneg hβ hNpos.le
  have hp1 : β / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    have h1 := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hdisc_var : discAvg d l N β (fun σ => (Z_cond d l q σ) ^ 2) - (bL d l N (β / (N : ℝ)) q) ^ 2 =
      discAvg d l N β (fun σ => (Z_cond d l q σ - bL d l N (β / (N : ℝ)) q) ^ 2) := by
    unfold discAvg
    have h1 : ∀ ω : SwitchCfg d l N,
        bernWeight d l N (β / (N : ℝ)) ω * (Z_cond d l q (permOf d l N ω) - bL d l N (β / (N : ℝ)) q) ^ 2 =
        bernWeight d l N (β / (N : ℝ)) ω * (Z_cond d l q (permOf d l N ω)) ^ 2 -
        (2 * bL d l N (β / (N : ℝ)) q) * (bernWeight d l N (β / (N : ℝ)) ω * Z_cond d l q (permOf d l N ω)) +
        (bL d l N (β / (N : ℝ)) q) ^ 2 * bernWeight d l N (β / (N : ℝ)) ω := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bernWeight_eq_one, mul_one]
    have hb := bL_eq_discAvg_Z_cond d l N β q
    unfold discAvg at hb
    rw [← hb]; ring
  dsimp only
  rw [hdisc_var]
  have hcond_le : ∀ σ : Equiv.Perm (X d l),
      (Z_cond d l q σ - bL d l N (β / (N : ℝ)) q) ^ 2 ≤
      ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        ((((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) - bL d l N (β / (N : ℝ)) q) ^ 2 := by
    intro σ
    set c := bL d l N (β / (N : ℝ)) q
    set z := Z_cond d l q σ
    have hsum1 := sum_softWeight_eq_one d l q
    have hexp := softWeight_expect_blockedFrac d l σ q
    have hdiff : ∑ ξ : SoftCfg d l, softWeight d l q ξ *
          ((((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) - c) ^ 2 - (z - c) ^ 2 =
        ∑ ξ : SoftCfg d l, softWeight d l q ξ *
          ((((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) - z) ^ 2 := by
      have hexp1 : ∀ ξ : SoftCfg d l,
          softWeight d l q ξ * ((((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) - c) ^ 2 =
          softWeight d l q ξ * ((((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) - z) ^ 2 +
          2 * (z - c) * (softWeight d l q ξ * (((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) - softWeight d l q ξ * z) +
          softWeight d l q ξ * (z - c) ^ 2 := fun _ => by ring
      rw [Finset.sum_congr rfl fun ξ _ => hexp1 ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum1, hexp]
      ring
    have hnn : 0 ≤ ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        ((((blockedSeam d l σ ξ).card : ℝ) / (V d l : ℝ)) - z) ^ 2 :=
      Finset.sum_nonneg fun ξ _ => mul_nonneg (softWeight_nonneg d l hq0.le hq1 ξ) (sq_nonneg _)
    linarith
  have hle_joint : discAvg d l N β (fun σ => (Z_cond d l q σ - bL d l N (β / (N : ℝ)) q) ^ 2) ≤
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N (β / (N : ℝ)) q cfg *
        ((((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) -
          bL d l N (β / (N : ℝ)) q) ^ 2 := by
    unfold discAvg
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro ω _
    unfold jointWeight; dsimp only
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcond_le (permOf d l N ω)) (bernWeight_nonneg d l N _ hp0 hp1 ω)
  have hvb := var_blockedFrac_le d l N hp0 hp1 hq0 hq1
  have hrew : 8 * (N : ℝ) * (((d : ℝ) * (V d l : ℝ)) * (β / (N : ℝ))) ^ 2 =
      8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) := by field_simp [hNpos.ne']
  rw [hrew] at hvb
  exact hle_joint.trans hvb

/-- Finite Minkowski inequality under `avg`:
`√(avg ((∑ j ∈ s, f j)^2)) ≤ ∑ j ∈ s, √(avg ((f j)^2))`. -/
lemma avg_minkowski_finset {ι : Type*} [DecidableEq ι] (d l : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι) (f : ι → Equiv.Perm (X d l) → ℝ) :
    Real.sqrt (avg d l β (fun σ => (∑ j ∈ s, f j σ) ^ 2)) ≤
      ∑ j ∈ s, Real.sqrt (avg d l β (fun σ => (f j σ) ^ 2)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, sq, mul_zero]
    rw [show (fun _ : Equiv.Perm (X d l) => (0 : ℝ)) = fun _ => 0 from rfl, avg_const, Real.sqrt_zero]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    set g1 : Equiv.Perm (X d l) → ℝ := f a
    set g2 : Equiv.Perm (X d l) → ℝ := fun σ => ∑ j ∈ t, f j σ
    have hnn1 : 0 ≤ avg d l β (fun σ => (g1 σ) ^ 2) := avg_nonneg d l hβ fun _ => sq_nonneg _
    have hnn2 : 0 ≤ avg d l β (fun σ => (g2 σ) ^ 2) := avg_nonneg d l hβ fun _ => sq_nonneg _
    have hcs := avg_cs_sq d l hβ g1 g2
    have hcross : avg d l β (fun σ => g1 σ * g2 σ) ≤
        Real.sqrt (avg d l β (fun σ => (g1 σ) ^ 2)) * Real.sqrt (avg d l β (fun σ => (g2 σ) ^ 2)) := by
      rw [← Real.sqrt_mul hnn1]
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs))
    have hexp : avg d l β (fun σ => (g1 σ + g2 σ) ^ 2) =
        avg d l β (fun σ => (g1 σ) ^ 2) + 2 * avg d l β (fun σ => g1 σ * g2 σ) +
        avg d l β (fun σ => (g2 σ) ^ 2) := by
      have hfun : (fun σ => (g1 σ + g2 σ) ^ 2) = fun σ => (g1 σ) ^ 2 + 2 * (g1 σ * g2 σ) + (g2 σ) ^ 2 := by
        funext σ; ring
      rw [hfun, avg_add, avg_add, avg_mul_const]
    have hsq_le : avg d l β (fun σ => (g1 σ + g2 σ) ^ 2) ≤
        (Real.sqrt (avg d l β (fun σ => (g1 σ) ^ 2)) + Real.sqrt (avg d l β (fun σ => (g2 σ) ^ 2))) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      linarith
    have hstep := (Real.sqrt_le_sqrt hsq_le).trans_eq
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    linarith

private lemma pow_sub_pow_bounds {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    0 ≤ a ^ k - b ^ k ∧ a ^ k - b ^ k ≤ (k : ℝ) * (a - b) := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have hdiff : a ^ (k' + 1) - b ^ (k' + 1) = a * (a ^ k' - b ^ k') + (a - b) * b ^ k' := by
      rw [pow_succ', pow_succ']; ring
    rw [hdiff]
    have hbk_nn : 0 ≤ b ^ k' := pow_nonneg hb0 k'
    have hbk_le1 : b ^ k' ≤ 1 := pow_le_one₀ hb0 (hba.trans ha1)
    have ha0 : 0 ≤ a := hb0.trans hba
    constructor
    · exact add_nonneg (mul_nonneg ha0 ih.1) (mul_nonneg (by linarith) hbk_nn)
    · push_cast
      have h1 : a * (a ^ k' - b ^ k') ≤ 1 * ((k' : ℝ) * (a - b)) :=
        mul_le_mul ha1 ih.2 ih.1 zero_le_one
      have h2 : (a - b) * b ^ k' ≤ (a - b) * 1 := mul_le_mul_of_nonneg_left hbk_le1 (by linarith)
      linarith

private lemma riemann_F_q_approx_k {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) :
    let h := q / (K : ℝ)
    |(1 - (1 - q) ^ k) / (k : ℝ) - h * ∑ j ∈ range K, (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1)| ≤
      (k : ℝ) * q ^ 2 / (K : ℝ) := by
  intro h
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hhpos : 0 < h := div_pos hq0 hKpos
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have htel : 1 - (1 - q) ^ k = ∑ j ∈ range K,
      ((1 - (j : ℝ) * h) ^ k - (1 - ((j + 1 : ℕ) : ℝ) * h) ^ k) := by
    have h1 := Finset.sum_range_sub' (f := fun j : ℕ => (1 - (j : ℝ) * h) ^ k) K
    have h0 : (1 - ((0 : ℕ) : ℝ) * h) ^ k = 1 := by simp
    have hKq : (K : ℝ) * h = q := mul_div_cancel₀ q hKpos.ne'
    rw [h0, hKq] at h1
    exact h1.symm
  have hstep_bds : ∀ j ∈ range K,
      (k : ℝ) * h * (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1) ≤
        (1 - (j : ℝ) * h) ^ k - (1 - ((j + 1 : ℕ) : ℝ) * h) ^ k ∧
      (1 - (j : ℝ) * h) ^ k - (1 - ((j + 1 : ℕ) : ℝ) * h) ^ k ≤
        (k : ℝ) * h * (1 - (j : ℝ) * h) ^ (k - 1) := by
    intro j hj
    have hj_lt : j + 1 ≤ K := Nat.succ_le_of_lt (mem_range.mp hj)
    have hle_q : ((j + 1 : ℕ) : ℝ) * h ≤ q := by
      dsimp only [h]
      rw [mul_div_assoc', div_le_iff₀ hKpos]
      have : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt
      nlinarith
    set a := 1 - (j : ℝ) * h
    set b := 1 - ((j + 1 : ℕ) : ℝ) * h
    have hab : a - b = h := by dsimp only [a, b]; push_cast; ring
    have hb0 : 0 ≤ b := by dsimp only [b]; linarith
    have hba : b ≤ a := by linarith
    have hgeom : a ^ k - b ^ k = (a - b) * ∑ r ∈ range k, a ^ r * b ^ (k - 1 - r) := by
      have h1 := geom_sum₂_mul a b k
      rw [mul_comm] at h1; exact h1.symm
    rw [hgeom, hab]
    have hlo : ∑ r ∈ range k, b ^ (k - 1) ≤ ∑ r ∈ range k, a ^ r * b ^ (k - 1 - r) := by
      apply Finset.sum_le_sum; intro r hr
      have hr_le : r ≤ k - 1 := by have := mem_range.mp hr; omega
      calc b ^ (k - 1) = b ^ r * b ^ (k - 1 - r) := by rw [← pow_add, Nat.add_sub_of_le hr_le]
        _ ≤ a ^ r * b ^ (k - 1 - r) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hba r) (pow_nonneg hb0 _)
    have hhi : ∑ r ∈ range k, a ^ r * b ^ (k - 1 - r) ≤ ∑ r ∈ range k, a ^ (k - 1) := by
      apply Finset.sum_le_sum; intro r hr
      have hr_le : r ≤ k - 1 := by have := mem_range.mp hr; omega
      calc a ^ r * b ^ (k - 1 - r) ≤ a ^ r * a ^ (k - 1 - r) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba _) (pow_nonneg (hb0.trans hba) _)
        _ = a ^ (k - 1) := by rw [← pow_add, Nat.add_sub_of_le hr_le]
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at hlo hhi
    constructor <;> nlinarith
  have hlo_sum : h * ∑ j ∈ range K, (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1) ≤ (1 - (1 - q) ^ k) / (k : ℝ) := by
    rw [le_div_iff₀ hkpos, htel]
    calc h * (∑ j ∈ range K, (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1)) * (k : ℝ)
        = ∑ j ∈ range K, (k : ℝ) * h * (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1) := by
          rw [mul_assoc, mul_comm (∑ _ ∈ _, _), ← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ _ := Finset.sum_le_sum fun j hj => (hstep_bds j hj).1
  have hhi_sum : (1 - (1 - q) ^ k) / (k : ℝ) - h * ∑ j ∈ range K, (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1) ≤
      (k : ℝ) * q ^ 2 / (K : ℝ) := by
    have hdiff_j : ∀ j ∈ range K,
        (1 - (j : ℝ) * h) ^ (k - 1) - (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1) ≤ (k : ℝ) * h := by
      intro j hj
      have hj_lt : j + 1 ≤ K := Nat.succ_le_of_lt (mem_range.mp hj)
      have hle_q : ((j + 1 : ℕ) : ℝ) * h ≤ q := by
        dsimp only [h]; rw [mul_div_assoc', div_le_iff₀ hKpos]
        have : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt
        nlinarith
      have hpb := (pow_sub_pow_bounds (a := 1 - (j : ℝ) * h) (b := 1 - ((j + 1 : ℕ) : ℝ) * h)
        (by linarith) (by push_cast; linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (k - 1)).2
      have hsub : (1 - (j : ℝ) * h) - (1 - ((j + 1 : ℕ) : ℝ) * h) = h := by push_cast; ring
      rw [hsub] at hpb
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      nlinarith
    have hsum_hi : (1 - (1 - q) ^ k) / (k : ℝ) ≤ h * ∑ j ∈ range K, (1 - (j : ℝ) * h) ^ (k - 1) := by
      rw [div_le_iff₀ hkpos, htel]
      calc _ ≤ ∑ j ∈ range K, (k : ℝ) * h * (1 - (j : ℝ) * h) ^ (k - 1) :=
            Finset.sum_le_sum fun j hj => (hstep_bds j hj).2
        _ = h * (∑ j ∈ range K, (1 - (j : ℝ) * h) ^ (k - 1)) * (k : ℝ) := by
            rw [mul_assoc, mul_comm (∑ _ ∈ _, _), ← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
    calc (1 - (1 - q) ^ k) / (k : ℝ) - h * ∑ j ∈ range K, (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1)
        ≤ h * ∑ j ∈ range K, ((1 - (j : ℝ) * h) ^ (k - 1) - (1 - ((j + 1 : ℕ) : ℝ) * h) ^ (k - 1)) := by
          rw [Finset.sum_sub_distrib, mul_sub]; linarith
      _ ≤ h * ∑ _j ∈ range K, ((k : ℝ) * h) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiff_j) hhpos.le
      _ = h * ((K : ℝ) * ((k : ℝ) * h)) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
      _ = (k : ℝ) * q ^ 2 / (K : ℝ) := by dsimp only [h]; field_simp [hKpos.ne']
  rw [abs_of_nonneg (by linarith)]
  exact hhi_sum

private lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ j ∈ range K, (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    rw [Finset.sum_range_succ]
    have hstep : (Real.sqrt ((K' + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * (Real.sqrt ((K' + 1 : ℕ) : ℝ) - Real.sqrt (K' : ℝ)) := by
      have hpos : 0 < Real.sqrt ((K' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos K'))
      have hle : Real.sqrt (K' : ℝ) ≤ Real.sqrt ((K' + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K')
      have hdiff_sq : (Real.sqrt ((K' + 1 : ℕ) : ℝ) - Real.sqrt (K' : ℝ)) *
          (Real.sqrt ((K' + 1 : ℕ) : ℝ) + Real.sqrt (K' : ℝ)) = 1 := by
        have : (Real.sqrt ((K' + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (K' : ℝ)) ^ 2 = 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
        linarith
      rw [inv_le_iff_one_le_mul₀' hpos]
      have hsum_le : Real.sqrt ((K' + 1 : ℕ) : ℝ) + Real.sqrt (K' : ℝ) ≤ 2 * Real.sqrt ((K' + 1 : ℕ) : ℝ) := by
        linarith
      have h1 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ Real.sqrt ((K' + 1 : ℕ) : ℝ) - Real.sqrt (K' : ℝ) by linarith)
      linarith
    linarith

/-- Variance bound eq (32) for `F_q`: `Var(F_q) ≤ 64 * q * V` for all `0 < q ≤ 1 / 2`! -/
theorem var_Fq_le (d l : ℕ) {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    avg d l β (fun σ => (F_q d l q σ - avg d l β (F_q d l q)) ^ 2) ≤ 64 * q * (V d l : ℝ) := by
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hsqrt_goal : Real.sqrt (avg d l β (fun σ => (F_q d l q σ - avg d l β (F_q d l q)) ^ 2)) ≤
      8 * Real.sqrt (q * (V d l : ℝ)) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let K : ℕ := Nat.ceil (2 * (V d l : ℝ) ^ 2 * q ^ 2 / ε) + 1
    have hK1 : 1 ≤ K := Nat.le_add_left 1 _
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have herr_le : 2 * (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) ≤ ε := by
      rw [div_le_iff₀ hKpos]
      have h1 := Nat.le_ceil (2 * (V d l : ℝ) ^ 2 * q ^ 2 / ε)
      have h2 : (Nat.ceil (2 * (V d l : ℝ) ^ 2 * q ^ 2 / ε) : ℝ) ≤ (K : ℝ) :=
        Nat.cast_le.mpr (Nat.le_add_right (Nat.ceil (2 * (V d l : ℝ) ^ 2 * q ^ 2 / ε)) 1)
      have h3 := (div_le_iff₀ hε).mp (h1.trans h2)
      linarith
    let h := q / (K : ℝ)
    have hhpos : 0 < h := div_pos hq0 hKpos
    let u (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) * h
    let RK (σ : Equiv.Perm (X d l)) : ℝ :=
      h * (V d l : ℝ) * ∑ j ∈ range K, (1 - u j)⁻¹ * Z_cond d l (u j) σ
    -- Pointwise approximation `|F_q σ - RK σ| ≤ V^2 * q^2 / K`:
    have happrox : ∀ σ : Equiv.Perm (X d l), |F_q d l q σ - RK σ| ≤ (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) := by
      intro σ
      have hRK_eq : RK σ = ∑ x : X d l, h * ∑ j ∈ range K, (1 - u j) ^ (len d l σ x - 1) := by
        unfold RK Z_cond
        rw [Finset.mul_sum]
        have h1 : ∀ j ∈ range K,
            h * (V d l : ℝ) * ((1 - u j)⁻¹ * ((1 / (V d l : ℝ)) * ∑ x : X d l, (1 - u j) ^ len d l σ x)) =
            ∑ x : X d l, h * (1 - u j) ^ (len d l σ x - 1) := by
          intro j hj
          have hj_lt : j + 1 ≤ K := Nat.succ_le_of_lt (mem_range.mp hj)
          have huj_le : u j ≤ q := by
            dsimp only [u, h]; rw [mul_div_assoc', div_le_iff₀ hKpos]
            have : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt
            nlinarith
          have h1u_ne : 1 - u j ≠ 0 := by linarith
          rw [← Finset.mul_sum]
          have hcancel : h * (V d l : ℝ) * ((1 - u j)⁻¹ * (1 / (V d l : ℝ))) = h * (1 - u j)⁻¹ := by
            field_simp [hVpos.ne', h1u_ne]
          rw [← mul_assoc, ← mul_assoc, show h * (V d l : ℝ) * (1 - u j)⁻¹ * (1 / (V d l : ℝ)) =
              h * (V d l : ℝ) * ((1 - u j)⁻¹ * (1 / (V d l : ℝ))) by ring, hcancel, mul_assoc, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro x _
          have hlen_pos : 1 ≤ len d l σ x := (len_spec d l σ x).1
          have hpow : (1 - u j) ^ len d l σ x = (1 - u j) * (1 - u j) ^ (len d l σ x - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hlen_pos]
          rw [hpow, inv_mul_cancel_left₀ h1u_ne]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hRK_eq]; unfold F_q
      rw [← Finset.sum_sub_distrib]
      calc |∑ x : X d l, ((1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ) -
              h * ∑ j ∈ range K, (1 - u j) ^ (len d l σ x - 1))|
          ≤ ∑ x : X d l, |(1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ) -
              h * ∑ j ∈ range K, (1 - u j) ^ (len d l σ x - 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : X d l, ((len d l σ x : ℝ) * q ^ 2 / (K : ℝ)) :=
            Finset.sum_le_sum fun x _ => riemann_F_q_approx_k hq0 hq1 (len_spec d l σ x).1 hK1
        _ ≤ ∑ _x : X d l, ((V d l : ℝ) * q ^ 2 / (K : ℝ)) := by
            apply Finset.sum_le_sum; intro x _
            have hleV : (len d l σ x : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast (len_spec d l σ x).2.1
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hleV (sq_nonneg q)) hKpos.le
        _ = (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) := by
            rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul]; ring
    -- Bound `√(Var(RK)) ≤ 8 * √(q * V)` via `avg_minkowski_finset` + `var_Zcond_cont_le`!
    let Y (j : ℕ) (σ : Equiv.Perm (X d l)) : ℝ :=
      h * (V d l : ℝ) * (1 - u j)⁻¹ * (Z_cond d l (u j) σ - bL_cont d l β (u j))
    have hRK_cent : ∀ σ : Equiv.Perm (X d l), RK σ - avg d l β RK = ∑ j ∈ range K, Y j σ := by
      intro σ
      have havg_RK : avg d l β RK = h * (V d l : ℝ) * ∑ j ∈ range K, (1 - u j)⁻¹ * bL_cont d l β (u j) := by
        unfold RK bL_cont
        rw [avg_mul_const, avg_sum]
        congr 1; apply Finset.sum_congr rfl; intro j _; exact avg_mul_const d l β (1 - u j)⁻¹ (Z_cond d l (u j))
      rw [havg_RK]; unfold RK Y
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hvar_RK : Real.sqrt (avg d l β (fun σ => (RK σ - avg d l β RK) ^ 2)) ≤ 8 * Real.sqrt (q * (V d l : ℝ)) := by
      simp_rw [hRK_cent]
      refine (avg_minkowski_finset d l hβ (range K) Y).trans ?_
      have hper_j : ∀ j ∈ range K, Real.sqrt (avg d l β (fun σ => (Y j σ) ^ 2)) ≤
          4 * Real.sqrt (q * (V d l : ℝ)) * (Real.sqrt (K : ℝ))⁻¹ * (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ := by
        intro j hj
        have hj_lt : j + 1 ≤ K := Nat.succ_le_of_lt (mem_range.mp hj)
        have huj_pos : 0 < u j := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hhpos
        have huj_le : u j ≤ q := by
          dsimp only [u, h]; rw [mul_div_assoc', div_le_iff₀ hKpos]
          have : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt
          nlinarith
        have hinv_le2 : (1 - u j)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hY_sq : avg d l β (fun σ => (Y j σ) ^ 2) =
            (h * (V d l : ℝ) * (1 - u j)⁻¹) ^ 2 * avg d l β (fun σ => (Z_cond d l (u j) σ - bL_cont d l β (u j)) ^ 2) := by
          have hfun : (fun σ => (Y j σ) ^ 2) = fun σ =>
              (h * (V d l : ℝ) * (1 - u j)⁻¹) ^ 2 * (Z_cond d l (u j) σ - bL_cont d l β (u j)) ^ 2 := by
            funext σ; dsimp only [Y]; ring
          rw [hfun, avg_mul_const]
        have h1u_pos : 0 < 1 - u j := by linarith
        rw [hY_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have hvj := var_Zcond_cont_le d l hβ huj_pos (by linarith)
        have hsq_vj : Real.sqrt (avg d l β (fun σ => (Z_cond d l (u j) σ - bL_cont d l β (u j)) ^ 2)) ≤
            2 / Real.sqrt (u j * (V d l : ℝ)) := by
          calc _ ≤ Real.sqrt (4 / (u j * (V d l : ℝ))) := Real.sqrt_le_sqrt hvj
            _ = 2 / Real.sqrt (u j * (V d l : ℝ)) := by
                rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc h * (V d l : ℝ) * (1 - u j)⁻¹ * Real.sqrt (avg d l β (fun σ => (Z_cond d l (u j) σ - bL_cont d l β (u j)) ^ 2))
            ≤ (h * (V d l : ℝ) * 2) * (2 / Real.sqrt (u j * (V d l : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv_le2 (by positivity)) hsq_vj
                (Real.sqrt_nonneg _) (by positivity)
          _ = 4 * Real.sqrt (q * (V d l : ℝ)) * (Real.sqrt (K : ℝ))⁻¹ * (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ := by
              dsimp only [u, h]
              have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
              have hsq_u : Real.sqrt (((j + 1 : ℕ) : ℝ) * (q / (K : ℝ)) * (V d l : ℝ)) =
                  Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt (q * (V d l : ℝ)) / Real.sqrt (K : ℝ) := by
                rw [show ((j + 1 : ℕ) : ℝ) * (q / (K : ℝ)) * (V d l : ℝ) =
                    (((j + 1 : ℕ) : ℝ) * (q * (V d l : ℝ))) / (K : ℝ) by ring,
                  Real.sqrt_div (by positivity), Real.sqrt_mul hjpos.le]
              rw [hsq_u]
              have hqV : q * (V d l : ℝ) = Real.sqrt (q * (V d l : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
              have hKeq : (K : ℝ) = Real.sqrt (K : ℝ) ^ 2 := (Real.sq_sqrt hKpos.le).symm
              have hne1 : Real.sqrt (q * (V d l : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              have hne2 : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
              have hne3 : Real.sqrt ((j + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
              field_simp [hne1, hne2, hne3, hKpos.ne']
              rw [← hKeq, ← hqV]
              ring
      calc ∑ j ∈ range K, Real.sqrt (avg d l β (fun σ => (Y j σ) ^ 2))
          ≤ ∑ j ∈ range K, (4 * Real.sqrt (q * (V d l : ℝ)) * (Real.sqrt (K : ℝ))⁻¹ * (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹) :=
            Finset.sum_le_sum hper_j
        _ = 4 * Real.sqrt (q * (V d l : ℝ)) * (Real.sqrt (K : ℝ))⁻¹ *
              ∑ j ∈ range K, (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * Real.sqrt (q * (V d l : ℝ)) * (Real.sqrt (K : ℝ))⁻¹ * (2 * Real.sqrt (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le K) (by positivity)
        _ = 8 * Real.sqrt (q * (V d l : ℝ)) := by
            have hne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
            field_simp [hne]; ring
    -- Triangle inequality between `F_q - E[F_q]` and `RK - E[RK]`:
    let D_err (σ : Equiv.Perm (X d l)) : ℝ := (F_q d l q σ - RK σ) - avg d l β (fun τ => F_q d l q τ - RK τ)
    have hD_bd : ∀ σ, |D_err σ| ≤ 2 * (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) := by
      intro σ
      have havg_bd : |avg d l β (fun τ => F_q d l q τ - RK τ)| ≤ (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) :=
        (avg_abs_le d l hβ _).trans ((avg_mono d l β hβ _ _ happrox).trans_eq (avg_const d l β _))
      have htri := abs_sub (F_q d l q σ - RK σ) (avg d l β (fun τ => F_q d l q τ - RK τ))
      have h1 := happrox σ
      have h2eq : (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) + (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) =
          2 * (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) := by ring
      dsimp only [D_err]
      linarith
    have hD_l2 : Real.sqrt (avg d l β (fun σ => (D_err σ) ^ 2)) ≤ 2 * (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ) := by
      have hsq : avg d l β (fun σ => (D_err σ) ^ 2) ≤ (2 * (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ)) ^ 2 := by
        calc avg d l β (fun σ => (D_err σ) ^ 2)
            ≤ avg d l β (fun _ => (2 * (V d l : ℝ) ^ 2 * q ^ 2 / (K : ℝ)) ^ 2) :=
              avg_mono d l β hβ _ _ fun σ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bd σ) 2
          _ = _ := avg_const d l β _
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsplit_eq : ∀ σ, F_q d l q σ - avg d l β (F_q d l q) = (RK σ - avg d l β RK) + D_err σ := by
      intro σ; dsimp only [D_err]; rw [avg_sub]; ring
    have hmink2 : Real.sqrt (avg d l β (fun σ => ((RK σ - avg d l β RK) + D_err σ) ^ 2)) ≤
        Real.sqrt (avg d l β (fun σ => (RK σ - avg d l β RK) ^ 2)) +
        Real.sqrt (avg d l β (fun σ => (D_err σ) ^ 2)) := by
      have h := avg_minkowski_finset d l hβ ({0, 1} : Finset ℕ)
        (fun i σ => if i = 0 then RK σ - avg d l β RK else D_err σ)
      simpa using h
    simp_rw [hsplit_eq]
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_goal 2
  rw [Real.sq_sqrt (avg_nonneg d l hβ fun _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg hq0.le hVpos.le)] at hsq
  linarith

end SmoothedCycleCountAndVariance

section ExactSwapIdentity

/-- `F_q d l q σ` equals the sum over distinct cycles `C ∈ permCycles σ` of `1 - (1 - q)^|C|`. -/
lemma F_q_eq_sum_permCycles (d l : ℕ) (q : ℝ) (σ : Equiv.Perm (X d l)) :
    F_q d l q σ = ∑ C ∈ permCycles σ, (1 - (1 - q) ^ C.card) := by
  unfold F_q
  have hfib : ∑ x : X d l, (1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ) =
      ∑ C ∈ permCycles σ, ∑ x ∈ C, (1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ) := by
    have hpart : (univ : Finset (X d l)) = (permCycles σ).biUnion id := by
      ext x; simp only [mem_univ, mem_biUnion, id, true_iff]
      exact ⟨cycleFinset σ x, mem_image.mpr ⟨x, mem_univ x, rfl⟩, mem_cycleFinset_self σ x⟩
    conv_lhs => rw [hpart]
    exact Finset.sum_biUnion fun C₁ hC₁ C₂ hC₂ hne => by
      rcases mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
      rcases mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
      dsimp only [Function.onFun, id]
      rw [Finset.disjoint_left]; intro y hy1 hy2
      exact hne ((cycleFinset_eq_of_mem σ hy1).symm.trans (cycleFinset_eq_of_mem σ hy2))
  rw [hfib]
  apply Finset.sum_congr rfl; intro C hC
  have hCpos : 0 < C.card := by
    rcases mem_image.mp hC with ⟨r, _, rfl⟩
    rw [card_cycleFinset]; exact cycleLen_pos σ r
  have hterm : ∀ x ∈ C, (1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ) =
      (1 - (1 - q) ^ C.card) / (C.card : ℝ) := by
    intro x hx
    rw [len_eq_cycleLen, cycleLen_eq_card_of_mem_permCycles σ hC hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hCpos.ne')]

/-- Exact cycle-length behavior under right-multiplication by a transposition `Equiv.swap i j` (`i ≠ j`):
1. If `j ∉ cycleFinset σ i` (different cycles), the two cycles merge into a single cycle of length `len i + len j`
   and all vertices outside `cycleFinset σ i ∪ cycleFinset σ j` keep the same cycle length.
2. If `j ∈ cycleFinset σ i` (same cycle), with `h₁ = hitStepsTo σ {j} i` and `h₂ = hitStepsTo σ {i} j`,
   we have `h₁ ≥ 1`, `h₂ ≥ 1`, `h₁ + h₂ = len i`, `cycleFinset σ i` splits into two disjoint cycles of lengths
   `h₁` (containing `j`) and `h₂` (containing `i`), and all vertices outside `cycleFinset σ i` keep the same length! -/
private lemma len_mul_swap_outside {d l : ℕ} (σ : Equiv.Perm (X d l)) {i j x : X d l}
    (hxi : x ∉ cycleFinset σ i) (hxj : x ∉ cycleFinset σ j) :
    len d l (σ * Equiv.swap i j) x = len d l σ x := by
  set τ := σ * Equiv.swap i j
  have hiter : ∀ k : ℕ, (τ : X d l → X d l)^[k] x = (σ : X d l → X d l)^[k] x := by
    intro k; induction k with
    | zero => rfl
    | succ k' ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hmem : (σ : X d l → X d l)^[k'] x ∈ cycleFinset σ x :=
        (mem_cycleFinset_iff_exists_iterate σ x _).mpr ⟨k', rfl⟩
      have hnei : (σ : X d l → X d l)^[k'] x ≠ i := fun h =>
        hxi ((cycleFinset_eq_of_mem σ (h ▸ hmem)).symm ▸ mem_cycleFinset_self σ x)
      have hnej : (σ : X d l → X d l)^[k'] x ≠ j := fun h =>
        hxj ((cycleFinset_eq_of_mem σ (h ▸ hmem)).symm ▸ mem_cycleFinset_self σ x)
      simp [τ, Equiv.swap_apply_of_ne_of_ne hnei hnej]
  obtain ⟨hpos1, _, hit1, hmin1⟩ := len_spec d l σ x
  obtain ⟨hpos2, _, hit2, hmin2⟩ := len_spec d l τ x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin1 (len d l τ x) hpos2 hlt (by rw [← hiter]; exact hit2)
  · exact hmin2 (len d l σ x) hpos1 hgt (by rw [hiter]; exact hit1)

private lemma hitSteps_sameCycle_spec {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {i j : α} (hij : i ≠ j) (hmem : j ∈ cycleFinset σ i) :
    let h₁ := hitStepsTo σ {j} i
    let h₂ := hitStepsTo σ {i} j
    1 ≤ h₁ ∧ 1 ≤ h₂ ∧ h₁ + h₂ = cycleLen σ i ∧
    (σ : α → α)^[h₁] i = j ∧ (σ : α → α)^[h₂] j = i ∧
    (∀ t, 0 < t → t < h₁ → (σ : α → α)^[t] i ≠ i ∧ (σ : α → α)^[t] i ≠ j) ∧
    (∀ t, 0 < t → t < h₂ → (σ : α → α)^[t] j ≠ i ∧ (σ : α → α)^[t] j ≠ j) := by
  intro h₁ h₂
  have hex1 : ∃ k : ℕ, (σ : α → α)^[k] i ∈ ({j} : Finset α) := by
    rcases (mem_cycleFinset_iff_exists_iterate σ i j).mp hmem with ⟨k, hk⟩
    exact ⟨k, mem_singleton.mpr hk⟩
  have himem : i ∈ cycleFinset σ j := by
    rw [cycleFinset_eq_of_mem σ hmem]; exact mem_cycleFinset_self σ i
  have hex2 : ∃ k : ℕ, (σ : α → α)^[k] j ∈ ({i} : Finset α) := by
    rcases (mem_cycleFinset_iff_exists_iterate σ j i).mp himem with ⟨k, hk⟩
    exact ⟨k, mem_singleton.mpr hk⟩
  have hh1_eq : h₁ = Nat.find hex1 := by unfold h₁ hitStepsTo; rw [dif_pos hex1]
  have hh2_eq : h₂ = Nat.find hex2 := by unfold h₂ hitStepsTo; rw [dif_pos hex2]
  have h1_hit : (σ : α → α)^[h₁] i = j := by rw [hh1_eq]; exact mem_singleton.mp (Nat.find_spec hex1)
  have h2_hit : (σ : α → α)^[h₂] j = i := by rw [hh2_eq]; exact mem_singleton.mp (Nat.find_spec hex2)
  have h1_pos : 1 ≤ h₁ := by
    by_contra h0; push Not at h0
    have hz : h₁ = 0 := by omega
    rw [hz, Function.iterate_zero_apply] at h1_hit; exact hij h1_hit
  have h2_pos : 1 ≤ h₂ := by
    by_contra h0; push Not at h0
    have hz : h₂ = 0 := by omega
    rw [hz, Function.iterate_zero_apply] at h2_hit; exact hij h2_hit.symm
  have h1_lt : h₁ < cycleLen σ i := by
    have hmod : (σ : α → α)^[h₁ % cycleLen σ i] i = j := by
      rw [iterate_mod_cycleLen σ i h₁]; exact h1_hit
    have hle : Nat.find hex1 ≤ h₁ % cycleLen σ i := Nat.find_min' hex1 (mem_singleton.mpr hmod)
    rw [← hh1_eq] at hle
    have hlt := Nat.mod_lt h₁ (cycleLen_pos σ i)
    omega
  have h2_lt : h₂ < cycleLen σ j := by
    have hmod : (σ : α → α)^[h₂ % cycleLen σ j] j = i := by
      rw [iterate_mod_cycleLen σ j h₂]; exact h2_hit
    have hle : Nat.find hex2 ≤ h₂ % cycleLen σ j := Nat.find_min' hex2 (mem_singleton.mpr hmod)
    rw [← hh2_eq] at hle
    have hlt := Nat.mod_lt h₂ (cycleLen_pos σ j)
    omega
  have hlen_eq : cycleLen σ j = cycleLen σ i := by
    rw [← card_cycleFinset, ← card_cycleFinset, cycleFinset_eq_of_mem σ hmem]
  have hsum_eq : h₁ + h₂ = cycleLen σ i := by
    have hper : (σ : α → α)^[h₁ + h₂] i = i := by
      rw [add_comm, Function.iterate_add_apply, h1_hit, h2_hit]
    have hdvd : cycleLen σ i ∣ (h₁ + h₂) := Function.IsPeriodicPt.minimalPeriod_dvd hper
    rcases hdvd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h0; push Not at h0
      have hq0 : q = 0 := by omega
      subst hq0; omega
    have hq2 : q < 2 := by
      by_contra hge; push Not at hge
      nlinarith
    have hqeq : q = 1 := by omega
    subst hqeq; omega
  have h1_av : ∀ t, 0 < t → t < h₁ → (σ : α → α)^[t] i ≠ i ∧ (σ : α → α)^[t] i ≠ j := by
    intro t ht0 ht1
    refine ⟨?_, fun h => Nat.find_min hex1 (by omega : t < Nat.find hex1) (mem_singleton.mpr h)⟩
    intro hi_eq
    have hinj := iterate_injOn_range_cycleLen σ i
    have h0eq : t = 0 := hinj (by simp; omega) (by simp [cycleLen_pos σ i]) (by simpa using hi_eq)
    omega
  have h2_av : ∀ t, 0 < t → t < h₂ → (σ : α → α)^[t] j ≠ i ∧ (σ : α → α)^[t] j ≠ j := by
    intro t ht0 ht1
    refine ⟨fun h => Nat.find_min hex2 (by omega : t < Nat.find hex2) (mem_singleton.mpr h), ?_⟩
    intro hj_eq
    have hinj := iterate_injOn_range_cycleLen σ j
    have h0eq : t = 0 := hinj (by simp; omega) (by simp [cycleLen_pos σ j]) (by simpa using hj_eq)
    omega
  exact ⟨h1_pos, h2_pos, hsum_eq, h1_hit, h2_hit, h1_av, h2_av⟩

private lemma split_cycle_under_swap {d l : ℕ} (σ : Equiv.Perm (X d l)) {i j : X d l}
    (hij : i ≠ j) (hmem : j ∈ cycleFinset σ i) :
    let τ := σ * Equiv.swap i j
    let h₁ := hitStepsTo σ {j} i
    let h₂ := hitStepsTo σ {i} j
    len d l τ j = h₁ ∧ len d l τ i = h₂ ∧
    Disjoint (cycleFinset τ j) (cycleFinset τ i) ∧
    cycleFinset τ j ∪ cycleFinset τ i = cycleFinset σ i := by
  intro τ h₁ h₂
  obtain ⟨h1_pos, h2_pos, hsum, h1_hit, h2_hit, h1_av, h2_av⟩ := hitSteps_sameCycle_spec σ hij hmem
  have hiter_j : ∀ t, 1 ≤ t → t ≤ h₁ → (τ : X d l → X d l)^[t] j = (σ : X d l → X d l)^[t] i := by
    intro t ht1 hth; induction t with
    | zero => omega
    | succ t' ih =>
      by_cases ht0 : t' = 0
      · subst ht0; simp [τ]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega) (by omega)]
        have hav := h1_av t' (by omega) (by omega)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hav.1 hav.2]
  have hiter_i : ∀ t, 1 ≤ t → t ≤ h₂ → (τ : X d l → X d l)^[t] i = (σ : X d l → X d l)^[t] j := by
    intro t ht1 hth; induction t with
    | zero => omega
    | succ t' ih =>
      by_cases ht0 : t' = 0
      · subst ht0; simp [τ]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega) (by omega)]
        have hav := h2_av t' (by omega) (by omega)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hav.1 hav.2]
  have hlen_j : len d l τ j = h₁ := by
    obtain ⟨hp, _, hit, hmin⟩ := len_spec d l τ j
    have hhit1 : (τ : X d l → X d l)^[h₁] j = j := by rw [hiter_j h₁ h1_pos le_rfl, h1_hit]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hiter_j (len d l τ j) hp hlt.le
      rw [hit] at this; exact (h1_av (len d l τ j) hp hlt).2 this.symm
    · exact hmin h₁ h1_pos hgt hhit1
  have hlen_i : len d l τ i = h₂ := by
    obtain ⟨hp, _, hit, hmin⟩ := len_spec d l τ i
    have hhit2 : (τ : X d l → X d l)^[h₂] i = i := by rw [hiter_i h₂ h2_pos le_rfl, h2_hit]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hiter_i (len d l τ i) hp hlt.le
      rw [hit] at this; exact (h2_av (len d l τ i) hp hlt).1 this.symm
    · exact hmin h₂ h2_pos hgt hhit2
  have hsub_j : cycleFinset τ j ⊆ cycleFinset σ i := by
    intro y hy
    rcases (mem_cycleFinset_iff_exists_iterate τ j y).mp hy with ⟨k, rfl⟩
    rw [← iterate_mod_cycleLen τ j k]
    set t := k % cycleLen τ j
    have ht_lt : t < h₁ := by rw [← hlen_j, len_eq_cycleLen]; exact Nat.mod_lt k (cycleLen_pos τ j)
    by_cases ht0 : t = 0
    · rw [ht0, Function.iterate_zero_apply]; exact hmem
    · rw [hiter_j t (by omega) ht_lt.le]
      exact (mem_cycleFinset_iff_exists_iterate σ i _).mpr ⟨t, rfl⟩
  have hsub_i : cycleFinset τ i ⊆ cycleFinset σ i := by
    intro y hy
    rcases (mem_cycleFinset_iff_exists_iterate τ i y).mp hy with ⟨k, rfl⟩
    rw [← iterate_mod_cycleLen τ i k]
    set t := k % cycleLen τ i
    have ht_lt : t < h₂ := by rw [← hlen_i, len_eq_cycleLen]; exact Nat.mod_lt k (cycleLen_pos τ i)
    by_cases ht0 : t = 0
    · rw [ht0, Function.iterate_zero_apply]; exact mem_cycleFinset_self σ i
    · rw [hiter_i t (by omega) ht_lt.le]
      rw [← cycleFinset_eq_of_mem σ hmem]
      exact (mem_cycleFinset_iff_exists_iterate σ j _).mpr ⟨t, rfl⟩
  have hdisj : Disjoint (cycleFinset τ j) (cycleFinset τ i) := by
    rw [Finset.disjoint_left]; intro y hyj hyi
    have heq : cycleFinset τ j = cycleFinset τ i :=
      (cycleFinset_eq_of_mem τ hyj).symm.trans (cycleFinset_eq_of_mem τ hyi)
    have him : i ∈ cycleFinset τ j := heq ▸ mem_cycleFinset_self τ i
    rcases (mem_cycleFinset_iff_exists_iterate τ j i).mp him with ⟨k, hk⟩
    rw [← iterate_mod_cycleLen τ j k] at hk
    set t := k % cycleLen τ j
    have ht_lt : t < h₁ := by rw [← hlen_j, len_eq_cycleLen]; exact Nat.mod_lt k (cycleLen_pos τ j)
    by_cases ht0 : t = 0
    · rw [ht0, Function.iterate_zero_apply] at hk; exact hij hk.symm
    · rw [hiter_j t (by omega) ht_lt.le] at hk
      exact (h1_av t (by omega) ht_lt).1 hk
  have hunion : cycleFinset τ j ∪ cycleFinset τ i = cycleFinset σ i := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hsub_j hsub_i)
    rw [Finset.card_union_of_disjoint hdisj, card_cycleFinset, card_cycleFinset, card_cycleFinset,
      ← len_eq_cycleLen d l τ j, ← len_eq_cycleLen d l τ i, hlen_j, hlen_i, hsum]
  exact ⟨hlen_j, hlen_i, hdisj, hunion⟩

private lemma F_q_swap_sameCycle {d l : ℕ} {q : ℝ} (σ : Equiv.Perm (X d l)) {i j : X d l}
    (hij : i ≠ j) (hmem : j ∈ cycleFinset σ i) :
    F_q d l q (σ * Equiv.swap i j) - F_q d l q σ =
      (1 - (1 - q) ^ hitStepsTo σ {j} i) * (1 - (1 - q) ^ hitStepsTo σ {i} j) := by
  set τ := σ * Equiv.swap i j
  set h₁ := hitStepsTo σ {j} i
  set h₂ := hitStepsTo σ {i} j
  obtain ⟨h1_pos, h2_pos, hsum, _, _, _, _⟩ := hitSteps_sameCycle_spec σ hij hmem
  obtain ⟨hlen_j, hlen_i, hdisj, hunion⟩ := split_cycle_under_swap σ hij hmem
  set C := cycleFinset σ i
  have hC_card : C.card = h₁ + h₂ := by rw [card_cycleFinset]; exact hsum.symm
  have hdiff_F : F_q d l q τ - F_q d l q σ =
      (∑ x ∈ C, (1 - (1 - q) ^ len d l τ x) / (len d l τ x : ℝ)) -
      (∑ x ∈ C, (1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ)) := by
    unfold F_q
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm; apply Finset.sum_subset (subset_univ C)
    intro x _ hxC
    have hxi : x ∉ cycleFinset σ i := hxC
    have hxj : x ∉ cycleFinset σ j := by rwa [cycleFinset_eq_of_mem σ hmem]
    rw [len_mul_swap_outside σ hxi hxj, sub_self]
  rw [hdiff_F]
  have hsum_τ : ∑ x ∈ C, (1 - (1 - q) ^ len d l τ x) / (len d l τ x : ℝ) =
      (1 - (1 - q) ^ h₁) + (1 - (1 - q) ^ h₂) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ cycleFinset τ j, (1 - (1 - q) ^ len d l τ x) / (len d l τ x : ℝ) = 1 - (1 - q) ^ h₁ := by
      have hconst : ∀ x ∈ cycleFinset τ j,
          (1 - (1 - q) ^ len d l τ x) / (len d l τ x : ℝ) = (1 - (1 - q) ^ h₁) / (h₁ : ℝ) := by
        intro x hx
        have hlenx : len d l τ x = h₁ := by
          rw [len_eq_cycleLen, ← card_cycleFinset, cycleFinset_eq_of_mem τ hx, card_cycleFinset, ← len_eq_cycleLen, hlen_j]
        rw [hlenx]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_cycleFinset, ← len_eq_cycleLen, hlen_j,
        nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have h2 : ∑ x ∈ cycleFinset τ i, (1 - (1 - q) ^ len d l τ x) / (len d l τ x : ℝ) = 1 - (1 - q) ^ h₂ := by
      have hconst : ∀ x ∈ cycleFinset τ i,
          (1 - (1 - q) ^ len d l τ x) / (len d l τ x : ℝ) = (1 - (1 - q) ^ h₂) / (h₂ : ℝ) := by
        intro x hx
        have hlenx : len d l τ x = h₂ := by
          rw [len_eq_cycleLen, ← card_cycleFinset, cycleFinset_eq_of_mem τ hx, card_cycleFinset, ← len_eq_cycleLen, hlen_i]
        rw [hlenx]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_cycleFinset, ← len_eq_cycleLen, hlen_i,
        nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    rw [h1, h2]
  have hsum_σ : ∑ x ∈ C, (1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ) = 1 - (1 - q) ^ (h₁ + h₂) := by
    have hconst : ∀ x ∈ C,
        (1 - (1 - q) ^ len d l σ x) / (len d l σ x : ℝ) = (1 - (1 - q) ^ (h₁ + h₂)) / ((h₁ + h₂ : ℕ) : ℝ) := by
      intro x hx
      have hlenx : len d l σ x = h₁ + h₂ := by
        rw [len_eq_cycleLen, ← card_cycleFinset, cycleFinset_eq_of_mem σ hx, hC_card]
      rw [hlenx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hC_card, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rw [hsum_τ, hsum_σ, pow_add]; ring

private lemma F_q_swap_diffCycle {d l : ℕ} {q : ℝ} (σ : Equiv.Perm (X d l)) {i j : X d l}
    (hij : i ≠ j) (hnot : j ∉ cycleFinset σ i) :
    F_q d l q (σ * Equiv.swap i j) - F_q d l q σ =
      -((1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j)) := by
  set τ := σ * Equiv.swap i j
  have hτ_inv : τ * Equiv.swap i j = σ := by simp [τ, mul_assoc]
  -- Under `τ`, `i` and `j` lie in the SAME cycle with `hitStepsTo τ {j} i = len σ j` and `hitStepsTo τ {i} j = len σ i`!
  have hdisj : Disjoint (cycleFinset σ i) (cycleFinset σ j) := by
    rw [Finset.disjoint_left]; intro y hyi hyj
    exact hnot ((cycleFinset_eq_of_mem σ hyi).symm.trans (cycleFinset_eq_of_mem σ hyj) ▸ mem_cycleFinset_self σ j)
  have hiter_i : ∀ t, 1 ≤ t → t ≤ len d l σ j → (τ : X d l → X d l)^[t] i = (σ : X d l → X d l)^[t] j := by
    intro t ht1 htle; induction t with
    | zero => omega
    | succ t' ih =>
      by_cases ht0 : t' = 0
      · subst ht0; simp [τ]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega) (by omega)]
        have hmem_j : (σ : X d l → X d l)^[t'] j ∈ cycleFinset σ j :=
          (mem_cycleFinset_iff_exists_iterate σ j _).mpr ⟨t', rfl⟩
        have hnei : (σ : X d l → X d l)^[t'] j ≠ i := fun h =>
          Finset.disjoint_left.mp hdisj (mem_cycleFinset_self σ i) (h ▸ hmem_j)
        have hnej : (σ : X d l → X d l)^[t'] j ≠ j := fun h =>
          (len_spec d l σ j).2.2.2 t' (by omega) (by omega) h
        simp [τ, Equiv.swap_apply_of_ne_of_ne hnei hnej]
  have hiter_j : ∀ t, 1 ≤ t → t ≤ len d l σ i → (τ : X d l → X d l)^[t] j = (σ : X d l → X d l)^[t] i := by
    intro t ht1 htle; induction t with
    | zero => omega
    | succ t' ih =>
      by_cases ht0 : t' = 0
      · subst ht0; simp [τ]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega) (by omega)]
        have hmem_i : (σ : X d l → X d l)^[t'] i ∈ cycleFinset σ i :=
          (mem_cycleFinset_iff_exists_iterate σ i _).mpr ⟨t', rfl⟩
        have hnej : (σ : X d l → X d l)^[t'] i ≠ j := fun h =>
          Finset.disjoint_left.mp hdisj (h ▸ hmem_i) (mem_cycleFinset_self σ j)
        have hnei : (σ : X d l → X d l)^[t'] i ≠ i := fun h =>
          (len_spec d l σ i).2.2.2 t' (by omega) (by omega) h
        simp [τ, Equiv.swap_apply_of_ne_of_ne hnei hnej]
  have hsame_τ : j ∈ cycleFinset τ i := by
    refine (mem_cycleFinset_iff_exists_iterate τ i j).mpr ⟨len d l σ j, ?_⟩
    rw [hiter_i (len d l σ j) (len_spec d l σ j).1 le_rfl]
    exact (len_spec d l σ j).2.2.1
  have hstep1 : hitStepsTo τ {j} i = len d l σ j := by
    have hex : ∃ k : ℕ, (τ : X d l → X d l)^[k] i ∈ ({j} : Finset (X d l)) :=
      ⟨len d l σ j, mem_singleton.mpr (by rw [hiter_i _ (len_spec d l σ j).1 le_rfl]; exact (len_spec d l σ j).2.2.1)⟩
    unfold hitStepsTo; rw [dif_pos hex]
    apply le_antisymm
    · exact Nat.find_min' hex (mem_singleton.mpr (by rw [hiter_i _ (len_spec d l σ j).1 le_rfl]; exact (len_spec d l σ j).2.2.1))
    · by_contra hlt; push Not at hlt
      have hhit := mem_singleton.mp (Nat.find_spec hex)
      by_cases hz : Nat.find hex = 0
      · rw [hz, Function.iterate_zero_apply] at hhit; exact hij hhit
      · rw [hiter_i (Nat.find hex) (by omega) hlt.le] at hhit
        exact (len_spec d l σ j).2.2.2 (Nat.find hex) (by omega) hlt hhit
  have hstep2 : hitStepsTo τ {i} j = len d l σ i := by
    have hex : ∃ k : ℕ, (τ : X d l → X d l)^[k] j ∈ ({i} : Finset (X d l)) :=
      ⟨len d l σ i, mem_singleton.mpr (by rw [hiter_j _ (len_spec d l σ i).1 le_rfl]; exact (len_spec d l σ i).2.2.1)⟩
    unfold hitStepsTo; rw [dif_pos hex]
    apply le_antisymm
    · exact Nat.find_min' hex (mem_singleton.mpr (by rw [hiter_j _ (len_spec d l σ i).1 le_rfl]; exact (len_spec d l σ i).2.2.1))
    · by_contra hlt; push Not at hlt
      have hhit := mem_singleton.mp (Nat.find_spec hex)
      by_cases hz : Nat.find hex = 0
      · rw [hz, Function.iterate_zero_apply] at hhit; exact hij hhit.symm
      · rw [hiter_j (Nat.find hex) (by omega) hlt.le] at hhit
        exact (len_spec d l σ i).2.2.2 (Nat.find hex) (by omega) hlt hhit
  have hrev := F_q_swap_sameCycle (q := q) τ hij hsame_τ
  rw [hτ_inv, hstep1, hstep2] at hrev
  linarith

/-- Exact pointwise swap identity + boundedness `|F_q (σ * swap i j) - F_q σ| ≤ 1` for all `i ≠ j`! -/
theorem F_q_swap_identity {d l : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : Equiv.Perm (X d l)) {i j : X d l} (hij : i ≠ j) :
    (F_q d l q (σ * Equiv.swap i j) - F_q d l q σ) +
      (∑ ξ : SoftCfg d l, softWeight d l q ξ *
        (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0)) =
      (if j ∈ cycleFinset σ i then (2 : ℝ) else 0) -
        hitWeightTo σ {j} (1 - q) i - hitWeightTo σ {i} (1 - q) j ∧
    |F_q d l q (σ * Equiv.swap i j) - F_q d l q σ| ≤ 1 := by
  -- Compute `∑ ξ, softWeight * 1_{i ∉ blocked ∧ j ∉ blocked}` by inclusion-exclusion:
  have hact_eq : (∑ ξ : SoftCfg d l, softWeight d l q ξ *
        (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0)) =
      1 - (1 - q) ^ len d l σ i - (1 - q) ^ len d l σ j +
        (if j ∈ cycleFinset σ i then (1 - q) ^ len d l σ i else (1 - q) ^ (len d l σ i + len d l σ j)) := by
    have hpt : ∀ ξ : SoftCfg d l,
        (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0) =
        1 - (if ({i} : Finset (X d l)) ⊆ blockedSeam d l σ ξ then 1 else 0)
          - (if ({j} : Finset (X d l)) ⊆ blockedSeam d l σ ξ then 1 else 0)
          + (if ({i, j} : Finset (X d l)) ⊆ blockedSeam d l σ ξ then 1 else 0) := by
      intro ξ
      by_cases hi : i ∈ blockedSeam d l σ ξ <;> by_cases hj : j ∈ blockedSeam d l σ ξ <;>
        simp [Finset.insert_subset_iff, hi, hj]
    simp_rw [hpt, mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_softWeight_eq_one, mul_ite, mul_one, mul_zero]
    have hsub1 : ∀ x : X d l, (∑ ξ : SoftCfg d l, if ({x} : Finset (X d l)) ⊆ blockedSeam d l σ ξ then softWeight d l q ξ else 0) =
        (1 - q) ^ len d l σ x := fun x => by
      rw [sum_softWeight_subset_blockedSeam]
      have hfilt : (permCycles σ).filter (fun C => ¬ Disjoint C ({x} : Finset (X d l))) = {cycleFinset σ x} := by
        ext C; simp only [mem_filter, mem_singleton, Finset.not_disjoint_iff]
        constructor
        · rintro ⟨hC, y, hyC, rfl⟩
          rcases mem_image.mp hC with ⟨r, _, rfl⟩
          exact (cycleFinset_eq_of_mem σ hyC).symm
        · rintro rfl; exact ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩, x, mem_cycleFinset_self σ x, rfl⟩
      rw [hfilt, Finset.prod_singleton, card_cycleFinset, len_eq_cycleLen]
    have hsub2 : (∑ ξ : SoftCfg d l, if ({i, j} : Finset (X d l)) ⊆ blockedSeam d l σ ξ then softWeight d l q ξ else 0) =
        if j ∈ cycleFinset σ i then (1 - q) ^ len d l σ i else (1 - q) ^ (len d l σ i + len d l σ j) := by
      rw [sum_softWeight_subset_blockedSeam]
      by_cases hsame : j ∈ cycleFinset σ i
      · rw [if_pos hsame]
        have hfilt : (permCycles σ).filter (fun C => ¬ Disjoint C ({i, j} : Finset (X d l))) = {cycleFinset σ i} := by
          ext C; simp only [mem_filter, mem_singleton, Finset.not_disjoint_iff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hC, y, hyC, rfl | rfl⟩
            · rcases mem_image.mp hC with ⟨r, _, rfl⟩; exact (cycleFinset_eq_of_mem σ hyC).symm
            · rcases mem_image.mp hC with ⟨r, _, rfl⟩
              exact (cycleFinset_eq_of_mem σ hyC).symm.trans (cycleFinset_eq_of_mem σ hsame)
          · rintro rfl; exact ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, i, mem_cycleFinset_self σ i, Or.inl rfl⟩
        rw [hfilt, Finset.prod_singleton, card_cycleFinset, len_eq_cycleLen]
      · rw [if_neg hsame]
        have hneC : cycleFinset σ i ≠ cycleFinset σ j := fun h => hsame (h ▸ mem_cycleFinset_self σ j)
        have hfilt : (permCycles σ).filter (fun C => ¬ Disjoint C ({i, j} : Finset (X d l))) =
            {cycleFinset σ i, cycleFinset σ j} := by
          ext C; simp only [mem_filter, mem_insert, mem_singleton, Finset.not_disjoint_iff]
          constructor
          · rintro ⟨hC, y, hyC, rfl | rfl⟩
            · rcases mem_image.mp hC with ⟨r, _, rfl⟩; exact Or.inl (cycleFinset_eq_of_mem σ hyC).symm
            · rcases mem_image.mp hC with ⟨r, _, rfl⟩; exact Or.inr (cycleFinset_eq_of_mem σ hyC).symm
          · rintro (rfl | rfl)
            · exact ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, i, mem_cycleFinset_self σ i, Or.inl rfl⟩
            · exact ⟨mem_image.mpr ⟨j, mem_univ j, rfl⟩, j, mem_cycleFinset_self σ j, Or.inr rfl⟩
        rw [hfilt, Finset.prod_pair hneC, card_cycleFinset, card_cycleFinset, ← len_eq_cycleLen, ← len_eq_cycleLen, pow_add]
    rw [hsub1 i, hsub1 j, hsub2]
  rw [hact_eq]
  have ha0 : 0 ≤ 1 - q := by linarith
  have ha1 : 1 - q ≤ 1 := by linarith
  by_cases hsame : j ∈ cycleFinset σ i
  · have hswap := F_q_swap_sameCycle (q := q) σ hij hsame
    obtain ⟨_, _, hsum, _, _, _, _⟩ := hitSteps_sameCycle_spec σ hij hsame
    have hleni : len d l σ i = hitStepsTo σ {j} i + hitStepsTo σ {i} j := by rw [len_eq_cycleLen]; exact hsum.symm
    have hlenj : len d l σ j = len d l σ i := by
      rw [len_eq_cycleLen, len_eq_cycleLen, ← card_cycleFinset, ← card_cycleFinset, cycleFinset_eq_of_mem σ hsame]
    have hhit1 : hitWeightTo σ {j} (1 - q) i = (1 - q) ^ hitStepsTo σ {j} i := by
      unfold hitWeightTo
      have hex : ∃ k : ℕ, (σ : X d l → X d l)^[k] i ∈ ({j} : Finset (X d l)) := by
        rcases (mem_cycleFinset_iff_exists_iterate σ i j).mp hsame with ⟨k, hk⟩; exact ⟨k, mem_singleton.mpr hk⟩
      rw [if_pos hex]
    have hhit2 : hitWeightTo σ {i} (1 - q) j = (1 - q) ^ hitStepsTo σ {i} j := by
      unfold hitWeightTo
      have him : i ∈ cycleFinset σ j := by rw [cycleFinset_eq_of_mem σ hsame]; exact mem_cycleFinset_self σ i
      have hex : ∃ k : ℕ, (σ : X d l → X d l)^[k] j ∈ ({i} : Finset (X d l)) := by
        rcases (mem_cycleFinset_iff_exists_iterate σ j i).mp him with ⟨k, hk⟩; exact ⟨k, mem_singleton.mpr hk⟩
      rw [if_pos hex]
    rw [if_pos hsame, if_pos hsame, hswap, hlenj, hleni, hhit1, hhit2, pow_add]
    refine ⟨by ring, ?_⟩
    have h1 : 0 ≤ 1 - (1 - q) ^ hitStepsTo σ {j} i := by linarith [pow_le_one₀ ha0 ha1 (n := hitStepsTo σ {j} i)]
    have h2 : 0 ≤ 1 - (1 - q) ^ hitStepsTo σ {i} j := by linarith [pow_le_one₀ ha0 ha1 (n := hitStepsTo σ {i} j)]
    have h1' : 1 - (1 - q) ^ hitStepsTo σ {j} i ≤ 1 := by linarith [pow_nonneg ha0 (hitStepsTo σ {j} i)]
    have h2' : 1 - (1 - q) ^ hitStepsTo σ {i} j ≤ 1 := by linarith [pow_nonneg ha0 (hitStepsTo σ {i} j)]
    rw [abs_of_nonneg (mul_nonneg h1 h2)]
    exact mul_le_one₀ h1' h2 h2'
  · have hswap := F_q_swap_diffCycle (q := q) σ hij hsame
    have hhit1 : hitWeightTo σ {j} (1 - q) i = 0 := by
      unfold hitWeightTo; apply if_neg; rintro ⟨k, hk⟩
      exact hsame ((mem_cycleFinset_iff_exists_iterate σ i j).mpr ⟨k, mem_singleton.mp hk⟩)
    have hhit2 : hitWeightTo σ {i} (1 - q) j = 0 := by
      unfold hitWeightTo; apply if_neg; rintro ⟨k, hk⟩
      have him : i ∈ cycleFinset σ j := (mem_cycleFinset_iff_exists_iterate σ j i).mpr ⟨k, mem_singleton.mp hk⟩
      exact hsame ((cycleFinset_eq_of_mem σ him).symm ▸ mem_cycleFinset_self σ j)
    rw [if_neg hsame, if_neg hsame, hswap, hhit1, hhit2, pow_add]
    refine ⟨by ring, ?_⟩
    have h1 : 0 ≤ 1 - (1 - q) ^ len d l σ i := by linarith [pow_le_one₀ ha0 ha1 (n := len d l σ i)]
    have h2 : 0 ≤ 1 - (1 - q) ^ len d l σ j := by linarith [pow_le_one₀ ha0 ha1 (n := len d l σ j)]
    have h1' : 1 - (1 - q) ^ len d l σ i ≤ 1 := by linarith [pow_nonneg ha0 (len d l σ i)]
    have h2' : 1 - (1 - q) ^ len d l σ j ≤ 1 := by linarith [pow_nonneg ha0 (len d l σ j)]
    rw [abs_neg, abs_of_nonneg (mul_nonneg h1 h2)]
    exact mul_le_one₀ h1' h2 h2'

lemma F_q_translate (d l : ℕ) (q : ℝ) (z : X d l) (σ : Equiv.Perm (X d l)) :
    F_q d l q ((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹) = F_q d l q σ := by
  unfold F_q
  rw [← Equiv.sum_comp (Equiv.addRight z)]
  apply Finset.sum_congr rfl; intro x _
  have hlen : len d l ((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹) ((Equiv.addRight z) x) = len d l σ x := by
    have hiter : ∀ k : ℕ, (((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k] ((Equiv.addRight z) x) =
        (Equiv.addRight z) ((σ : X d l → X d l)^[k] x) := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
    obtain ⟨hp1, _, hit1, hmin1⟩ := len_spec d l σ x
    obtain ⟨hp2, _, hit2, hmin2⟩ := len_spec d l ((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹) ((Equiv.addRight z) x)
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin1 _ hp2 hlt ((Equiv.addRight z).injective (by rw [← hiter]; exact hit2))
    · exact hmin2 _ hp1 hgt (by rw [hiter, hit1])
  rw [hlen]

end ExactSwapIdentity

section SeqAvgCauchySchwarz

/-- Cauchy-Schwarz inequality for bounded observables under `seqAvg`! -/
theorem seqAvg_cs_sq (d l : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (φ ψ : ∀ n : ℕ, (Fin n → E d l) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ n e, |φ n e| ≤ B) (hψ : ∀ n e, |ψ n e| ≤ B) :
    (seqAvg d l u (fun n e => φ n e * ψ n e)) ^ 2 ≤
      seqAvg d l u (fun n e => (φ n e) ^ 2) * seqAvg d l u (fun n e => (ψ n e) ^ 2) := by
  have hφ2 : ∀ n e, |(φ n e) ^ 2| ≤ B ^ 2 := fun n e => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ n e) 2
  have hψ2 : ∀ n e, |(ψ n e) ^ 2| ≤ B ^ 2 := fun n e => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ n e) 2
  have hφψ : ∀ n e, |φ n e * ψ n e| ≤ B ^ 2 := fun n e => by
    rw [abs_mul, sq]; exact mul_le_mul (hφ n e) (hψ n e) (abs_nonneg _) hB
  set A := seqAvg d l u (fun n e => (φ n e) ^ 2)
  set C := seqAvg d l u (fun n e => (ψ n e) ^ 2)
  set M := seqAvg d l u (fun n e => φ n e * ψ n e)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * M * t + C := by
    intro t
    have hnn : 0 ≤ seqAvg d l u (fun n e => (t * φ n e + ψ n e) ^ 2) := by
      have h0 := seqAvg_const d l u 0
      rw [← h0]
      exact seqAvg_le_seqAvg d l hu (B := (|t| * B + B) ^ 2) (sq_nonneg _)
        (fun _ _ => by simp; positivity)
        (fun n e => by
          rw [abs_pow]; apply pow_le_pow_left₀ (abs_nonneg _)
          calc |t * φ n e + ψ n e| ≤ |t * φ n e| + |ψ n e| := abs_add_le _ _
            _ = |t| * |φ n e| + |ψ n e| := by rw [abs_mul]
            _ ≤ |t| * B + B := by exact add_le_add (mul_le_mul_of_nonneg_left (hφ n e) (abs_nonneg t)) (hψ n e))
        (fun _ _ => sq_nonneg _)
    have hexp : seqAvg d l u (fun n e => (t * φ n e + ψ n e) ^ 2) = A * t ^ 2 + 2 * M * t + C := by
      have hfun : (fun n e => (t * φ n e + ψ n e) ^ 2) =
          fun n e => (t ^ 2 * (φ n e) ^ 2 + (2 * t) * (φ n e * ψ n e)) + (ψ n e) ^ 2 := by
        funext n e; ring
      rw [hfun,
        seqAvg_add d l u (B := (t ^ 2 + 2 * |t| + 1) * B ^ 2) (by positivity)
          (fun n e => by
            calc |t ^ 2 * (φ n e) ^ 2 + 2 * t * (φ n e * ψ n e)|
                ≤ |t ^ 2 * (φ n e) ^ 2| + |2 * t * (φ n e * ψ n e)| := abs_add_le _ _
              _ = t ^ 2 * |(φ n e) ^ 2| + 2 * |t| * |φ n e * ψ n e| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              _ ≤ t ^ 2 * B ^ 2 + 2 * |t| * B ^ 2 := by
                  exact add_le_add (mul_le_mul_of_nonneg_left (hφ2 n e) (sq_nonneg t))
                    (mul_le_mul_of_nonneg_left (hφψ n e) (by positivity))
              _ ≤ _ := by nlinarith [sq_nonneg B])
          (fun n e => (hψ2 n e).trans (by nlinarith [sq_nonneg t, abs_nonneg t, sq_nonneg B])),
        seqAvg_add d l u (B := (t ^ 2 + 2 * |t|) * B ^ 2) (by positivity)
          (fun n e => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
            exact (mul_le_mul_of_nonneg_left (hφ2 n e) (sq_nonneg t)).trans (by nlinarith [abs_nonneg t, sq_nonneg B]))
          (fun n e => by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact (mul_le_mul_of_nonneg_left (hφψ n e) (by positivity)).trans (by nlinarith [sq_nonneg t, sq_nonneg B])),
        seqAvg_mul_const, seqAvg_mul_const]
      dsimp only [A, C, M]; ring
    linarith
  have hA_nn : 0 ≤ A := by
    have h0 := hquad 0
    have := seqAvg_le_seqAvg d l hu (B := B ^ 2) (sq_nonneg B)
      (fun _ _ => by simp; positivity) hφ2 (fun _ _ => sq_nonneg _)
    rwa [seqAvg_const] at this
  by_cases hA0 : A = 0
  · have hM0 : M = 0 := by
      by_contra hne
      have h1 := hquad (-(C + 1) / (2 * M))
      rw [hA0, zero_mul, zero_add] at h1
      have hcancel : 2 * M * (-(C + 1) / (2 * M)) = -(C + 1) := by field_simp [hne]
      linarith
    rw [hM0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h1 := hquad (-M / A)
    have hrew : A * (-M / A) ^ 2 + 2 * M * (-M / A) + C = (A * C - M ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hrew, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

end SeqAvgCauchySchwarz

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
