import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDirtyTail
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDirtyTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep

/-!
# Section 15.5: Swap Drift (Q13), Box Two-Point Identity (Q14), and Cycle-Window Bound

Pure Mathlib (finite sums + Poisson insertion + continuous-time limits):
1. `C_ins_Q13` and `drift_Fq_le_Q13` (eq Q13): translation-averaged Poisson word insertion
   + `CycleWindowPrep.var_Fq_le` (`Var(F_q) ≤ 64 * q * V`).
2. `pLr` and `two_pLr_sub_sq_Q14` (eq Q14): averaging `F_q_swap_identity` over `box d l 0 r`,
   combined with `N → ∞` limits of `BoxVarianceQ5.box_var_blockedFrac_Q5` and `box_sHit_avg_Q5`.
3. `Z_fn`, `Φ_fn`, `C_win`, and `prob_cycle_window_le`: differencing Q14 at `q₁ = 1/n` and
   `q₂ = 1/(4m)` yields `P(n ≤ len x ≤ m) ≤ C_win d β * (Φ_fn d n + m / V)`.
-/

section SwapDriftQ13

/-- Exponential insertion constant for eq (Q13). -/
noncomputable def C_ins_Q13 (d : ℕ) : ℝ :=
  70 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1

lemma C_ins_Q13_pos (d : ℕ) : 0 < C_ins_Q13 d := by
  unfold C_ins_Q13; positivity

lemma C_ins_Q13_ge_600 {d : ℕ} (hd : 3 ≤ d) : 600 ≤ C_ins_Q13 d := by
  unfold C_ins_Q13
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

private lemma seqAvg_sum {ι : Type*} [DecidableEq ι] (d l : ℕ) (t : ℝ) (s : Finset ι)
    (φ : ι → ∀ n : ℕ, (Fin n → E d l) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ a ∈ s, ∀ n e, |φ a n e| ≤ B) :
    seqAvg d l t (fun n e => ∑ a ∈ s, φ a n e) = ∑ a ∈ s, seqAvg d l t (φ a) := by
  induction s using Finset.induction_on with
  | empty => simp [seqAvg_const]
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 : ∀ n e, |φ a n e| ≤ (s'.card + 1 : ℝ) * B := fun n e =>
      (hφ a (mem_insert_self a s') n e).trans (by
        have hnn : 0 ≤ (s'.card : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
        linarith)
    have h2 : ∀ n e, |∑ b ∈ s', φ b n e| ≤ (s'.card + 1 : ℝ) * B := fun n e => by
      calc |∑ b ∈ s', φ b n e| ≤ ∑ b ∈ s', |φ b n e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ s', B := Finset.sum_le_sum fun b hb => hφ b (mem_insert_of_mem hb) n e
        _ = (s'.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s'.card + 1 : ℝ) * B := by linarith
    rw [seqAvg_add d l t (B := ((s'.card : ℝ) + 1) * B) (by positivity) h1 h2]
    congr 1
    exact ih fun b hb => hφ b (mem_insert_of_mem hb)

private lemma factorial_le_pow_self (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k' + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k') k')

private lemma ins_factor_le_exp {d r k : ℕ} (hd : 3 ≤ d) (hr2 : 2 ≤ r)
    (hk1 : 1 ≤ k) (hk_le : k ≤ 2 * d * r) :
    32 * (d : ℝ) ^ 2 * (r : ℝ) * ((k.factorial : ℝ) / ((r : ℝ) ^ (-(d : ℝ))) ^ k + 1) ≤
      Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h2r_pos : (0 : ℝ) < 2 + (r : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (2 + (r : ℝ)) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have hlt := Real.exp_one_lt_d9
    linarith
  have hlog_pos : 0 < Real.log (2 + (r : ℝ)) := lt_of_lt_of_le zero_lt_one hlog_ge1
  set u : ℝ := (r : ℝ) ^ (-(d : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  have hu_inv : u⁻¹ = (r : ℝ) ^ d := by
    dsimp only [u]
    rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast, inv_inv]
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]
    rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hku_ge1 : 1 ≤ (k.factorial : ℝ) / u ^ k := by
    rw [one_le_div (pow_pos hu_pos k)]
    have h1 : u ^ k ≤ 1 := pow_le_one₀ hu_pos.le hu_le1
    have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    linarith
  have hfac_bd : (k.factorial : ℝ) / u ^ k ≤
      Real.exp ((2 * (d : ℝ) * (3 * (d : ℝ) + 1)) * (r : ℝ) * Real.log (2 + (r : ℝ))) := by
    have h1 : (k.factorial : ℝ) ≤ ((2 * d * r : ℕ) : ℝ) ^ k := by
      have hN : k.factorial ≤ (2 * d * r) ^ k :=
        (factorial_le_pow_self k).trans (Nat.pow_le_pow_left hk_le k)
      exact_mod_cast hN
    have h2 : (k.factorial : ℝ) / u ^ k ≤ (2 * (d : ℝ) * (r : ℝ) ^ (d + 1)) ^ k := by
      rw [div_eq_mul_inv, ← inv_pow, hu_inv]
      calc (k.factorial : ℝ) * ((r : ℝ) ^ d) ^ k
          ≤ ((2 * d * r : ℕ) : ℝ) ^ k * ((r : ℝ) ^ d) ^ k :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * (d : ℝ) * (r : ℝ) * (r : ℝ) ^ d) ^ k := by
            push_cast; rw [← mul_pow]
        _ = (2 * (d : ℝ) * (r : ℝ) ^ (d + 1)) ^ k := by rw [pow_succ']; ring
    have hbase : 2 * (d : ℝ) * (r : ℝ) ^ (d + 1) ≤ Real.exp ((3 * (d : ℝ) + 1) * Real.log (2 + (r : ℝ))) := by
      have h2d : 2 * (d : ℝ) ≤ Real.exp (2 * (d : ℝ)) := by linarith [Real.add_one_le_exp (2 * (d : ℝ))]
      have hrd1 : (r : ℝ) ^ (d + 1) ≤ Real.exp (((d : ℝ) + 1) * Real.log (2 + (r : ℝ))) := by
        calc (r : ℝ) ^ (d + 1) ≤ (2 + (r : ℝ)) ^ (d + 1) := pow_le_pow_left₀ hr_pos.le (by linarith) _
          _ = Real.exp (((d + 1 : ℕ) : ℝ) * Real.log (2 + (r : ℝ))) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2r_pos]; ring_nf
          _ = Real.exp (((d : ℝ) + 1) * Real.log (2 + (r : ℝ))) := by push_cast; rfl
      calc 2 * (d : ℝ) * (r : ℝ) ^ (d + 1)
          ≤ Real.exp (2 * (d : ℝ)) * Real.exp (((d : ℝ) + 1) * Real.log (2 + (r : ℝ))) :=
            mul_le_mul h2d hrd1 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * (d : ℝ) + ((d : ℝ) + 1) * Real.log (2 + (r : ℝ))) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((3 * (d : ℝ) + 1) * Real.log (2 + (r : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have : 2 * (d : ℝ) ≤ 2 * (d : ℝ) * Real.log (2 + (r : ℝ)) :=
              le_mul_of_one_le_right (by positivity) hlog_ge1
            linarith
    calc (k.factorial : ℝ) / u ^ k
        ≤ (2 * (d : ℝ) * (r : ℝ) ^ (d + 1)) ^ k := h2
      _ ≤ (Real.exp ((3 * (d : ℝ) + 1) * Real.log (2 + (r : ℝ)))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = Real.exp ((k : ℝ) * ((3 * (d : ℝ) + 1) * Real.log (2 + (r : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp ((2 * (d : ℝ) * (r : ℝ)) * ((3 * (d : ℝ) + 1) * Real.log (2 + (r : ℝ)))) := by
          apply Real.exp_le_exp.mpr
          have hkR : (k : ℝ) ≤ 2 * (d : ℝ) * (r : ℝ) := by
            have : (k : ℝ) ≤ ((2 * d * r : ℕ) : ℝ) := by exact_mod_cast hk_le
            push_cast at this; exact this
          exact mul_le_mul_of_nonneg_right hkR (by positivity)
      _ = _ := by ring_nf
  have hpref : 64 * (d : ℝ) ^ 2 * (r : ℝ) ≤
      Real.exp ((64 * (d : ℝ) ^ 2 + 1) * (r : ℝ) * Real.log (2 + (r : ℝ))) := by
    have h64 : 64 * (d : ℝ) ^ 2 ≤ Real.exp (64 * (d : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (64 * (d : ℝ) ^ 2)]
    have hr_exp : (r : ℝ) ≤ Real.exp (Real.log (2 + (r : ℝ))) := by
      rw [Real.exp_log h2r_pos]; linarith
    calc 64 * (d : ℝ) ^ 2 * (r : ℝ)
        ≤ Real.exp (64 * (d : ℝ) ^ 2) * Real.exp (Real.log (2 + (r : ℝ))) :=
          mul_le_mul h64 hr_exp hr_pos.le (Real.exp_pos _).le
      _ = Real.exp (64 * (d : ℝ) ^ 2 + Real.log (2 + (r : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((64 * (d : ℝ) ^ 2 + 1) * (r : ℝ) * Real.log (2 + (r : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have h1 : 64 * (d : ℝ) ^ 2 ≤ 64 * (d : ℝ) ^ 2 * ((r : ℝ) * Real.log (2 + (r : ℝ))) :=
            le_mul_of_one_le_right (by positivity) (by nlinarith)
          have h2 : Real.log (2 + (r : ℝ)) ≤ (r : ℝ) * Real.log (2 + (r : ℝ)) :=
            le_mul_of_one_le_left hlog_pos.le (by linarith)
          linarith
  calc 32 * (d : ℝ) ^ 2 * (r : ℝ) * ((k.factorial : ℝ) / u ^ k + 1)
      ≤ 32 * (d : ℝ) ^ 2 * (r : ℝ) * (2 * ((k.factorial : ℝ) / u ^ k)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (64 * (d : ℝ) ^ 2 * (r : ℝ)) * ((k.factorial : ℝ) / u ^ k) := by ring
    _ ≤ Real.exp ((64 * (d : ℝ) ^ 2 + 1) * (r : ℝ) * Real.log (2 + (r : ℝ))) *
          Real.exp ((2 * (d : ℝ) * (3 * (d : ℝ) + 1)) * (r : ℝ) * Real.log (2 + (r : ℝ))) :=
        mul_le_mul hpref hfac_bd (by positivity) (Real.exp_pos _).le
    _ = Real.exp (((64 * (d : ℝ) ^ 2 + 1) + 2 * (d : ℝ) * (3 * (d : ℝ) + 1)) * (r : ℝ) * Real.log (2 + (r : ℝ))) := by
        rw [← Real.exp_add]; ring_nf
    _ = Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) := by
        unfold C_ins_Q13; ring_nf

private lemma delta_avg_sq_le {d l r : ℕ} (hr2 : 2 ≤ r) {i j : X d l} (hij : i ≠ j)
    (hdist : torusDist d (l + 3) i j ≤ r) :
    let u : ℝ := (r : ℝ) ^ (-(d : ℝ))
    let k : ℕ := (swapWord i j).length
    let Δ (z : X d l) (n : ℕ) (e : Fin n → E d l) : ℝ :=
      (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then
        (k.factorial : ℝ) / u ^ k else 0) -
      (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (1 : ℝ) else 0)
    let Δbar (n : ℕ) (e : Fin n → E d l) : ℝ := (1 / (V d l : ℝ)) * ∑ z : X d l, Δ z n e
    seqAvg d l u (fun n e => (Δbar n e) ^ 2) ≤
      (16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 / (V d l : ℝ)) * ((k.factorial : ℝ) / u ^ k + 1) := by
  classical
  intro u k Δ Δbar
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  obtain ⟨hk1, hk_le, _, _, _, hcard0⟩ := swapWord_spec hij
  set S₀ : Finset (E d l) := pathEdges i j
  set M : ℝ := (k.factorial : ℝ) / u ^ k + 1
  have hM_pos : 0 < M := by positivity
  have hcard0_r : (S₀.card : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (r : ℝ) := by
    have h1 : S₀.card ≤ 4 * d ^ 2 * r := hcard0.trans (Nat.mul_le_mul_left (4 * d ^ 2) hdist)
    exact_mod_cast h1
  let ψ (z : X d l) (L : List (E d l)) : ℝ :=
    (if L = swapWord (i + z) (j + z) then (k.factorial : ℝ) / u ^ k else 0) -
    (if L = [] then (1 : ℝ) else 0)
  have hψ_bd : ∀ z L, |ψ z L| ≤ M := fun z L => by
    dsimp only [ψ, M]
    calc |(if L = swapWord (i + z) (j + z) then (k.factorial : ℝ) / u ^ k else 0) -
            (if L = [] then (1 : ℝ) else 0)|
        ≤ |if L = swapWord (i + z) (j + z) then (k.factorial : ℝ) / u ^ k else 0| +
          |if L = [] then (1 : ℝ) else 0| := abs_sub _ _
      _ ≤ (k.factorial : ℝ) / u ^ k + 1 := by
          apply add_le_add
          · split_ifs
            · exact (abs_of_nonneg (by positivity)).le
            · rw [abs_zero]; positivity
          · split_ifs <;> norm_num
  have hwz_len : ∀ z : X d l, (swapWord (i + z) (j + z)).length = k := fun z => by
    rw [swapWord_trans z i j, List.length_map]
  have hwz_ne : ∀ z : X d l, swapWord (i + z) (j + z) ≠ [] := fun z h => by
    have := hwz_len z; rw [h, List.length_nil] at this; omega
  have hΔ_mean : ∀ z : X d l, seqAvg d l u (Δ z) = 0 := by
    intro z
    have hijz : i + z ≠ j + z := fun h => hij (add_right_cancel h)
    obtain ⟨_, _, _, hin_z, hcomm_z, _⟩ := swapWord_spec hijz
    have hins := seqAvg_word_insert (pathEdges (i + z) (j + z)) (swapWord (i + z) (j + z))
      hin_z hcomm_z hu_pos.le (fun _ => (1 : ℝ))
    rw [hwz_len z] at hins
    have hmul_eq : seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z)
          then (k.factorial : ℝ) / u ^ k else 0) =
        seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (1 : ℝ) else 0) := by
      have h1 : (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z)
            then (k.factorial : ℝ) / u ^ k else 0) =
          (fun n e => ((k.factorial : ℝ) / u ^ k) *
            (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then (1 : ℝ) else 0)) := by
        funext n e; split_ifs <;> ring
      rw [h1, seqAvg_mul_const, hins, ← mul_assoc]
      have hc : (k.factorial : ℝ) / u ^ k * (u ^ k / (k.factorial : ℝ)) = 1 := by
        field_simp [(pow_pos hu_pos k).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      rw [hc, one_mul]
    change seqAvg d l u (fun n e =>
      (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then (k.factorial : ℝ) / u ^ k else 0) -
      (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (1 : ℝ) else 0)) = 0
    rw [seqAvg_sub d l u (B := M) hM_pos.le
      (fun n e => by split_ifs; rw [abs_of_nonneg (by positivity)]; dsimp only [M]; linarith; simp [hM_pos.le])
      (fun n e => by
        split_ifs
        · rw [abs_one]; dsimp only [M]; linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) / u ^ k by positivity]
        · simp [hM_pos.le]),
      hmul_eq, sub_self]
  have hΔ_sq : ∀ z : X d l, seqAvg d l u (fun n e => (Δ z n e) ^ 2) ≤ M := by
    intro z
    have hijz : i + z ≠ j + z := fun h => hij (add_right_cancel h)
    obtain ⟨_, _, _, hin_z, hcomm_z, _⟩ := swapWord_spec hijz
    have hins := seqAvg_word_insert (pathEdges (i + z) (j + z)) (swapWord (i + z) (j + z))
      hin_z hcomm_z hu_pos.le (fun _ => (1 : ℝ))
    rw [hwz_len z] at hins
    have hpt : (fun n e => (Δ z n e) ^ 2) =
        fun n e =>
          (((k.factorial : ℝ) / u ^ k) ^ 2 *
            (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then (1 : ℝ) else 0)) +
          (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (1 : ℝ) else 0) := by
      funext n e; dsimp only [Δ]
      by_cases h1 : subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z)
      · simp only [h1, hwz_ne z, ↓reduceIte]; ring
      · simp only [h1, ↓reduceIte]; split_ifs <;> ring
    rw [hpt, seqAvg_add d l u (B := M ^ 2) (sq_nonneg M)
      (fun n e => by
        split_ifs
        · rw [mul_one, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (by positivity) (by dsimp only [M]; linarith) 2
        · rw [mul_zero, abs_zero]; exact sq_nonneg M)
      (fun n e => by
        split_ifs
        · rw [abs_one]; exact one_le_pow₀ (by dsimp only [M]; linarith [show 0 ≤ (k.factorial : ℝ) / u ^ k by positivity])
        · rw [abs_zero]; exact sq_nonneg M),
      seqAvg_mul_const, hins, seqAvg_avoid_eq]
    have hcoef : ((k.factorial : ℝ) / u ^ k) ^ 2 * (u ^ k / (k.factorial : ℝ)) = (k.factorial : ℝ) / u ^ k := by
      field_simp [(pow_pos hu_pos k).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    have hexp_le1 : Real.exp (-((pathEdges (i + z) (j + z)).card : ℝ) * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (pathEdges (i + z) (j + z)).card])
    calc ((k.factorial : ℝ) / u ^ k) ^ 2 * (u ^ k / (k.factorial : ℝ) * Real.exp (-((pathEdges (i + z) (j + z)).card : ℝ) * u)) +
          Real.exp (-((pathEdges (i + z) (j + z)).card : ℝ) * u)
        = M * Real.exp (-((pathEdges (i + z) (j + z)).card : ℝ) * u) := by
          dsimp only [M]; rw [← mul_assoc, hcoef]; ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hexp_le1 hM_pos.le
      _ = M := mul_one M
  have hcross : ∀ z z' : X d l,
      seqAvg d l u (fun n e => Δ z n e * Δ z' n e) ≤
      if Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z')) then 0 else M := by
    intro z z'
    by_cases hdisj : Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z'))
    · rw [if_pos hdisj]
      have hind := seqAvg_disjoint_indep hdisj u (ψ z) (ψ z') hM_pos.le (hψ_bd z) (hψ_bd z')
      change seqAvg d l u (fun n e => ψ z (subseqIn _ n e) * ψ z' (subseqIn _ n e)) ≤ 0
      rw [hind]
      change seqAvg d l u (Δ z) * seqAvg d l u (Δ z') ≤ 0
      rw [hΔ_mean z, zero_mul]
    · rw [if_neg hdisj]
      have hle_am : seqAvg d l u (fun n e => Δ z n e * Δ z' n e) ≤
          seqAvg d l u (fun n e => (1 / 2 : ℝ) * ((Δ z n e) ^ 2 + (Δ z' n e) ^ 2)) := by
        apply seqAvg_le_seqAvg d l hu_pos.le (B := M ^ 2) (sq_nonneg M)
          (fun n e => by rw [abs_mul, sq]; exact mul_le_mul (hψ_bd z _) (hψ_bd z' _) (abs_nonneg _) hM_pos.le)
          (fun n e => by
            rw [abs_of_nonneg (by positivity)]
            have h1 : (Δ z n e) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd z _) 2
            have h2 : (Δ z' n e) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd z' _) 2
            linarith)
        intro n e; nlinarith [sq_nonneg (Δ z n e - Δ z' n e)]
      rw [seqAvg_mul_const, seqAvg_add d l u (B := M ^ 2) (sq_nonneg M)
        (fun n e => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd z _) 2)
        (fun n e => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd z' _) 2)] at hle_am
      linarith [hΔ_sq z, hΔ_sq z']
  have hoverlap : ∀ z : X d l,
      ((univ.filter (fun z' : X d l => ¬ Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z')))).card : ℝ) ≤
      16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 := by
    intro z
    have hsub : univ.filter (fun z' : X d l => ¬ Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z'))) ⊆
        (S₀ ×ˢ S₀).image (fun p : E d l × E d l => z + p.1.1 - p.2.1) := by
      intro z' hz'
      have hnd := (mem_filter.mp hz').2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨e, he1, he2⟩
      rw [pathEdges_trans z i j] at he1
      rw [pathEdges_trans z' i j] at he2
      rcases mem_image.mp he1 with ⟨e₁, he₁, rfl⟩
      rcases mem_image.mp he2 with ⟨e₂, he₂, hEq⟩
      have h1 : e₂.1 + z' = e₁.1 + z := congrArg Prod.fst hEq
      have hz'_eq : z' = z + e₁.1 - e₂.1 := by
        have : e₂.1 + z' - e₂.1 = e₁.1 + z - e₂.1 := congrArg (· - e₂.1) h1
        simpa [add_comm, add_sub_cancel_right] using this
      exact mem_image.mpr ⟨(e₁, e₂), mem_product.mpr ⟨he₁, he₂⟩, hz'_eq.symm⟩
    have hcard_le : (univ.filter (fun z' : X d l => ¬ Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z')))).card ≤
        S₀.card ^ 2 := by
      calc _ ≤ ((S₀ ×ˢ S₀).image (fun p : E d l × E d l => z + p.1.1 - p.2.1)).card := card_le_card hsub
        _ ≤ (S₀ ×ˢ S₀).card := card_image_le
        _ = S₀.card ^ 2 := by rw [card_product, sq]
    calc ((univ.filter _).card : ℝ) ≤ (S₀.card : ℝ) ^ 2 := by exact_mod_cast hcard_le
      _ ≤ (4 * (d : ℝ) ^ 2 * (r : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard0_r 2
      _ = 16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 := by ring
  -- Expand `(Δbar n e)^2 = (1 / V^2) * ∑ z, ∑ z', Δ z * Δ z'`:
  have hexp : (fun n e => (Δbar n e) ^ 2) =
      fun n e => (1 / (V d l : ℝ) ^ 2) * ∑ z : X d l, ∑ z' : X d l, Δ z n e * Δ z' n e := by
    funext n e; dsimp only [Δbar]
    rw [mul_pow, one_div_pow, sq (∑ z : X d l, Δ z n e), Finset.sum_mul_sum]
  rw [hexp, seqAvg_mul_const]
  have hsum_z : seqAvg d l u (fun n e => ∑ z : X d l, ∑ z' : X d l, Δ z n e * Δ z' n e) =
      ∑ z : X d l, ∑ z' : X d l, seqAvg d l u (fun n e => Δ z n e * Δ z' n e) := by
    rw [seqAvg_sum d l u univ (fun z n e => ∑ z' : X d l, Δ z n e * Δ z' n e) (B := (V d l : ℝ) * M ^ 2) (by positivity)
      (fun z _ n e => by
        calc |∑ z' : X d l, Δ z n e * Δ z' n e| ≤ ∑ z' : X d l, |Δ z n e * Δ z' n e| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z' : X d l, M ^ 2 := Finset.sum_le_sum fun z' _ => by
              rw [abs_mul, sq]; exact mul_le_mul (hψ_bd z _) (hψ_bd z' _) (abs_nonneg _) hM_pos.le
          _ = (V d l : ℝ) * M ^ 2 := by rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul])]
    apply Finset.sum_congr rfl; intro z _
    exact seqAvg_sum d l u univ (fun z' n e => Δ z n e * Δ z' n e) (B := M ^ 2) (sq_nonneg M)
      (fun z' _ n e => by rw [abs_mul, sq]; exact mul_le_mul (hψ_bd z _) (hψ_bd z' _) (abs_nonneg _) hM_pos.le)
  rw [hsum_z]
  calc (1 / (V d l : ℝ) ^ 2) * ∑ z : X d l, ∑ z' : X d l, seqAvg d l u (fun n e => Δ z n e * Δ z' n e)
      ≤ (1 / (V d l : ℝ) ^ 2) * ∑ z : X d l, ∑ z' : X d l,
          (if Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z')) then (0 : ℝ) else M) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => hcross z z') (by positivity)
    _ ≤ (1 / (V d l : ℝ) ^ 2) * ∑ _z : X d l, (16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 * M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro z _
        have hrew : (∑ z' : X d l, if Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z')) then (0 : ℝ) else M) =
            ((univ.filter (fun z' : X d l => ¬ Disjoint (pathEdges (i + z) (j + z)) (pathEdges (i + z') (j + z')))).card : ℝ) * M := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro z' _; split_ifs <;> simp
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (hoverlap z) hM_pos.le
    _ = (1 / (V d l : ℝ) ^ 2) * ((V d l : ℝ) * (16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 * M)) := by
        rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul]
    _ = (16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 / (V d l : ℝ)) * M := by
        field_simp [hV_pos.ne']

private noncomputable def driftG (d l : ℕ) (β u q : ℝ) (σ₁ : Equiv.Perm (X d l)) : ℝ :=
  avg d l (β - u) (fun σ₂ => F_q d l q (σ₂ * σ₁) - avg d l β (F_q d l q))

private noncomputable def driftDelta {d l : ℕ} (u : ℝ) (i j z : X d l) (n : ℕ) (e : Fin n → E d l) : ℝ :=
  let k := (swapWord i j).length
  (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then
    (k.factorial : ℝ) / u ^ k else 0) -
  (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (1 : ℝ) else 0)

private noncomputable def driftErr {d l : ℕ} (β u q : ℝ) (i j z : X d l) (n : ℕ) (e : Fin n → E d l) : ℝ :=
  if subseqIn (pathEdges (i + z) (j + z)) n e = [] then 0 else
    driftG d l β u q (net d l n e * Equiv.swap (i + z) (j + z)) - driftG d l β u q (net d l n e)

private lemma drift_Fq_translate_eq {d l : ℕ} (β q : ℝ) (i j z : X d l) :
    avg d l β (fun σ => F_q d l q (σ * Equiv.swap (i + z) (j + z)) - F_q d l q σ) =
    avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ) := by
  rw [← avg_translate d l β z (fun σ => F_q d l q (σ * Equiv.swap (i + z) (j + z)) - F_q d l q σ)]
  apply congrArg (avg d l β); funext σ
  have hconj_swap : (Equiv.addRight z) * Equiv.swap i j * (Equiv.addRight z)⁻¹ =
      Equiv.swap (i + z) (j + z) := by
    apply Equiv.ext; intro w
    have hinv_z : (Equiv.addRight z).symm w = w - z := by
      apply (Equiv.symm_apply_eq (Equiv.addRight z)).mpr
      simp [sub_add_cancel]
    have hEval : (((Equiv.addRight z) * Equiv.swap i j * (Equiv.addRight z)⁻¹ : Equiv.Perm (X d l)) w) =
        Equiv.swap i j (w - z) + z := by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hinv_z, Equiv.coe_addRight]
    rw [hEval]
    by_cases h1 : w = i + z
    · subst h1
      rw [add_sub_cancel_right, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : w = j + z
      · subst h2
        rw [add_sub_cancel_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · have h1' : w - z ≠ i := fun h => h1 (by have := congrArg (· + z) h; simpa using this)
        have h2' : w - z ≠ j := fun h => h2 (by have := congrArg (· + z) h; simpa using this)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2, sub_add_cancel]
  have hmul : ((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹) * Equiv.swap (i + z) (j + z) =
      (Equiv.addRight z) * (σ * Equiv.swap i j) * (Equiv.addRight z)⁻¹ := by
    rw [← hconj_swap]; group
  rw [hmul, F_q_translate d l q z (σ * Equiv.swap i j), F_q_translate d l q z σ]

private lemma driftG_diff_bd {d l : ℕ} {β u q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hu_le_β : u ≤ β) {i j : X d l} (hij : i ≠ j) (z : X d l) (σ₁ : Equiv.Perm (X d l)) :
    |driftG d l β u q (σ₁ * Equiv.swap (i + z) (j + z)) - driftG d l β u q σ₁| ≤ 1 := by
  have hijz : i + z ≠ j + z := fun h => hij (add_right_cancel h)
  unfold driftG
  rw [← avg_sub]
  have hfun : (fun σ₂ : Equiv.Perm (X d l) =>
        (F_q d l q (σ₂ * (σ₁ * Equiv.swap (i + z) (j + z))) - avg d l β (F_q d l q)) -
        (F_q d l q (σ₂ * σ₁) - avg d l β (F_q d l q))) =
      fun σ₂ => F_q d l q ((σ₂ * σ₁) * Equiv.swap (i + z) (j + z)) - F_q d l q (σ₂ * σ₁) := by
    funext σ₂; rw [mul_assoc]; ring
  rw [hfun]
  exact (avg_abs_le d l (by linarith) _).trans
    ((avg_mono d l (β - u) (by linarith) _ (fun _ => 1)
      fun σ₂ => (F_q_swap_identity hq0.le (by linarith) (σ₂ * σ₁) hijz).2).trans_eq (avg_const d l (β - u) 1))

private lemma driftG_bounded (d l : ℕ) (β u q : ℝ) :
    ∃ B_g : ℝ, 0 ≤ B_g ∧ ∀ σ₁, |driftG d l β u q σ₁| ≤ B_g := by
  refine ⟨(Finset.univ : Finset (Equiv.Perm (X d l))).sup' Finset.univ_nonempty (fun σ₁ => |driftG d l β u q σ₁|), ?_, ?_⟩
  · exact le_trans (abs_nonneg (driftG d l β u q 1)) (Finset.le_sup' (fun σ₁ => |driftG d l β u q σ₁|) (mem_univ 1))
  · intro σ₁; exact Finset.le_sup' (fun τ => |driftG d l β u q τ|) (mem_univ σ₁)

private lemma drift_Fq_z_split_avoid {d l : ℕ} {β u q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hu_pos : 0 < u) (hu_le_β : u ≤ β) {i j : X d l} (hij : i ≠ j) (z : X d l) :
    avg d l β (fun σ => F_q d l q (σ * Equiv.swap (i + z) (j + z)) - F_q d l q σ) =
    seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then
        driftG d l β u q (net d l n e * Equiv.swap (i + z) (j + z)) - driftG d l β u q (net d l n e) else 0) +
    seqAvg d l u (driftErr β u q i j z) := by
  have hβ_eq : u + (β - u) = β := by ring
  rw [← hβ_eq, avg_split_left d l hu_pos.le (by linarith : 0 ≤ β - u)
    (fun σ => F_q d l q (σ * Equiv.swap (i + z) (j + z)) - F_q d l q σ)]
  have hinner : (fun σ₁ : Equiv.Perm (X d l) =>
        avg d l (β - u) (fun σ₂ => F_q d l q (σ₂ * σ₁ * Equiv.swap (i + z) (j + z)) - F_q d l q (σ₂ * σ₁))) =
      fun σ₁ => driftG d l β u q (σ₁ * Equiv.swap (i + z) (j + z)) - driftG d l β u q σ₁ := by
    funext σ₁; unfold driftG; rw [← avg_sub]
    congr 1; funext σ₂; rw [mul_assoc]; ring
  rw [hinner, avg_eq_seqAvg]
  have hsplit : (fun n e => driftG d l β u q (net d l n e * Equiv.swap (i + z) (j + z)) - driftG d l β u q (net d l n e)) =
      fun n e =>
        (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then
          driftG d l β u q (net d l n e * Equiv.swap (i + z) (j + z)) - driftG d l β u q (net d l n e) else 0) +
        driftErr β u q i j z n e := by
    funext n e; unfold driftErr; split_ifs <;> ring
  rw [hsplit, seqAvg_add d l u (B := 1) (by norm_num)
    (fun n e => by split_ifs; exact driftG_diff_bd hq0 hq1 hu_le_β hij z _; norm_num)
    (fun n e => by unfold driftErr; split_ifs; norm_num; exact driftG_diff_bd hq0 hq1 hu_le_β hij z _),
    hβ_eq]

private lemma drift_Fq_z_avoid_to_delta {d l : ℕ} {β u q : ℝ} (hu_pos : 0 < u)
    {i j : X d l} (hij : i ≠ j) (z : X d l) :
    seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then
        driftG d l β u q (net d l n e * Equiv.swap (i + z) (j + z)) - driftG d l β u q (net d l n e) else 0) =
    seqAvg d l u (fun n e => driftDelta u i j z n e * driftG d l β u q (net d l n e)) := by
  set k : ℕ := (swapWord i j).length
  rcases driftG_bounded d l β u q with ⟨B_g, hBg_nn, hBg⟩
  have hM_nn : (0 : ℝ) ≤ (k.factorial : ℝ) / u ^ k + 1 := by positivity
  have hijz : i + z ≠ j + z := fun h => hij (add_right_cancel h)
  obtain ⟨_, _, hprod_z, hin_z, hcomm_z, _⟩ := swapWord_spec hijz
  have hsub_main : (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then
        driftG d l β u q (net d l n e * Equiv.swap (i + z) (j + z)) - driftG d l β u q (net d l n e) else 0) =
      fun n e =>
        (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then
          driftG d l β u q (net d l n e * ((swapWord (i + z) (j + z)).map (step d l)).prod) else 0) -
        (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then driftG d l β u q (net d l n e) else 0) := by
    funext n e; rw [hprod_z]; split_ifs <;> ring
  rw [hsub_main, seqAvg_sub d l u (B := B_g) hBg_nn
    (fun n e => by split_ifs; exact hBg _; simp [hBg_nn])
    (fun n e => by split_ifs; exact hBg _; simp [hBg_nn])]
  have hins := seqAvg_word_insert (pathEdges (i + z) (j + z)) (swapWord (i + z) (j + z))
    hin_z hcomm_z hu_pos.le (driftG d l β u q)
  have hwz_len : (swapWord (i + z) (j + z)).length = k := by rw [swapWord_trans z i j, List.length_map]
  rw [hwz_len] at hins
  have hterm1 : seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then
        driftG d l β u q (net d l n e * ((swapWord (i + z) (j + z)).map (step d l)).prod) else 0) =
      seqAvg d l u (fun n e => (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then
        (k.factorial : ℝ) / u ^ k else 0) * driftG d l β u q (net d l n e)) := by
    have h1 : (fun n e => (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then
          (k.factorial : ℝ) / u ^ k else 0) * driftG d l β u q (net d l n e)) =
        fun n e => ((k.factorial : ℝ) / u ^ k) *
          (if subseqIn (pathEdges (i + z) (j + z)) n e = swapWord (i + z) (j + z) then
            driftG d l β u q (net d l n e) else 0) := by
      funext n e; split_ifs <;> ring
    rw [h1, seqAvg_mul_const, hins, ← mul_assoc]
    have hc : (k.factorial : ℝ) / u ^ k * (u ^ k / (k.factorial : ℝ)) = 1 := by
      field_simp [(pow_pos hu_pos k).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    rw [hc, one_mul]
  rw [hterm1]
  have hterm2 : (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then driftG d l β u q (net d l n e) else 0) =
      fun n e => (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (1 : ℝ) else 0) * driftG d l β u q (net d l n e) := by
    funext n e; split_ifs <;> ring
  rw [hterm2, ← seqAvg_sub d l u (B := ((k.factorial : ℝ) / u ^ k + 1) * B_g) (mul_nonneg hM_nn hBg_nn)
    (fun n e => by
      rw [abs_mul]; apply mul_le_mul _ (hBg _) (abs_nonneg _) hM_nn
      split_ifs; rw [abs_of_nonneg (by positivity)]; linarith; simp [hM_nn])
    (fun n e => by
      rw [abs_mul]; apply mul_le_mul _ (hBg _) (abs_nonneg _) hM_nn
      split_ifs
      · rw [abs_one]; linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) / u ^ k by positivity]
      · simp [hM_nn])]
  congr 1; funext n e; unfold driftDelta; dsimp only; exact (sub_mul _ _ _).symm

private lemma drift_Fq_z_decomp {d l : ℕ} {β u q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hu_pos : 0 < u) (hu_le_β : u ≤ β) {i j : X d l} (hij : i ≠ j) (z : X d l) :
    avg d l β (fun σ => F_q d l q (σ * Equiv.swap (i + z) (j + z)) - F_q d l q σ) =
    seqAvg d l u (fun n e => driftDelta u i j z n e * driftG d l β u q (net d l n e)) +
    seqAvg d l u (driftErr β u q i j z) := by
  rw [drift_Fq_z_split_avoid hq0 hq1 hu_pos hu_le_β hij z,
      drift_Fq_z_avoid_to_delta hu_pos hij z]

private lemma drift_Fq_err_bd {d l r : ℕ} {β q : ℝ} (hβ : 1 ≤ β) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hr2 : 2 ≤ r) {i j : X d l} (hij : i ≠ j) (hdist : torusDist d (l + 3) i j ≤ r) (z : X d l) :
    |seqAvg d l ((r : ℝ) ^ (-(d : ℝ))) (driftErr β ((r : ℝ) ^ (-(d : ℝ))) q i j z)| ≤
      4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (r : ℝ) ^ (-(d : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  have hu_le_β : u ≤ β := by
    have h1 : u ≤ 1 := by
      dsimp only [u]; rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega)))
    linarith
  obtain ⟨_, _, _, _, _, hcard0⟩ := swapWord_spec hij
  have hupper : seqAvg d l u (driftErr β u q i j z) ≤
      seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then 0 else 1) :=
    seqAvg_le_seqAvg d l hu_pos.le (B := 1) (by norm_num)
      (fun n e => by unfold driftErr; split_ifs; norm_num; exact driftG_diff_bd hq0 hq1 hu_le_β hij z _)
      (fun n e => by split_ifs <;> norm_num)
      (fun n e => by unfold driftErr; split_ifs; exact le_rfl; exact (le_abs_self _).trans (driftG_diff_bd hq0 hq1 hu_le_β hij z _))
  have hlower : -seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then 0 else 1) ≤
      seqAvg d l u (driftErr β u q i j z) := by
    have hneg : -seqAvg d l u (fun n e => if subseqIn (pathEdges (i + z) (j + z)) n e = [] then 0 else 1) =
        seqAvg d l u (fun n e => -(if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (0 : ℝ) else 1)) := by
      rw [show (fun n e => -(if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (0 : ℝ) else 1)) =
          fun n e => (-1 : ℝ) * (if subseqIn (pathEdges (i + z) (j + z)) n e = [] then (0 : ℝ) else 1) by funext n e; ring,
        seqAvg_mul_const]; ring
    rw [hneg]
    apply seqAvg_le_seqAvg d l hu_pos.le (B := 1) (by norm_num)
      (fun n e => by split_ifs <;> norm_num)
      (fun n e => by unfold driftErr; split_ifs; norm_num; exact driftG_diff_bd hq0 hq1 hu_le_β hij z _)
    intro n e; unfold driftErr; split_ifs; norm_num
    have := (abs_le.mp (driftG_diff_bd hq0 hq1 hu_le_β hij z (net d l n e))).1; linarith
  have habs : |seqAvg d l u (driftErr β u q i j z)| ≤ ((pathEdges (i + z) (j + z)).card : ℝ) * u :=
    (abs_le.mpr ⟨hlower, hupper⟩).trans (seqAvg_not_avoid_le _ hu_pos.le)
  have hcard_z : ((pathEdges (i + z) (j + z)).card : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (r : ℝ) := by
    rw [pathEdges_trans z i j, card_image_of_injective _ (transEdge_bijective z).1]
    have h1 : (pathEdges i j).card ≤ 4 * d ^ 2 * r := hcard0.trans (Nat.mul_le_mul_left (4 * d ^ 2) hdist)
    exact_mod_cast h1
  have hru_le : (r : ℝ) * u ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    dsimp only [u]
    have h1 : (r : ℝ) * (r : ℝ) ^ (-(d : ℝ)) = (r : ℝ) ^ (1 - (d : ℝ)) := by
      calc (r : ℝ) * (r : ℝ) ^ (-(d : ℝ))
          = (r : ℝ) ^ (1 : ℝ) * (r : ℝ) ^ (-(d : ℝ)) := by rw [Real.rpow_one]
        _ = (r : ℝ) ^ ((1 : ℝ) + -(d : ℝ)) := (Real.rpow_add hr_pos _ _).symm
        _ = (r : ℝ) ^ (1 - (d : ℝ)) := by rw [sub_eq_add_neg]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ r by omega)) (by linarith)
  calc |seqAvg d l u (driftErr β u q i j z)| ≤ ((pathEdges (i + z) (j + z)).card : ℝ) * u := habs
    _ ≤ (4 * (d : ℝ) ^ 2 * (r : ℝ)) * u := mul_le_mul_of_nonneg_right hcard_z hu_pos.le
    _ = 4 * (d : ℝ) ^ 2 * ((r : ℝ) * u) := by ring
    _ ≤ 4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) := mul_le_mul_of_nonneg_left hru_le (by positivity)

private lemma drift_Fq_main_cs {d l r : ℕ} (hd : 3 ≤ d) {β q : ℝ} (hβ : 1 ≤ β)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr2 : 2 ≤ r)
    {i j : X d l} (hij : i ≠ j) (hdist : torusDist d (l + 3) i j ≤ r) :
    let u : ℝ := (r : ℝ) ^ (-(d : ℝ))
    |seqAvg d l u (fun n e => ((1 / (V d l : ℝ)) * ∑ z : X d l, driftDelta u i j z n e) *
        driftG d l β u q (net d l n e))| ≤
      Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q := by
  intro u
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  have hu_le_β : u ≤ β := by
    have h1 : u ≤ 1 := by
      dsimp only [u]; rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega)))
    linarith
  obtain ⟨hk1, hk_le, _, _, _, _⟩ := swapWord_spec hij
  set k : ℕ := (swapWord i j).length
  rcases driftG_bounded d l β u q with ⟨B_g, hBg_nn, hBg⟩
  set Δbar : (n : ℕ) → (Fin n → E d l) → ℝ := fun n e => (1 / (V d l : ℝ)) * ∑ z : X d l, driftDelta u i j z n e
  have hB : 0 ≤ max ((k.factorial : ℝ) / u ^ k + 1) B_g := le_trans hBg_nn (le_max_right _ _)
  have hΔ_pt : ∀ z n e, |driftDelta u i j z n e| ≤ (k.factorial : ℝ) / u ^ k + 1 := fun z n e => by
    unfold driftDelta; dsimp only
    calc |(if subseqIn _ n e = _ then (k.factorial : ℝ) / u ^ k else 0) - (if subseqIn _ n e = [] then 1 else 0)|
        ≤ |if subseqIn _ n e = _ then (k.factorial : ℝ) / u ^ k else 0| + |if subseqIn _ n e = [] then (1 : ℝ) else 0| := abs_sub _ _
      _ ≤ (k.factorial : ℝ) / u ^ k + 1 := by
          apply add_le_add
          · split_ifs
            · exact (abs_of_nonneg (by positivity)).le
            · rw [abs_zero]; positivity
          · split_ifs <;> norm_num
  have hΔbar_bd : ∀ n e, |Δbar n e| ≤ max ((k.factorial : ℝ) / u ^ k + 1) B_g := fun n e => by
    refine le_trans ?_ (le_max_left _ _)
    dsimp only [Δbar]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (V d l : ℝ))]
    calc (1 / (V d l : ℝ)) * |∑ z : X d l, driftDelta u i j z n e|
        ≤ (1 / (V d l : ℝ)) * ∑ z : X d l, |driftDelta u i j z n e| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, ((k.factorial : ℝ) / u ^ k + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hΔ_pt z n e) (by positivity)
      _ = (1 / (V d l : ℝ)) * ((V d l : ℝ) * ((k.factorial : ℝ) / u ^ k + 1)) := by
          rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul]
      _ = _ := by rw [← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
  have hcs := seqAvg_cs_sq d l hu_pos.le Δbar (fun n e => driftG d l β u q (net d l n e)) hB hΔbar_bd
    (fun n e => (hBg _).trans (le_max_right _ _))
  have hΔ_sq : seqAvg d l u (fun n e => (Δbar n e) ^ 2) ≤
      (16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 / (V d l : ℝ)) * ((k.factorial : ℝ) / u ^ k + 1) :=
    delta_avg_sq_le hr2 hij hdist
  have hg_sq : seqAvg d l u (fun n e => (driftG d l β u q (net d l n e)) ^ 2) ≤ 64 * q * (V d l : ℝ) := by
    rw [← avg_eq_seqAvg d l u (fun σ₁ => (driftG d l β u q σ₁) ^ 2)]
    have hjen : ∀ σ₁ : Equiv.Perm (X d l), (driftG d l β u q σ₁) ^ 2 ≤
        avg d l (β - u) (fun σ₂ => (F_q d l q (σ₂ * σ₁) - avg d l β (F_q d l q)) ^ 2) := fun σ₁ => by
      have h1 := avg_cs_sq d l (by linarith : 0 ≤ β - u) (fun σ₂ => F_q d l q (σ₂ * σ₁) - avg d l β (F_q d l q)) (fun _ => 1)
      simp only [mul_one, one_pow, avg_const] at h1
      exact h1
    calc avg d l u (fun σ₁ => (driftG d l β u q σ₁) ^ 2)
        ≤ avg d l u (fun σ₁ => avg d l (β - u) (fun σ₂ => (F_q d l q (σ₂ * σ₁) - avg d l β (F_q d l q)) ^ 2)) :=
          avg_mono d l u hu_pos.le _ _ hjen
      _ = avg d l (u + (β - u)) (fun σ => (F_q d l q σ - avg d l β (F_q d l q)) ^ 2) :=
          (avg_split_left d l hu_pos.le (by linarith)
            (fun σ => (F_q d l q σ - avg d l β (F_q d l q)) ^ 2)).symm
      _ = avg d l β (fun σ => (F_q d l q σ - avg d l β (F_q d l q)) ^ 2) := by
          rw [show u + (β - u) = β by ring]
      _ ≤ 64 * q * (V d l : ℝ) := var_Fq_le d l (by linarith) hq0 hq1
  have hprod_sq : (seqAvg d l u (fun n e => Δbar n e * driftG d l β u q (net d l n e))) ^ 2 ≤
      (32 * (d : ℝ) ^ 2 * (r : ℝ) * ((k.factorial : ℝ) / u ^ k + 1) * Real.sqrt q) ^ 2 := by
    have h2 : 0 ≤ seqAvg d l u (fun n e => (driftG d l β u q (net d l n e)) ^ 2) := by
      rw [← avg_eq_seqAvg d l u (fun σ₁ => (driftG d l β u q σ₁) ^ 2)]; exact avg_nonneg d l hu_pos.le fun _ => sq_nonneg _
    have hM_ge1 : 1 ≤ (k.factorial : ℝ) / u ^ k + 1 := by
      have : 0 ≤ (k.factorial : ℝ) / u ^ k := by positivity
      linarith
    calc (seqAvg d l u (fun n e => Δbar n e * driftG d l β u q (net d l n e))) ^ 2
        ≤ seqAvg d l u (fun n e => (Δbar n e) ^ 2) * seqAvg d l u (fun n e => (driftG d l β u q (net d l n e)) ^ 2) := hcs
      _ ≤ ((16 * (d : ℝ) ^ 4 * (r : ℝ) ^ 2 / (V d l : ℝ)) * ((k.factorial : ℝ) / u ^ k + 1)) * (64 * q * (V d l : ℝ)) :=
          mul_le_mul hΔ_sq hg_sq h2 (by positivity)
      _ = (32 * (d : ℝ) ^ 2 * (r : ℝ)) ^ 2 * ((k.factorial : ℝ) / u ^ k + 1) * q := by
          field_simp [hV_pos.ne']; ring
      _ ≤ (32 * (d : ℝ) ^ 2 * (r : ℝ)) ^ 2 * ((k.factorial : ℝ) / u ^ k + 1) ^ 2 * q := by
          have hsq : ((k.factorial : ℝ) / u ^ k + 1) ≤ ((k.factorial : ℝ) / u ^ k + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hq0.le
      _ = (32 * (d : ℝ) ^ 2 * (r : ℝ) * ((k.factorial : ℝ) / u ^ k + 1) * Real.sqrt q) ^ 2 := by
          rw [mul_pow _ (Real.sqrt q) 2, Real.sq_sqrt hq0.le]; ring
  have habs_le : |seqAvg d l u (fun n e => Δbar n e * driftG d l β u q (net d l n e))| ≤
      32 * (d : ℝ) ^ 2 * (r : ℝ) * ((k.factorial : ℝ) / u ^ k + 1) * Real.sqrt q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hprod_sq).trans_eq (Real.sqrt_sq (by positivity))
  exact habs_le.trans (mul_le_mul_of_nonneg_right (ins_factor_le_exp hd hr2 hk1 (hk_le.trans (Nat.mul_le_mul_left (2 * d) hdist))) (Real.sqrt_nonneg q))

/-- Section 15.5 eq (Q13) swap drift bound for `F_q`:
`|E[F_q(σ * swap i j) - F_q(σ)]| ≤ 4 d² r^(2-d) + exp(C_ins_Q13 d * r * log(2 + r)) * √q`! -/
theorem drift_Fq_le_Q13 {d l r : ℕ} (hd : 3 ≤ d) {β q : ℝ} (hβ : 1 ≤ β)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr2 : 2 ≤ r)
    {i j : X d l} (hij : i ≠ j) (hdist : torusDist d (l + 3) i j ≤ r) :
    |avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ)| ≤
      4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) +
      Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  set u : ℝ := (r : ℝ) ^ (-(d : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  have hu_le_β : u ≤ β := by
    have h1 : u ≤ 1 := by
      dsimp only [u]; rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega)))
    linarith
  set k : ℕ := (swapWord i j).length
  rcases driftG_bounded d l β u q with ⟨B_g, hBg_nn, hBg⟩
  have hM_nn : (0 : ℝ) ≤ (k.factorial : ℝ) / u ^ k + 1 := by positivity
  have havg_z : avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ) =
      (1 / (V d l : ℝ)) * ∑ z : X d l,
        avg d l β (fun σ => F_q d l q (σ * Equiv.swap (i + z) (j + z)) - F_q d l q σ) := by
    simp_rw [drift_Fq_translate_eq β q i j]
    rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
  rw [havg_z]
  simp_rw [drift_Fq_z_decomp hq0 hq1 hu_pos hu_le_β hij]
  rw [Finset.sum_add_distrib, mul_add]
  have hmain_eq : (1 / (V d l : ℝ)) * ∑ z : X d l, seqAvg d l u (fun n e => driftDelta u i j z n e * driftG d l β u q (net d l n e)) =
      seqAvg d l u (fun n e => ((1 / (V d l : ℝ)) * ∑ z : X d l, driftDelta u i j z n e) * driftG d l β u q (net d l n e)) := by
    rw [← seqAvg_sum d l u univ (fun z n e => driftDelta u i j z n e * driftG d l β u q (net d l n e))
      (B := ((k.factorial : ℝ) / u ^ k + 1) * B_g) (mul_nonneg hM_nn hBg_nn)
      (fun z _ n e => by
        rw [abs_mul]; apply mul_le_mul _ (hBg _) (abs_nonneg _) hM_nn
        unfold driftDelta; dsimp only
        calc |(if subseqIn _ n e = _ then (k.factorial : ℝ) / u ^ k else 0) - (if subseqIn _ n e = [] then 1 else 0)|
            ≤ |if subseqIn _ n e = _ then (k.factorial : ℝ) / u ^ k else 0| + |if subseqIn _ n e = [] then (1 : ℝ) else 0| := abs_sub _ _
          _ ≤ (k.factorial : ℝ) / u ^ k + 1 := by
              apply add_le_add
              · split_ifs
                · exact (abs_of_nonneg (by positivity)).le
                · rw [abs_zero]; positivity
              · split_ifs <;> norm_num),
      ← seqAvg_mul_const]
    congr 1; funext n e; rw [← Finset.sum_mul]; ring
  rw [hmain_eq]
  have hmain_bd := drift_Fq_main_cs hd hβ hq0 hq1 hr2 hij hdist
  have herr_bd : ∀ z : X d l, |seqAvg d l u (driftErr β u q i j z)| ≤ 4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) :=
    drift_Fq_err_bd hβ hq0 hq1 hr2 hij hdist
  calc |seqAvg d l u (fun n e => ((1 / (V d l : ℝ)) * ∑ z : X d l, driftDelta u i j z n e) * driftG d l β u q (net d l n e)) +
        (1 / (V d l : ℝ)) * ∑ z : X d l, seqAvg d l u (driftErr β u q i j z)|
      ≤ |seqAvg d l u (fun n e => ((1 / (V d l : ℝ)) * ∑ z : X d l, driftDelta u i j z n e) * driftG d l β u q (net d l n e))| +
        |(1 / (V d l : ℝ)) * ∑ z : X d l, seqAvg d l u (driftErr β u q i j z)| := abs_add_le _ _
    _ ≤ Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q +
        4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) := by
        apply add_le_add hmain_bd
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (V d l : ℝ))]
        calc (1 / (V d l : ℝ)) * |∑ z : X d l, seqAvg d l u (driftErr β u q i j z)|
            ≤ (1 / (V d l : ℝ)) * ∑ z : X d l, |seqAvg d l u (driftErr β u q i j z)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, (4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => herr_bd z) (by positivity)
          _ = (1 / (V d l : ℝ)) * ((V d l : ℝ) * (4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)))) := by
              rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul]
          _ = _ := by rw [← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
    _ = _ := by ring

end SwapDriftQ13

section BoxIdentityQ14

/-- Box two-point same-cycle average `p_{L,r}` over ordered distinct pairs in `box d l 0 r`. -/
noncomputable def pLr (d l : ℕ) (β : ℝ) (r : ℕ) : ℝ :=
  let B := box d l 0 r
  (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) *
    ∑ i ∈ B, ∑ j ∈ B.erase i, avg d l β (fun σ => if j ∈ cycleFinset σ i then (1 : ℝ) else 0)

/-- Constant for eq (Q14). -/
noncomputable def C_Q14 (d : ℕ) (β : ℝ) : ℝ :=
  4 * (d : ℝ) ^ 2 + 3 + 7 * C_Q5 d β

lemma C_Q14_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_Q14 d β := by
  unfold C_Q14; have := C_Q5_pos hd hβ; positivity

private lemma torusDist_le_of_mem_box {d l r : ℕ} (hr : r ≤ l + 3) {i j : X d l}
    (hi : i ∈ box d l 0 r) (hj : j ∈ box d l 0 r) :
    torusDist d (l + 3) i j ≤ r := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  unfold torusDist
  rw [Finset.sup_le_iff]; intro a _
  unfold TorusModel.box at hi hj
  have hi_a : (i a).val < r := by simpa using (mem_filter.mp hi).2 a
  have hj_a : (j a).val < r := by simpa using (mem_filter.mp hj).2 a
  unfold LatticeNashFlows.zmodDist
  by_cases hle : (j a).val ≤ (i a).val
  · apply min_le_of_left_le
    have hsub : (i a - j a).val = (i a).val - (j a).val := by
      have h1 : ((i a).val - (j a).val : ℕ) < l + 3 := by omega
      have h2 : (((i a).val - (j a).val : ℕ) : ZMod (l + 3)) = i a - j a := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← h2, ZMod.val_natCast_of_lt h1]
    omega
  · push Not at hle
    apply min_le_of_right_le
    have hsub : (j a - i a).val = (j a).val - (i a).val := by
      have h1 : ((j a).val - (i a).val : ℕ) < l + 3 := by omega
      have h2 : (((j a).val - (i a).val : ℕ) : ZMod (l + 3)) = j a - i a := by
        rw [Nat.cast_sub hle.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← h2, ZMod.val_natCast_of_lt h1]
    have hneg : (-(i a - j a)).val = (j a).val - (i a).val := by
      have h1 : -(i a - j a) = j a - i a := by ring
      rw [h1, hsub]
    omega

private lemma avg_pow_len_eq_bL_cont (d l : ℕ) (β q : ℝ) (x : X d l) :
    avg d l β (fun σ => (1 - q) ^ len d l σ x) = bL_cont d l β q := by
  have hinv : ∀ y : X d l, avg d l β (fun σ => (1 - q) ^ len d l σ y) =
      avg d l β (fun σ => (1 - q) ^ len d l σ x) := by
    intro y
    rw [← avg_translate d l β (y - x) (fun σ => (1 - q) ^ len d l σ y)]
    congr 1; funext σ
    have hy : (Equiv.addRight (y - x)) x = y := by simp
    have hlen_z : ∀ z : X d l, len d l ((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹) ((Equiv.addRight z) x) = len d l σ x := by
      intro z
      have hiter : ∀ k : ℕ, (((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k]
            ((Equiv.addRight z) x) = (Equiv.addRight z) ((σ : X d l → X d l)^[k] x) := by
        intro k; induction k with
        | zero => rfl
        | succ k' ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
      obtain ⟨hp1, _, hit1, hmin1⟩ := len_spec d l σ x
      obtain ⟨hp2, _, hit2, hmin2⟩ := len_spec d l ((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹) ((Equiv.addRight z) x)
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin1 _ hp2 hlt ((Equiv.addRight z).injective (by rw [← hiter]; exact hit2))
      · exact hmin2 _ hp1 hgt (by rw [hiter, hit1])
    have hlen : len d l ((Equiv.addRight (y - x)) * σ * (Equiv.addRight (y - x))⁻¹) y = len d l σ x := by
      simpa [hy] using hlen_z (y - x)
    rw [hlen]
  unfold bL_cont Z_cond
  rw [avg_mul_const, avg_sum]
  simp_rw [hinv]
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  rw [Finset.sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]

private lemma softWeight_expect_boxBlocked (d l : ℕ) (σ : Equiv.Perm (X d l)) (q : ℝ) (B : Finset (X d l)) :
    ∑ ξ : SoftCfg d l, softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) =
      (1 / (B.card : ℝ)) * ∑ x ∈ B, (1 - q) ^ len d l σ x := by
  have hcard : ∀ ξ : SoftCfg d l, ((blockedSeam d l σ ξ ∩ B).card : ℝ) =
      ∑ x ∈ B, if x ∈ blockedSeam d l σ ξ then (1 : ℝ) else 0 := fun ξ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp [and_comm]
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
      · rintro rfl; exact ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩, x, mem_cycleFinset_self σ x, rfl⟩
    rw [hfilt, Finset.prod_singleton, card_cycleFinset, len_eq_cycleLen]
  calc ∑ ξ : SoftCfg d l, softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ))
      = (1 / (B.card : ℝ)) * ∑ ξ : SoftCfg d l, ∑ x ∈ B,
          if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ξ _
        rw [hcard ξ, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    _ = (1 / (B.card : ℝ)) * ∑ x ∈ B, ∑ ξ : SoftCfg d l, if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0 := by
        rw [Finset.sum_comm]
    _ = _ := by congr 1; exact Finset.sum_congr rfl fun x _ => hsingle x

private lemma box_active_sq_diff_le {d l r : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) (hr_lo : 2 * b0_coarse d β ≤ r) (hr_hi : r ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4) :
    let B := box d l 0 r
    |avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        (1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2) -
      (1 - bL_cont d l β q) ^ 2| ≤
      (2 + 3 * C_Q5 d β) * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
  intro B
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ0 : 0 ≤ β := by linarith
  have hb4 : 4 ≤ b0_coarse d β := b0_coarse_ge_4 d β
  have hr1 : 1 ≤ r := by omega
  have hB_card : B.card = r ^ d := card_box d l 0 r hr_hi
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by rw [hB_card]; exact pow_pos hr1 d)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hq0 : 0 < q := by
    have hBpos : 0 < B_boot d β := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb_pos
    have hkpos : (0 : ℝ) < (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _; exact Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos (mul_pos hBpos hkpos) hV_pos) hq_lo
  -- `E[Y] = bL_cont`:
  have hmean_Y : avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
      (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ))) = bL_cont d l β q := by
    simp_rw [softWeight_expect_boxBlocked]
    rw [avg_mul_const, avg_sum]
    simp_rw [avg_pow_len_eq_bL_cont]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hB_pos.ne', one_mul]
  -- Algebraic identity: `E[(1 - Y)^2] - (1 - bL_cont)^2 = E[(Y - bL_cont)^2]`
  let f2 (σ : Equiv.Perm (X d l)) : ℝ := ∑ ξ : SoftCfg d l, softWeight d l q ξ *
    (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2
  let f1 (σ : Equiv.Perm (X d l)) : ℝ := ∑ ξ : SoftCfg d l, softWeight d l q ξ *
    (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ))
  have hvar_eq : avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        (1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2) - (1 - bL_cont d l β q) ^ 2 =
      avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        ((((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL_cont d l β q) ^ 2) := by
    have h1 : ∀ σ, (∑ ξ : SoftCfg d l, softWeight d l q ξ *
          (1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2) =
        1 - 2 * f1 σ + f2 σ := fun σ => by
      have hpt : ∀ ξ : SoftCfg d l, softWeight d l q ξ * (1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2 =
          softWeight d l q ξ - 2 * (softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ))) +
          softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2 := fun _ => by ring
      rw [Finset.sum_congr rfl fun ξ _ => hpt ξ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_softWeight_eq_one]
    have h2 : ∀ σ, (∑ ξ : SoftCfg d l, softWeight d l q ξ *
          ((((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL_cont d l β q) ^ 2) =
        f2 σ - 2 * bL_cont d l β q * f1 σ + (bL_cont d l β q) ^ 2 := fun σ => by
      have hpt : ∀ ξ : SoftCfg d l, softWeight d l q ξ * ((((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL_cont d l β q) ^ 2 =
          softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2 -
          (2 * bL_cont d l β q) * (softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ))) +
          softWeight d l q ξ * (bL_cont d l β q) ^ 2 := fun _ => by ring
      rw [Finset.sum_congr rfl fun ξ _ => hpt ξ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, sum_softWeight_eq_one, one_mul]
    simp_rw [h1, h2]
    rw [avg_add, avg_sub, avg_const, avg_mul_const, avg_add, avg_sub, avg_mul_const, avg_const, hmean_Y]
    ring
  rw [hvar_eq]
  have hnn : 0 ≤ avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
      ((((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL_cont d l β q) ^ 2) :=
    avg_nonneg d l hβ0 fun σ => Finset.sum_nonneg fun ξ _ =>
      mul_nonneg (softWeight_nonneg d l hq0.le (by linarith) ξ) (sq_nonneg _)
  rw [abs_of_nonneg hnn]
  -- Take `N → ∞` limit of `BoxVarianceQ5.box_var_blockedFrac_Q5`:
  have hlim_eq : avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        ((((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL_cont d l β q) ^ 2) =
      avg d l β f2 - 2 * bL_cont d l β q * avg d l β f1 + (bL_cont d l β q) ^ 2 := by
    have h2 : ∀ σ, (∑ ξ : SoftCfg d l, softWeight d l q ξ *
          ((((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL_cont d l β q) ^ 2) =
        f2 σ - 2 * bL_cont d l β q * f1 σ + (bL_cont d l β q) ^ 2 := fun σ => by
      have hpt : ∀ ξ : SoftCfg d l, softWeight d l q ξ * ((((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL_cont d l β q) ^ 2 =
          softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2 -
          (2 * bL_cont d l β q) * (softWeight d l q ξ * (((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ))) +
          softWeight d l q ξ * (bL_cont d l β q) ^ 2 := fun _ => by ring
      rw [Finset.sum_congr rfl fun ξ _ => hpt ξ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, sum_softWeight_eq_one, one_mul]
    simp_rw [h2]; rw [avg_add, avg_sub, avg_mul_const, avg_const]
  rw [hlim_eq]
  have htend : Filter.Tendsto
      (fun N : ℕ => discAvg d l N β f2 - 2 * bL d l N (β / (N : ℝ)) q * discAvg d l N β f1 + (bL d l N (β / (N : ℝ)) q) ^ 2)
      Filter.atTop (nhds (avg d l β f2 - 2 * bL_cont d l β q * avg d l β f1 + (bL_cont d l β q) ^ 2)) :=
    ((tendsto_discAvg_avg d l β hβ0 f2).sub
      ((tendsto_const_nhds.mul (tendsto_bL_cont d l hβ0 q)).mul (tendsto_discAvg_avg d l β hβ0 f1))).add
      ((tendsto_bL_cont d l hβ0 q).pow 2)
  apply le_of_tendsto htend
  refine Filter.eventually_atTop.mpr ⟨N_Q5 d l β r q, fun N hN => ?_⟩
  have hdisc_eq : discAvg d l N β f2 - 2 * bL d l N (β / (N : ℝ)) q * discAvg d l N β f1 + (bL d l N (β / (N : ℝ)) q) ^ 2 =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N (β / (N : ℝ)) q cfg *
        ((((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ B).card : ℝ) / (B.card : ℝ)) -
          bL d l N (β / (N : ℝ)) q) ^ 2 := by
    rw [Fintype.sum_prod_type]
    unfold discAvg jointWeight; dsimp only
    have h1 : ∀ ω : SwitchCfg d l N,
        ∑ ξ : SoftCfg d l, bernWeight d l N (β / (N : ℝ)) ω * softWeight d l q ξ *
          ((((blockedSeam d l (permOf d l N ω) ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL d l N (β / (N : ℝ)) q) ^ 2 =
        bernWeight d l N (β / (N : ℝ)) ω * f2 (permOf d l N ω) -
        2 * bL d l N (β / (N : ℝ)) q * (bernWeight d l N (β / (N : ℝ)) ω * f1 (permOf d l N ω)) +
        (bL d l N (β / (N : ℝ)) q) ^ 2 * bernWeight d l N (β / (N : ℝ)) ω := fun ω => by
      have hpt : ∀ ξ : SoftCfg d l,
          bernWeight d l N (β / (N : ℝ)) ω * softWeight d l q ξ *
            ((((blockedSeam d l (permOf d l N ω) ξ ∩ B).card : ℝ) / (B.card : ℝ)) - bL d l N (β / (N : ℝ)) q) ^ 2 =
          bernWeight d l N (β / (N : ℝ)) ω * (softWeight d l q ξ * (((blockedSeam d l (permOf d l N ω) ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2) -
          2 * bL d l N (β / (N : ℝ)) q * bernWeight d l N (β / (N : ℝ)) ω *
            (softWeight d l q ξ * (((blockedSeam d l (permOf d l N ω) ξ ∩ B).card : ℝ) / (B.card : ℝ))) +
          ((bL d l N (β / (N : ℝ)) q) ^ 2 * bernWeight d l N (β / (N : ℝ)) ω) * softWeight d l q ξ := fun _ => by ring
      rw [Finset.sum_congr rfl fun ξ _ => hpt ξ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_softWeight_eq_one, mul_one]
      dsimp only [f1, f2]; ring
    rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_bernWeight_eq_one, mul_one]
  rw [hdisc_eq]
  exact box_var_blockedFrac_Q5 hd hβ hL hr_lo hr_hi hq_lo hq_hi hN 0

private lemma box_sHit_avg_cont_Q5 {d l r : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) (hr_lo : 2 * b0_coarse d β ≤ r) (hr_hi : r ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (x : X d l) :
    (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l 0 r).erase x, avg d l β (fun σ => hitWeightTo σ {x} (1 - q) i) ≤
      C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  rw [← avg_sum, ← avg_mul_const]
  apply avg_le_of_eventually_discAvg_le d l β (by linarith)
  refine Filter.eventually_atTop.mpr ⟨N_Q5 d l β r q, fun N hN => ?_⟩
  have hrew : discAvg d l N β (fun σ => (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l 0 r).erase x, hitWeightTo σ {x} (1 - q) i) =
      (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l 0 r).erase x, sHit d l N (β / (N : ℝ)) q i x := by
    unfold discAvg sHit
    simp_rw [← mul_assoc, mul_comm (bernWeight _ _ _ _ _) (1 / (r : ℝ) ^ d), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrew]
  exact box_sHit_avg_Q5 hd hβ hL hr_lo hr_hi hq_lo hq_hi hN 0 x

/-- Section 15.5 eq (Q14):
`|2 * pLr d l β r - (1 - bL_cont d l β q)^2| ≤ C_Q14 d β * (r^(2-d) + (q * V)⁻¹) + exp(C_ins_Q13 d * r * log(2+r)) * √q`! -/
theorem two_pLr_sub_sq_Q14 {d l r : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) (hr_lo : 2 * b0_coarse d β ≤ r) (hr_hi : r ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4) :
    |2 * pLr d l β r - (1 - bL_cont d l β q) ^ 2| ≤
      C_Q14 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) +
      Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q := by
  classical
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hb4 : 4 ≤ b0_coarse d β := b0_coarse_ge_4 d β
  have hr8 : 8 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hq0 : 0 < q := by
    have hBpos : 0 < B_boot d β := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb_pos
    have hkpos : (0 : ℝ) < (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _; exact Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos (mul_pos hBpos hkpos) hV_pos) hq_lo
  set B := box d l 0 r
  have hB_card : B.card = r ^ d := card_box d l 0 r hr_hi
  have hB_ge8 : 8 ≤ B.card := by
    rw [hB_card]
    calc 8 ≤ 8 ^ 1 := by norm_num
      _ ≤ r ^ 1 := Nat.pow_le_pow_left hr8 1
      _ ≤ r ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hB_cardR : (B.card : ℝ) = (r : ℝ) ^ d := by rw [hB_card, Nat.cast_pow]
  have hM_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < (B.card : ℝ) - 1 := by
    have : (8 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge8
    linarith
  set P_den : ℝ := (B.card : ℝ) * ((B.card : ℝ) - 1)
  have hP_pos : 0 < P_den := mul_pos hM_pos hM1_pos
  -- Average `F_q_swap_identity` over ordered distinct pairs `(i, j)` in `B`:
  let S_drift : ℝ := (1 / P_den) * ∑ i ∈ B, ∑ j ∈ B.erase i,
    avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ)
  let S_act : ℝ := (1 / P_den) * ∑ i ∈ B, ∑ j ∈ B.erase i,
    avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
      (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0))
  let S_hit : ℝ := (1 / P_den) * ∑ i ∈ B, ∑ j ∈ B.erase i,
    (avg d l β (fun σ => hitWeightTo σ {j} (1 - q) i) + avg d l β (fun σ => hitWeightTo σ {i} (1 - q) j))
  have hid : 2 * pLr d l β r - S_act = S_drift + S_hit := by
    have hpt : ∀ i ∈ B, ∀ j ∈ B.erase i,
        avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ) +
        avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
          (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0)) =
        2 * avg d l β (fun σ => if j ∈ cycleFinset σ i then (1 : ℝ) else 0) -
        (avg d l β (fun σ => hitWeightTo σ {j} (1 - q) i) + avg d l β (fun σ => hitWeightTo σ {i} (1 - q) j)) := by
      intro i _ j hj
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      rw [← avg_add, ← avg_mul_const, ← avg_add, ← avg_sub]
      congr 1; funext σ
      have hsw := (F_q_swap_identity hq0.le (by linarith) σ hij).1
      have h2 : 2 * (if j ∈ cycleFinset σ i then (1 : ℝ) else 0) = if j ∈ cycleFinset σ i then (2 : ℝ) else 0 := by
        split_ifs <;> ring
      rw [h2]; linarith
    have hsum : ∑ i ∈ B, ∑ j ∈ B.erase i,
          (avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ) +
           avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
             (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0))) =
        ∑ i ∈ B, ∑ j ∈ B.erase i,
          (2 * avg d l β (fun σ => if j ∈ cycleFinset σ i then (1 : ℝ) else 0) -
           (avg d l β (fun σ => hitWeightTo σ {j} (1 - q) i) + avg d l β (fun σ => hitWeightTo σ {i} (1 - q) j))) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have h1 := congrArg (fun t => (1 / P_den) * t) hsum
    dsimp only [pLr, S_drift, S_act, S_hit] at h1 ⊢
    linarith
  -- 1. Bound `|S_drift|` via `drift_Fq_le_Q13`:
  have hdrift_bd : |S_drift| ≤
      4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) +
      Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q := by
    dsimp only [S_drift]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / P_den)]
    have hpair_card : (∑ i ∈ B, ((B.erase i).card : ℝ)) = P_den := by
      have h1 : ∀ i ∈ B, ((B.erase i).card : ℝ) = (B.card : ℝ) - 1 := fun i hi => by
        rw [card_erase_of_mem hi, Nat.cast_sub (by omega : 1 ≤ B.card), Nat.cast_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    calc (1 / P_den) * |∑ i ∈ B, ∑ j ∈ B.erase i, avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ)|
        ≤ (1 / P_den) * ∑ i ∈ B, ∑ j ∈ B.erase i, |avg d l β (fun σ => F_q d l q (σ * Equiv.swap i j) - F_q d l q σ)| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
      _ ≤ (1 / P_den) * ∑ i ∈ B, ∑ _j ∈ B.erase i,
            (4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) +
              Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro i hi
          apply Finset.sum_le_sum; intro j hj
          exact drift_Fq_le_Q13 hd hβ1 hq0 (by linarith) hr2 (mem_erase.mp hj).1.symm
            (torusDist_le_of_mem_box hr_hi hi (mem_of_mem_erase hj))
      _ = (1 / P_den) * (P_den * (4 * (d : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) +
            Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q)) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hpair_card]
      _ = _ := by rw [← mul_assoc, one_div_mul_cancel hP_pos.ne', one_mul]
  -- 2. Bound `|S_hit| ≤ 4 * C_Q5 * (r^(2-d) + (q * V)⁻¹)`:
  have hhit_bd : |S_hit| ≤ 4 * C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
    have hnn : 0 ≤ S_hit := by
      dsimp only [S_hit]
      apply mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg
        (avg_nonneg d l (by linarith) fun σ => by unfold hitWeightTo; split_ifs; exact pow_nonneg (by linarith) _; exact le_rfl)
        (avg_nonneg d l (by linarith) fun σ => by unfold hitWeightTo; split_ifs; exact pow_nonneg (by linarith) _; exact le_rfl))
    rw [abs_of_nonneg hnn]
    have hswap : ∑ i ∈ B, ∑ j ∈ B.erase i, avg d l β (fun σ => hitWeightTo σ {j} (1 - q) i) =
        ∑ j ∈ B, ∑ i ∈ B.erase j, avg d l β (fun σ => hitWeightTo σ {j} (1 - q) i) := by
      have hrew : ∀ f : X d l → X d l → ℝ,
          ∑ i ∈ B, ∑ j ∈ B.erase i, f i j = ∑ i ∈ B, ∑ j ∈ B, if j ≠ i then f i j else 0 := fun f => by
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_filter]; congr 1; ext j; simp [mem_erase, mem_filter, and_comm]
      rw [hrew, Finset.sum_comm, hrew]
      apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    have hS_hit_eq : S_hit = (2 / P_den) * ∑ x ∈ B, ∑ i ∈ B.erase x, avg d l β (fun σ => hitWeightTo σ {x} (1 - q) i) := by
      dsimp only [S_hit]
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]; ring
    rw [hS_hit_eq]
    have hratio : 2 * (B.card : ℝ) / ((B.card : ℝ) - 1) ≤ 4 := by
      rw [div_le_iff₀ hM1_pos]
      have : (8 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge8
      linarith
    calc (2 / P_den) * ∑ x ∈ B, ∑ i ∈ B.erase x, avg d l β (fun σ => hitWeightTo σ {x} (1 - q) i)
        = (2 / ((B.card : ℝ) - 1)) * ∑ x ∈ B, ((1 / (r : ℝ) ^ d) * ∑ i ∈ B.erase x, avg d l β (fun σ => hitWeightTo σ {x} (1 - q) i)) := by
          dsimp only [P_den]; rw [hB_cardR]; conv_rhs => rw [← Finset.mul_sum]
          have hr1ne : (r : ℝ) ^ d - 1 ≠ 0 := by rw [← hB_cardR]; exact hM1_pos.ne'
          field_simp [(pow_pos hr_pos d).ne', hr1ne]
      _ ≤ (2 / ((B.card : ℝ) - 1)) * ∑ _x ∈ B, (C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => box_sHit_avg_cont_Q5 hd hβ hL hr_lo hr_hi hq_lo hq_hi x)
            (div_nonneg (by norm_num) hM1_pos.le)
      _ = (2 * (B.card : ℝ) / ((B.card : ℝ) - 1)) * (C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * (C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹)) :=
          mul_le_mul_of_nonneg_right hratio
            (mul_nonneg (C_Q5_pos hd hβ1).le (add_nonneg (Real.rpow_nonneg hr_pos.le _) (inv_nonneg.mpr (mul_pos hq0 hV_pos).le)))
      _ = _ := by ring
  -- 3. Compare `S_act` with `E[(1 - |blockedSeam ∩ B|/|B|)^2]` (error `≤ 1 / |B| ≤ r^(2-d)`):
  let S_act_sq : ℝ := avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
    (1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2)
  have hact_cmp : |S_act - S_act_sq| ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    have hS_act_rew : S_act = avg d l β (fun σ => ∑ ξ : SoftCfg d l, softWeight d l q ξ *
        ((((B \ blockedSeam d l σ ξ).card : ℝ) * (((B \ blockedSeam d l σ ξ).card : ℝ) - 1)) / P_den)) := by
      dsimp only [S_act]
      simp_rw [← avg_sum]
      rw [← avg_mul_const]
      congr 1; funext σ
      have hsum_i : ∀ i ∈ B, ∑ j ∈ B.erase i, ∑ ξ : SoftCfg d l, softWeight d l q ξ *
            (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0) =
          ∑ ξ : SoftCfg d l, softWeight d l q ξ *
            ∑ j ∈ B.erase i, if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0 := fun i _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
      calc (1 / P_den) * ∑ i ∈ B, ∑ j ∈ B.erase i, ∑ ξ : SoftCfg d l, softWeight d l q ξ *
            (if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0)
          = (1 / P_den) * ∑ ξ : SoftCfg d l, softWeight d l q ξ *
              ∑ i ∈ B, ∑ j ∈ B.erase i, if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0 := by
            congr 1
            rw [Finset.sum_congr rfl hsum_i, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro ξ _
            rw [← Finset.mul_sum]
        _ = ∑ ξ : SoftCfg d l, softWeight d l q ξ *
              ((∑ i ∈ B, ∑ j ∈ B.erase i, if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0) / P_den) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ξ _; ring
        _ = _ := by
            apply Finset.sum_congr rfl; intro ξ _
            congr 2
            set A := B \ blockedSeam d l σ ξ
            have hinner : ∀ i ∈ B, (∑ j ∈ B.erase i, if i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ then (1 : ℝ) else 0) =
                if i ∈ A then ((A.card : ℝ) - 1) else 0 := by
              intro i hi
              by_cases hiA : i ∈ A
              · rw [if_pos hiA]
                have hiB : i ∉ blockedSeam d l σ ξ := (mem_sdiff.mp hiA).2
                have hfilt : (B.erase i).filter (fun j => i ∉ blockedSeam d l σ ξ ∧ j ∉ blockedSeam d l σ ξ) = A.erase i := by
                  ext j; simp only [mem_filter, mem_erase, mem_sdiff, A]
                  exact ⟨fun ⟨⟨hne, hjB⟩, _, hjnb⟩ => ⟨hne, hjB, hjnb⟩, fun ⟨hne, hjB, hjnb⟩ => ⟨⟨hne, hjB⟩, hiB, hjnb⟩⟩
                rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
                  card_erase_of_mem hiA, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hiA⟩), Nat.cast_one]
              · rw [if_neg hiA]
                have hiB : i ∈ blockedSeam d l σ ξ := by
                  by_contra hnb; exact hiA (mem_sdiff.mpr ⟨hi, hnb⟩)
                exact Finset.sum_eq_zero fun j _ => by simp [hiB]
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
            have hfiltA : B.filter (fun i => i ∈ A) = A := by
              ext i; simp only [mem_filter, mem_sdiff, A]
              exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩
            rw [hfiltA, Finset.sum_const, nsmul_eq_mul]
    --Wait: `S_act` had `avg_sum` outside; let's compute `S_act - S_act_sq` directly cleanly!
    have hpt_bd : ∀ (σ : Equiv.Perm (X d l)) (ξ : SoftCfg d l),
        |(((B \ blockedSeam d l σ ξ).card : ℝ) * (((B \ blockedSeam d l σ ξ).card : ℝ) - 1)) / P_den -
          (1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2| ≤ 1 / (B.card : ℝ) := by
      intro σ ξ
      set aN := (B \ blockedSeam d l σ ξ).card
      have hsum_card : aN + (blockedSeam d l σ ξ ∩ B).card = B.card := by
        have h1 := Finset.card_sdiff_add_card_inter B (blockedSeam d l σ ξ)
        rw [Finset.inter_comm] at h1; exact h1
      have ha_le : aN ≤ B.card := by omega
      have h1_sub : 1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ) = (aN : ℝ) / (B.card : ℝ) := by
        have hcast : (aN : ℝ) + ((blockedSeam d l σ ξ ∩ B).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsum_card
        field_simp [hM_pos.ne']; linarith
      rw [h1_sub]
      have hdiff_eq : (aN : ℝ) * ((aN : ℝ) - 1) / P_den - ((aN : ℝ) / (B.card : ℝ)) ^ 2 =
          -((aN : ℝ) * ((B.card : ℝ) - (aN : ℝ))) / ((B.card : ℝ) ^ 2 * ((B.card : ℝ) - 1)) := by
        dsimp only [P_den]; field_simp [hM_pos.ne', hM1_pos.ne']; ring
      rw [hdiff_eq, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B.card : ℝ) ^ 2 * ((B.card : ℝ) - 1))]
      have ha_leR : (aN : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast ha_le
      have hnum_nn : 0 ≤ (aN : ℝ) * ((B.card : ℝ) - (aN : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      rw [abs_of_nonneg hnum_nn, div_le_div_iff₀ (by positivity) hM_pos, one_mul]
      have hprod_le : (aN : ℝ) * ((B.card : ℝ) - (aN : ℝ)) ≤ (B.card : ℝ) * ((B.card : ℝ) - 1) := by
        by_cases ha0 : aN = 0
        · rw [ha0]; simp; exact mul_nonneg hM_pos.le hM1_pos.le
        · have ha1 : (1 : ℝ) ≤ (aN : ℝ) := by exact_mod_cast (show 1 ≤ aN by omega)
          exact mul_le_mul ha_leR (by linarith) (by linarith) hM_pos.le
      nlinarith [hM_pos]
    have hinvB_le : 1 / (B.card : ℝ) ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
      rw [hB_cardR, one_div]
      have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
        rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hr_pos.le]
        congr 1; have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega); linarith
      rw [hr_inv]
      exact inv_anti₀ (pow_pos hr_pos (d - 2)) (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ r by omega)) (by omega))
    rw [hS_act_rew]
    dsimp only [S_act_sq]
    rw [← avg_sub]
    refine (avg_abs_le d l (by linarith) _).trans ?_
    calc avg d l β (fun σ => |∑ ξ : SoftCfg d l, softWeight d l q ξ *
            ((((B \ blockedSeam d l σ ξ).card : ℝ) * (((B \ blockedSeam d l σ ξ).card : ℝ) - 1)) / P_den) -
            ∑ ξ : SoftCfg d l, softWeight d l q ξ * (1 - ((blockedSeam d l σ ξ ∩ B).card : ℝ) / (B.card : ℝ)) ^ 2|)
        ≤ avg d l β (fun _ => 1 / (B.card : ℝ)) := by
          apply avg_mono d l β (by linarith); intro σ
          rw [← Finset.sum_sub_distrib]
          calc |∑ ξ : SoftCfg d l, (softWeight d l q ξ * _ - softWeight d l q ξ * _)|
              ≤ ∑ ξ : SoftCfg d l, |softWeight d l q ξ * _ - softWeight d l q ξ * _| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ ξ : SoftCfg d l, softWeight d l q ξ * (1 / (B.card : ℝ)) := by
                apply Finset.sum_le_sum; intro ξ _
                rw [← mul_sub, abs_mul, abs_of_nonneg (softWeight_nonneg d l hq0.le (by linarith) ξ)]
                exact mul_le_mul_of_nonneg_left (hpt_bd σ ξ) (softWeight_nonneg d l hq0.le (by linarith) ξ)
            _ = 1 / (B.card : ℝ) := by rw [← Finset.sum_mul, sum_softWeight_eq_one, one_mul]
      _ = 1 / (B.card : ℝ) := avg_const d l β _
      _ ≤ (r : ℝ) ^ (2 - (d : ℝ)) := hinvB_le
  -- 4. Combine `hid`, `hdrift_bd`, `hhit_bd`, `hact_cmp`, and `box_active_sq_diff_le`:
  have hvar_bd := box_active_sq_diff_le hd hβ hL hr_lo hr_hi hq_lo hq_hi
  have htri : |2 * pLr d l β r - (1 - bL_cont d l β q) ^ 2| ≤
      |S_drift| + |S_hit| + |S_act - S_act_sq| + |S_act_sq - (1 - bL_cont d l β q) ^ 2| := by
    have heq : 2 * pLr d l β r - (1 - bL_cont d l β q) ^ 2 =
        S_drift + S_hit + (S_act - S_act_sq) + (S_act_sq - (1 - bL_cont d l β q) ^ 2) := by linarith [hid]
    rw [heq]
    calc |S_drift + S_hit + (S_act - S_act_sq) + (S_act_sq - (1 - bL_cont d l β q) ^ 2)|
        ≤ |S_drift + S_hit + (S_act - S_act_sq)| + |S_act_sq - (1 - bL_cont d l β q) ^ 2| := abs_add_le _ _
      _ ≤ (|S_drift + S_hit| + |S_act - S_act_sq|) + |S_act_sq - (1 - bL_cont d l β q) ^ 2| := by
          linarith [abs_add_le (S_drift + S_hit) (S_act - S_act_sq)]
      _ ≤ ((|S_drift| + |S_hit|) + |S_act - S_act_sq|) + |S_act_sq - (1 - bL_cont d l β q) ^ 2| := by
          linarith [abs_add_le S_drift S_hit]
      _ = _ := by ring
  have ht_nn : 0 ≤ (q * (V d l : ℝ))⁻¹ := inv_nonneg.mpr (mul_pos hq0 hV_pos).le
  unfold C_Q14
  have h4d_nn : 0 ≤ (4 * (d : ℝ) ^ 2 + 1) * (q * (V d l : ℝ))⁻¹ := by positivity
  linarith [htri, hdrift_bd, hhit_bd, hact_cmp, hvar_bd, h4d_nn]

end BoxIdentityQ14

section CycleWindowBound

/-- Exact paper function `Z(t) = log(e + t) / log(log(e^e + t))`. -/
noncomputable def Z_fn (t : ℝ) : ℝ :=
  Real.log (Real.exp 1 + t) / Real.log (Real.log (Real.exp (Real.exp 1) + t))

/-- Exact paper function `Φ(t) = Z(t)^(2 - d)`. -/
noncomputable def Φ_fn (d : ℕ) (t : ℝ) : ℝ :=
  (Z_fn t) ^ (2 - (d : ℝ))

lemma Z_fn_pos {t : ℝ} (ht : 0 ≤ t) : 0 < Z_fn t := by
  unfold Z_fn
  have hnum : 1 ≤ Real.log (Real.exp 1 + t) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + t) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hden : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + t)) := by
    have hinner : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + t) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp (Real.exp 1)).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + t) := Real.log_le_log (Real.exp_pos _) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) + t)) := Real.log_le_log (Real.exp_pos 1) hinner
  exact div_pos (by linarith) (by linarith)

lemma Z_fn_le_log {t : ℝ} (ht : 0 ≤ t) : Z_fn t ≤ Real.log (Real.exp 1 + t) := by
  unfold Z_fn
  have hnum : 1 ≤ Real.log (Real.exp 1 + t) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + t) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hden : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + t)) := by
    have hinner : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + t) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp (Real.exp 1)).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + t) := Real.log_le_log (Real.exp_pos _) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) + t)) := Real.log_le_log (Real.exp_pos 1) hinner
  exact div_le_self (by linarith) hden

lemma Φ_fn_pos (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < Φ_fn d t :=
  Real.rpow_pos_of_pos (Z_fn_pos ht) _

/-- Elementary bound `n ^ (-3/8) ≤ C_pow_Φ d * Φ_fn d n` for all `4 ≤ n` and `3 ≤ d`. -/
noncomputable def C_pow_Φ (d : ℕ) : ℝ :=
  ((8 * ((d : ℝ) - 2) / 3) ^ (d - 2)) * (2 : ℝ) ^ (3 / 8 : ℝ)

lemma C_pow_Φ_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C_pow_Φ d := by
  unfold C_pow_Φ
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have : 0 < 8 * ((d : ℝ) - 2) / 3 := by linarith
  positivity

private lemma rpow_neg_38_le_Φ {d n : ℕ} (hd : 3 ≤ d) (hn : 4 ≤ n) :
    (n : ℝ) ^ (-(3 / 8 : ℝ)) ≤ C_pow_Φ d * Φ_fn d (n : ℝ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hZ_pos : 0 < Z_fn (n : ℝ) := Z_fn_pos (by linarith)
  set α : ℝ := 3 / (8 * ((d : ℝ) - 2))
  have hα_pos : 0 < α := div_pos (by norm_num) (by linarith)
  have hlog_le : Real.log (Real.exp 1 + (n : ℝ)) ≤ (1 / α) * (2 * (n : ℝ)) ^ α := by
    have hle2n : Real.exp 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    have h1 : Real.log (Real.exp 1 + (n : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) hle2n
    have h2 : α * Real.log (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ α := by
      have h3 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ)) α)
      rw [Real.log_rpow (by positivity)] at h3
      linarith
    have h4 : Real.log (2 * (n : ℝ)) ≤ (1 / α) * (2 * (n : ℝ)) ^ α := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hα_pos]; exact h2
    exact h1.trans h4
  have hZ_le : Z_fn (n : ℝ) ≤ (1 / α) * (2 * (n : ℝ)) ^ α :=
    (Z_fn_le_log (by linarith)).trans hlog_le
  have hZ_pow : (Z_fn (n : ℝ)) ^ (d - 2) ≤ C_pow_Φ d * (n : ℝ) ^ (3 / 8 : ℝ) := by
    have h1 := pow_le_pow_left₀ hZ_pos.le hZ_le (d - 2)
    rw [mul_pow, ← Real.rpow_natCast ((2 * (n : ℝ)) ^ α) (d - 2), ← Real.rpow_mul (by positivity)] at h1
    have hexp : α * ((d - 2 : ℕ) : ℝ) = 3 / 8 := by
      rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
      dsimp only [α]; field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]
    rw [hexp, Real.mul_rpow (by norm_num) hn_pos.le] at h1
    have hinvα : 1 / α = 8 * ((d : ℝ) - 2) / 3 := by dsimp only [α]; field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]
    rw [hinvα] at h1
    unfold C_pow_Φ
    linarith
  have hΦ_eq : Φ_fn d (n : ℝ) = ((Z_fn (n : ℝ)) ^ (d - 2))⁻¹ := by
    unfold Φ_fn
    rw [← Real.rpow_natCast (Z_fn (n : ℝ)) (d - 2), ← Real.rpow_neg hZ_pos.le]
    congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
  have h38_eq : (n : ℝ) ^ (-(3 / 8 : ℝ)) = ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ := Real.rpow_neg hn_pos.le _
  rw [hΦ_eq, h38_eq, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (pow_pos hZ_pos _), one_mul]
  linarith [hZ_pow]

/-- Calibration constant `c_cal d = 1 / (8 * C_ins_Q13 d)`. -/
noncomputable def c_cal (d : ℕ) : ℝ :=
  1 / (8 * C_ins_Q13 d)

lemma c_cal_pos (d : ℕ) : 0 < c_cal d := by
  unfold c_cal; have := C_ins_Q13_pos d; positivity

/-- Cycle-window probability constant `C_win d β`. -/
noncomputable def C_win (d : ℕ) (β : ℝ) : ℝ :=
  max (((2 * (b0_coarse d β : ℝ) + 1) / c_cal d) ^ (d - 2))
    (8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) + 20 * C_Q14 d β + 16 * C_pow_Φ d)

lemma C_win_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_win d β := by
  unfold C_win
  have := c_cal_pos d
  have := C_Q14_pos hd hβ
  have := C_pow_Φ_pos hd
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Continuous-time cycle-window bound:
`P(n ≤ len x ≤ m) ≤ C_win d β * (Φ_fn d n + m / V)`! -/
theorem prob_cycle_window_le {d l n m : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) (hn4 : 4 ≤ n) (hnm : n ≤ m) (hmV : m ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m : ℝ)))
    (x : X d l) :
    avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0) ≤
      C_win d β * (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)) := by
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΦ_pos : 0 < Φ_fn d (n : ℝ) := Φ_fn_pos d (by positivity)
  have hZ_pos : 0 < Z_fn (n : ℝ) := Z_fn_pos (by positivity)
  have hcal_pos : 0 < c_cal d := c_cal_pos d
  have hprob_le1 : avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0) ≤ 1 :=
    (avg_mono d l β (by linarith) _ (fun _ => 1) fun _ => by split_ifs <;> norm_num).trans_eq (avg_const d l β 1)
  set r : ℕ := Nat.floor (c_cal d * Z_fn (n : ℝ))
  -- Case 1: `r < 2 * b0_coarse d β` (small `n` regime, bound `Pr ≤ 1 ≤ C_win * Φ_fn d n`)!
  by_cases hr_small : r < 2 * b0_coarse d β
  · have hZ_ub : Z_fn (n : ℝ) ≤ (2 * (b0_coarse d β : ℝ) + 1) / c_cal d := by
      have hlt : c_cal d * Z_fn (n : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hr_le : (r : ℝ) ≤ 2 * (b0_coarse d β : ℝ) := by exact_mod_cast le_of_lt hr_small
      rw [le_div_iff₀ hcal_pos]; linarith
    have h1_le : 1 ≤ ((2 * (b0_coarse d β : ℝ) + 1) / c_cal d) ^ (d - 2) * Φ_fn d (n : ℝ) := by
      have hΦ_eq : Φ_fn d (n : ℝ) = ((Z_fn (n : ℝ)) ^ (d - 2))⁻¹ := by
        unfold Φ_fn
        rw [← Real.rpow_natCast (Z_fn (n : ℝ)) (d - 2), ← Real.rpow_neg hZ_pos.le]
        congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
      rw [hΦ_eq, ← div_eq_mul_inv, one_le_div (pow_pos hZ_pos _)]
      exact pow_le_pow_left₀ hZ_pos.le hZ_ub (d - 2)
    have hC_ge : ((2 * (b0_coarse d β : ℝ) + 1) / c_cal d) ^ (d - 2) ≤ C_win d β := le_max_left _ _
    have hmV_nn : 0 ≤ C_win d β * ((m : ℝ) / (V d l : ℝ)) := mul_nonneg (C_win_pos hd hβ1).le (by positivity)
    calc avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0)
        ≤ 1 := hprob_le1
      _ ≤ ((2 * (b0_coarse d β : ℝ) + 1) / c_cal d) ^ (d - 2) * Φ_fn d (n : ℝ) := h1_le
      _ ≤ C_win d β * Φ_fn d (n : ℝ) := mul_le_mul_of_nonneg_right hC_ge hΦ_pos.le
      _ ≤ C_win d β * (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)) := by linarith
  -- Case 2: Main regime `2 * b0_coarse d β ≤ r`!
  push Not at hr_small
  have hb4 : 4 ≤ b0_coarse d β := b0_coarse_ge_4 d β
  have hr8 : 8 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_le_cZ : (r : ℝ) ≤ c_cal d * Z_fn (n : ℝ) := Nat.floor_le (mul_nonneg hcal_pos.le hZ_pos.le)
  have hcZ_le_2r : c_cal d * Z_fn (n : ℝ) ≤ 2 * (r : ℝ) := by
    have h1 : c_cal d * Z_fn (n : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    linarith
  have hr_hi : r ≤ l + 3 := by
    have hR : (r : ℝ) ≤ (l + 3 : ℝ) := by
      have hV_ge3 : (3 : ℝ) ≤ (V d l : ℝ) := by
        unfold V
        have h1 : 3 ≤ l + 3 := by omega
        have h2 : 3 ≤ (l + 3) ^ d := by
          calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ (l + 3) ^ 1 := Nat.pow_le_pow_left h1 1
            _ ≤ (l + 3) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h2
      have hnV : (n : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast (hnm.trans hmV)
      have he_le : Real.exp 1 + (n : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (d + 1) := by
        have hlt := Real.exp_one_lt_d9
        have h2V : Real.exp 1 + (n : ℝ) ≤ 2 * (V d l : ℝ) := by linarith
        have h3l : (2 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ l + 3 by omega)
        have hVeq : (V d l : ℝ) = ((l + 3 : ℕ) : ℝ) ^ d := by unfold V; rw [Nat.cast_pow]
        rw [hVeq] at h2V
        rw [pow_succ']
        calc Real.exp 1 + (n : ℝ) ≤ 2 * ((l + 3 : ℕ) : ℝ) ^ d := h2V
          _ ≤ ((l + 3 : ℕ) : ℝ) * ((l + 3 : ℕ) : ℝ) ^ d := mul_le_mul_of_nonneg_right h3l (by positivity)
      have hlog_le : Real.log (Real.exp 1 + (n : ℝ)) ≤ ((d : ℝ) + 1) * ((l + 3 : ℕ) : ℝ) := by
        calc Real.log (Real.exp 1 + (n : ℝ))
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
      calc (r : ℝ) ≤ c_cal d * Z_fn (n : ℝ) := hr_le_cZ
        _ ≤ c_cal d * Real.log (Real.exp 1 + (n : ℝ)) := mul_le_mul_of_nonneg_left (Z_fn_le_log (by positivity)) hcal_pos.le
        _ ≤ c_cal d * (((d : ℝ) + 1) * ((l + 3 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hcal_pos.le
        _ = (c_cal d * ((d : ℝ) + 1)) * ((l + 3 : ℕ) : ℝ) := by ring
        _ ≤ 1 * ((l + 3 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
        _ = (l + 3 : ℝ) := by push_cast; ring
    have hR' : (r : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by push_cast; exact hR
    exact_mod_cast hR'
  -- Set `q₁ = 1 / n` and `q₂ = 1 / (4 * m)`:
  set q₁ : ℝ := 1 / (n : ℝ)
  set q₂ : ℝ := 1 / (4 * (m : ℝ))
  have hq2_pos : 0 < q₂ := by positivity
  have hq2_le_q1 : q₂ ≤ q₁ := by
    dsimp only [q₁, q₂]; rw [div_le_div_iff₀ (by positivity) hn_pos, one_mul, one_mul]
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hq1_le_4 : q₁ ≤ 1 / 4 := by
    dsimp only [q₁]; rw [div_le_div_iff₀ hn_pos (by norm_num), one_mul, one_mul]
    exact_mod_cast hn4
  have hq1_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q₁ := hq2_lo.trans hq2_le_q1
  have hq2_le_4 : q₂ ≤ 1 / 4 := hq2_le_q1.trans hq1_le_4
  -- Step 1: Indicator bound `(1/4) * 1_{n ≤ k ≤ m} ≤ (1 - q₂)^k - (1 - q₁)^k` for all `k : ℕ`:
  have hprob_diff : avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0) ≤
      4 * (bL_cont d l β q₂ - bL_cont d l β q₁) := by
    rw [← avg_pow_len_eq_bL_cont d l β q₂ x, ← avg_pow_len_eq_bL_cont d l β q₁ x, ← avg_sub, ← avg_mul_const]
    apply avg_mono d l β (by linarith); intro σ
    set k := len d l σ x
    by_cases hk : n ≤ k ∧ k ≤ m
    · rw [if_pos hk]
      have h1_q2 : 3 / 4 ≤ (1 - q₂) ^ k := by
        have hkm : (1 - q₂) ^ m ≤ (1 - q₂) ^ k :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hk.2
        have hbern : 1 - (m : ℝ) * q₂ ≤ (1 - q₂) ^ m := by
          have := one_add_mul_le_pow (a := -q₂) (by linarith) m
          simpa [sub_eq_add_neg, mul_neg] using this
        have hmq : (m : ℝ) * q₂ = 1 / 4 := by dsimp only [q₂]; field_simp [hm_pos.ne']
        linarith
      have h1_q1 : (1 - q₁) ^ k ≤ 1 / 2 := by
        have hkn : (1 - q₁) ^ k ≤ (1 - q₁) ^ n :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hk.1
        have hexp : (1 - q₁) ^ n ≤ Real.exp (-1) := by
          calc (1 - q₁) ^ n ≤ (Real.exp (-q₁)) ^ n :=
                pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q₁)]) n
            _ = Real.exp ((n : ℝ) * (-q₁)) := (Real.exp_nat_mul (-q₁) n).symm
            _ = Real.exp (-1) := by congr 1; dsimp only [q₁]; field_simp [hn_pos.ne']
        have he_half : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          have := Real.exp_one_gt_d9; linarith
        linarith
      linarith
    · rw [if_neg hk]
      have hpow : (1 - q₁) ^ k ≤ (1 - q₂) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      linarith
  -- Step 2: Difference Q14 at `q₁` and `q₂`, using `bL_cont ≤ 1/2`:
  have hb1 := bL_cont_le_half hd hβ_boot hL_boot hq1_lo (by linarith)
  have hb2 := bL_cont_le_half hd hβ_boot hL_boot hq2_lo (by linarith)
  have hQ14_1 := two_pLr_sub_sq_Q14 hd hβ hL hr_small hr_hi hq1_lo hq1_le_4
  have hQ14_2 := two_pLr_sub_sq_Q14 hd hβ hL hr_small hr_hi hq2_lo hq2_le_4
  have hsq_diff : bL_cont d l β q₂ - bL_cont d l β q₁ ≤
      |2 * pLr d l β r - (1 - bL_cont d l β q₁) ^ 2| + |2 * pLr d l β r - (1 - bL_cont d l β q₂) ^ 2| := by
    have hfac : (1 - bL_cont d l β q₁) ^ 2 - (1 - bL_cont d l β q₂) ^ 2 =
        (2 - bL_cont d l β q₁ - bL_cont d l β q₂) * (bL_cont d l β q₂ - bL_cont d l β q₁) := by ring
    have hdiff_nn : 0 ≤ bL_cont d l β q₂ - bL_cont d l β q₁ := by
      have h1 : 0 ≤ avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0) :=
        avg_nonneg d l (by linarith) fun _ => by split_ifs <;> norm_num
      linarith [hprob_diff]
    have hle1 : bL_cont d l β q₂ - bL_cont d l β q₁ ≤ (1 - bL_cont d l β q₁) ^ 2 - (1 - bL_cont d l β q₂) ^ 2 := by
      rw [hfac]; exact le_mul_of_one_le_left hdiff_nn (by linarith)
    have htri : (1 - bL_cont d l β q₁) ^ 2 - (1 - bL_cont d l β q₂) ^ 2 ≤
        |2 * pLr d l β r - (1 - bL_cont d l β q₁) ^ 2| + |2 * pLr d l β r - (1 - bL_cont d l β q₂) ^ 2| := by
      have heq : (1 - bL_cont d l β q₁) ^ 2 - (1 - bL_cont d l β q₂) ^ 2 =
          -(2 * pLr d l β r - (1 - bL_cont d l β q₁) ^ 2) + (2 * pLr d l β r - (1 - bL_cont d l β q₂) ^ 2) := by ring
      rw [heq]
      exact (le_abs_self _).trans ((abs_add_le _ _).trans_eq (by rw [abs_neg]))
    exact hle1.trans htri
  -- Step 3: Bound the three RHS pieces in terms of `Φ_fn d n` and `m / V`:
  have hr2d_le : (r : ℝ) ^ (2 - (d : ℝ)) ≤ (2 / c_cal d) ^ (d - 2) * Φ_fn d (n : ℝ) := by
    have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
      rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hr_pos.le]
      congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
    have hΦ_eq : Φ_fn d (n : ℝ) = ((Z_fn (n : ℝ)) ^ (d - 2))⁻¹ := by
      unfold Φ_fn
      rw [← Real.rpow_natCast (Z_fn (n : ℝ)) (d - 2), ← Real.rpow_neg hZ_pos.le]
      congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
    rw [hr_inv, hΦ_eq, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hr_pos _) (pow_pos hZ_pos _), one_mul]
    rw [← mul_pow]
    apply pow_le_pow_left₀ hZ_pos.le _ (d - 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hcal_pos]
    linarith
  have hinv_sum : (q₁ * (V d l : ℝ))⁻¹ + (q₂ * (V d l : ℝ))⁻¹ ≤ 5 * ((m : ℝ) / (V d l : ℝ)) := by
    have h1 : (q₁ * (V d l : ℝ))⁻¹ = (n : ℝ) / (V d l : ℝ) := by dsimp only [q₁]; field_simp [hn_pos.ne', hV_pos.ne']
    have h2 : (q₂ * (V d l : ℝ))⁻¹ = 4 * (m : ℝ) / (V d l : ℝ) := by dsimp only [q₂]; field_simp [hm_pos.ne', hV_pos.ne']
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    rw [h1, h2]
    have h4 : 4 * (m : ℝ) / (V d l : ℝ) = 4 * ((m : ℝ) / (V d l : ℝ)) := by ring
    have : (n : ℝ) / (V d l : ℝ) ≤ (m : ℝ) / (V d l : ℝ) := div_le_div_of_nonneg_right hnmR hV_pos.le
    linarith
  have hins_le : Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₁ ≤
      2 * C_pow_Φ d * Φ_fn d (n : ℝ) := by
    have h2r_le_log : 2 + (r : ℝ) ≤ Real.log (Real.exp (Real.exp 1) + (n : ℝ)) := by
      have h2r_le_2r : 2 + (r : ℝ) ≤ 2 * (r : ℝ) := by
        have h8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
        linarith
      have h2c : 2 * c_cal d ≤ 1 := by
        unfold c_cal; rw [mul_one_div, div_le_one (by have := C_ins_Q13_pos d; positivity)]
        linarith [C_ins_Q13_ge_600 hd]
      have hlog_mono : Real.log (Real.exp 1 + (n : ℝ)) ≤ Real.log (Real.exp (Real.exp 1) + (n : ℝ)) := by
        apply Real.log_le_log (by positivity)
        have h1 : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])
        linarith
      calc 2 + (r : ℝ) ≤ 2 * (r : ℝ) := h2r_le_2r
        _ ≤ 2 * (c_cal d * Z_fn (n : ℝ)) := mul_le_mul_of_nonneg_left hr_le_cZ (by norm_num)
        _ = (2 * c_cal d) * Z_fn (n : ℝ) := by ring
        _ ≤ 1 * Z_fn (n : ℝ) := mul_le_mul_of_nonneg_right h2c hZ_pos.le
        _ = Z_fn (n : ℝ) := one_mul _
        _ ≤ Real.log (Real.exp 1 + (n : ℝ)) := Z_fn_le_log (by positivity)
        _ ≤ Real.log (Real.exp (Real.exp 1) + (n : ℝ)) := hlog_mono
    have hlog2r : Real.log (2 + (r : ℝ)) ≤ Real.log (Real.log (Real.exp (Real.exp 1) + (n : ℝ))) :=
      Real.log_le_log (by positivity) h2r_le_log
    have hden_pos : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + (n : ℝ))) := by
      have hinner : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + (n : ℝ)) := by
        calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp (Real.exp 1)).symm
          _ ≤ Real.log (Real.exp (Real.exp 1) + (n : ℝ)) := Real.log_le_log (Real.exp_pos _) (by linarith)
      have h1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + (n : ℝ))) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) + (n : ℝ))) := Real.log_le_log (Real.exp_pos 1) hinner
      linarith
    have hexp_arg : C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ)) ≤ (1 / 8 : ℝ) * Real.log (Real.exp 1 + (n : ℝ)) := by
      have hcr : C_ins_Q13 d * (r : ℝ) ≤ (1 / 8 : ℝ) * Z_fn (n : ℝ) := by
        have h1 : C_ins_Q13 d * c_cal d = 1 / 8 := by
          unfold c_cal; field_simp [(C_ins_Q13_pos d).ne']
        calc C_ins_Q13 d * (r : ℝ) ≤ C_ins_Q13 d * (c_cal d * Z_fn (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hr_le_cZ (C_ins_Q13_pos d).le
          _ = (C_ins_Q13 d * c_cal d) * Z_fn (n : ℝ) := by ring
          _ = (1 / 8 : ℝ) * Z_fn (n : ℝ) := by rw [h1]
      have hlog2r_nn : 0 ≤ Real.log (2 + (r : ℝ)) := Real.log_nonneg (by linarith)
      calc C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))
          ≤ ((1 / 8 : ℝ) * Z_fn (n : ℝ)) * Real.log (Real.log (Real.exp (Real.exp 1) + (n : ℝ))) :=
            mul_le_mul hcr hlog2r hlog2r_nn (by positivity)
        _ = (1 / 8 : ℝ) * Real.log (Real.exp 1 + (n : ℝ)) := by
            unfold Z_fn; field_simp [hden_pos.ne']
    have hexp_bd : Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have he_le2n : Real.exp 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      calc Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ)))
          ≤ Real.exp ((1 / 8 : ℝ) * Real.log (Real.exp 1 + (n : ℝ))) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp 1 + (n : ℝ)) ^ (1 / 8 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
        _ ≤ (2 * (n : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) he_le2n (by norm_num)
        _ = (2 : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hn_pos.le
        _ ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn_pos.le _)
            calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hsqrt_q1 : Real.sqrt q₁ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [q₁]; rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    calc Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₁
        ≤ (2 * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hsqrt_q1]; exact mul_le_mul_of_nonneg_right hexp_bd (Real.rpow_nonneg hn_pos.le _)
      _ = 2 * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ 2 * (C_pow_Φ d * Φ_fn d (n : ℝ)) := mul_le_mul_of_nonneg_left (rpow_neg_38_le_Φ hd hn4) (by norm_num)
      _ = 2 * C_pow_Φ d * Φ_fn d (n : ℝ) := by ring
  have hsqrt_q2_le : Real.sqrt q₂ ≤ Real.sqrt q₁ := Real.sqrt_le_sqrt hq2_le_q1
  have hC14_pos : 0 < C_Q14 d β := C_Q14_pos hd hβ1
  have htot : 4 * (bL_cont d l β q₂ - bL_cont d l β q₁) ≤
      (8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) + 16 * C_pow_Φ d) * Φ_fn d (n : ℝ) +
      (20 * C_Q14 d β) * ((m : ℝ) / (V d l : ℝ)) := by
    have h1 : 4 * (C_Q14 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q₁ * (V d l : ℝ))⁻¹) +
        C_Q14 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q₂ * (V d l : ℝ))⁻¹)) ≤
        8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) * Φ_fn d (n : ℝ) + 20 * C_Q14 d β * ((m : ℝ) / (V d l : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hr2d_le (by positivity : 0 ≤ 8 * C_Q14 d β)
      have hb := mul_le_mul_of_nonneg_left hinv_sum (by positivity : 0 ≤ 4 * C_Q14 d β)
      linarith
    have h2 : 4 * (Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₁ +
        Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₂) ≤
        16 * C_pow_Φ d * Φ_fn d (n : ℝ) := by
      have hsq2 : Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₂ ≤
          Real.exp (C_ins_Q13 d * (r : ℝ) * Real.log (2 + (r : ℝ))) * Real.sqrt q₁ :=
        mul_le_mul_of_nonneg_left hsqrt_q2_le (Real.exp_pos _).le
      linarith [hins_le]
    linarith [hsq_diff, hQ14_1, hQ14_2]
  have hC_ge : 8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) + 20 * C_Q14 d β + 16 * C_pow_Φ d ≤ C_win d β :=
    le_max_right _ _
  have hA1 : 8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) + 16 * C_pow_Φ d ≤ C_win d β := by linarith
  have hA2 : 20 * C_Q14 d β ≤ C_win d β := by
    have := C_pow_Φ_pos hd
    have hnn : (0 : ℝ) ≤ 8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) + 16 * C_pow_Φ d := by positivity
    linarith
  calc avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0)
      ≤ 4 * (bL_cont d l β q₂ - bL_cont d l β q₁) := hprob_diff
    _ ≤ (8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) + 16 * C_pow_Φ d) * Φ_fn d (n : ℝ) +
          (20 * C_Q14 d β) * ((m : ℝ) / (V d l : ℝ)) := htot
    _ ≤ C_win d β * Φ_fn d (n : ℝ) + C_win d β * ((m : ℝ) / (V d l : ℝ)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hA1 hΦ_pos.le)
          (mul_le_mul_of_nonneg_right hA2 (by positivity)))
    _ = C_win d β * (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)) := by ring

end CycleWindowBound

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
