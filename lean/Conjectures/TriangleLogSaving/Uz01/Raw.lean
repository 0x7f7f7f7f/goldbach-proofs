import Conjectures.TriangleLogSaving.Uz01.Tests
import Conjectures.TriangleLogSaving.Uz01.Tail

/-
SPDX-License-Identifier: Apache-2.0
Adapted from TriangleLogSaving/Ux01/Part6 by pravda-86 (54d769953)
and the sample uniqueness argument of xiao-qiu-qiu, TriangleLogSaving/Ze02 (79332b744).
The moment bound is uniform for orders through r. The finite sum below
keeps only an explicit window and estimates the discarded series.
-/
namespace UzTail
open HalfLog Uz03Proof Ux01Proof MeasureTheory Finset Real Filter
open scoped Classical

private lemma moment_growth (r : ℕ) :
    ∃ p : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, i ≤ r → ∀ n : ℕ, 1 ≤ n →
      |mom i (cardFun n)| ≤ K * (n:ℝ)^p := by
  obtain ⟨C, p, hC, hc⟩ := cardFun_poly_bound 0
  let J (i : ℕ) := ∫ x : ℝ, |x| ^ (2*i) * exp (-2 * |x|)
  have hJ (i : ℕ) : 0 ≤ J i := integral_nonneg fun _ => by positivity
  let K := C * (1 + ∑ i ∈ range (r+1), J i)
  have hK : 0 < K := mul_pos hC
    (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hJ i))
  refine ⟨p, K, hK, ?_⟩
  intro i hi n hn
  have hle : J i ≤ 1 + ∑ i ∈ range (r+1), J i :=
    (single_le_sum (f := J) (fun j _ => hJ j)
      (mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∫ x : ℝ, |x ^ (2*i) * cardFun n x| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, C * (n:ℝ)^p * (|x| ^ (2*i) * exp (-2 * |x|)) := by
      refine integral_mono (Collision.moment_integrable (cardFun_rapidKer hn).1 (2*i)).abs
        ((pow_exp_neg_two_abs_integrable (2*i)).const_mul _) fun x => ?_
      rw [abs_mul, abs_pow, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using hc n hn x
    _ = C * (n:ℝ)^p * J i := integral_const_mul _ _
    _ ≤ K * (n:ℝ)^p := by
      unfold K
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) (by positivity)

private lemma truncate (v : ℕ → ℝ) (W : Finset ℕ) (i : ℕ)
    (hW : ∀ n ∈ W, 1 ≤ n) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ n : ℕ, 1 ≤ n → n ∉ W → |v n * mom i (cardFun n)| ≤ A * ((n:ℝ)^2)⁻¹) :
    |(∑' n : ℕ, if 1 ≤ n then v n * mom i (cardFun n) else 0) -
      ∑ n ∈ W, mom i (cardFun n) * v n| ≤ A * ∑' n : ℕ, ((n:ℝ)^2)⁻¹ := by
  let F (n : ℕ) := if 1 ≤ n then v n * mom i (cardFun n) else 0
  let G (n : ℕ) := if n ∈ W then mom i (cardFun n) * v n else 0
  let Z (n : ℕ) := F n - G n
  have hG (n : ℕ) (hn : n ∉ W) : G n = 0 := ite_eq_right hn
  have hg : Summable G := summable_of_ne_finset_zero hG
  have hgz : ∑' n, G n = ∑ n ∈ W, mom i (cardFun n) * v n := by
    rw [tsum_eq_sum hG]
    exact sum_congr rfl fun n hn => ite_eq_left hn
  have hmaj (n : ℕ) : ‖Z n‖ ≤ A * ((n:ℝ)^2)⁻¹ := by
    rw [Real.norm_eq_abs]
    by_cases hn : n ∈ W
    · rw [show Z n = 0 by simp [Z, F, G, hn, hW n hn, mul_comm], abs_zero]
      positivity
    by_cases hn' : 1 ≤ n
    · simpa [Z, F, G, hn, hn'] using h n hn' hn
    simp only [Z, F, G, ite_eq_right hn', ite_eq_right hn, sub_zero, abs_zero]
    positivity
  have hs : Summable fun n : ℕ => A * ((n:ℝ)^2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2:ℕ))).mul_left A
  have hz : Summable Z := Summable.of_norm_bounded hs hmaj
  have hsplit : ∑' n, F n = (∑' n, Z n) + ∑' n, G n := by
    rw [← hz.tsum_add hg]
    exact tsum_congr fun n => (sub_add_cancel _ _).symm
  change |(∑' n, F n) - _| ≤ _
  rw [hsplit, hgz, add_sub_cancel_right, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hz.norm).trans (hz.norm.tsum_le_tsum hmaj hs)

theorem raw (r : ℕ) : ∃ D C : ℝ, 1 < D ∧ 0 < C ∧
    ∀ᶠ N : ℕ in Filter.atTop, ∀ l : ℕ, l ≤ r →
      (∀ W : Finset ℕ, (∀ n ∈ W, 1 ≤ n) →
        ∑ n ∈ W, |UzTests.wave l N (node n)| ≤ C * N) ∧
      ∀ i : ℕ, i ≤ r → ∀ W : Finset ℕ,
        (∀ n : ℕ, n ∈ W ↔ 1 ≤ n ∧ (N:ℝ)/(D*Real.log N) ≤ n ∧
          (n:ℝ) ≤ D*N*Real.log N) →
        |mom i (UzTests.wave l N) -
          ∑ n ∈ W, mom i (cardFun n) * UzTests.wave l N (node n)| ≤ C / (N:ℝ)^2 := by
  obtain ⟨p, K, hK, hm⟩ := moment_growth r
  obtain ⟨D, A, hD, hA, hbound⟩ := bounds r p
  let L := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  let C := max A (K * A * L)
  refine ⟨D, C, hD, lt_of_lt_of_le hA (le_max_left _ _), ?_⟩
  filter_upwards [hbound] with N hN
  intro l hl
  obtain ⟨hdec, hsum, htail⟩ := hN l hl
  constructor
  · intro W hw
    exact (hsum W hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro i hi W hW
  let v (n : ℕ) := UzTests.wave l N (node n)
  obtain ⟨hf, he, heq, _⟩ := series_cardFun_props v hdec
  have hfg := GridStability.eq_of_samples hf (UzTests.wave_ker l N) he
  have hmom := heq i
  rw [hfg] at hmom
  rw [hmom]
  have herr (n : ℕ) (hn : 1 ≤ n) (ho : n ∉ W) :
      |v n * mom i (cardFun n)| ≤ K * A / (N:ℝ)^2 * ((n:ℝ)^2)⁻¹ := by
    have hext := htail n hn (fun hu => ho ((hW n).mpr ⟨hn, hu⟩))
    rw [abs_mul]
    calc
      _ ≤ |v n| * (K * (n:ℝ)^p) := mul_le_mul_of_nonneg_left (hm i hi n hn) (abs_nonneg _)
      _ = K * ((n:ℝ)^p * |v n|) := by ring
      _ ≤ K * (A / (N:ℝ)^2 / (n:ℝ)^2) := mul_le_mul_of_nonneg_left hext hK.le
      _ = _ := by simp only [div_eq_mul_inv]; ring
  apply (truncate v W i (fun n hn => ((hW n).mp hn).1) (K*A/(N:ℝ)^2) (by positivity) herr).trans
  change K * A / (N:ℝ)^2 * L ≤ C / (N:ℝ)^2
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end UzTail
