import Mathlib

open Finset
noncomputable section
namespace BV

private def dir (a b : ℝ) : ℝ := if b ≤ a then 1 else -1

private lemma dir_abs (a b : ℝ) : |dir a b| = 1 := by
  unfold dir
  split <;> simp

private def moment {s : ℕ} (x y : Fin s → ℝ) (w : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ i, ∫ t in y i..x i, w t * t ^ k

private lemma mom_const {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : |c| = 1)
    (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ s → |(∑ i, x i ^ k) - ∑ i, y i ^ k| ≤ D)
    (k : ℕ) (hk : k < s) : |moment x y (fun _ => c) k| ≤ D := by
  unfold moment
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, abs_mul, hc, one_mul,
    abs_div, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
  exact (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    ((h (k+1) (by omega) hk).trans (le_mul_of_one_le_right hD (by simp)))

private lemma mom_step {s : ℕ} (x y : Fin s → ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (a : ℝ) (ha : |a| ≤ 1) (k : ℕ) (B : ℝ)
    (h : |moment x y w k| ≤ B) (h' : |moment x y w (k+1)| ≤ B) :
    |moment x y (fun t => (a-t) * w t) k| ≤ 2 * B := by
  have eq : moment x y (fun t => (a-t) * w t) k =
      a * moment x y w k - moment x y w (k+1) := by
    unfold moment
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : ∀ t : ℝ, (a-t) * w t * t ^ k = a * (w t * t ^ k) - w t * t ^ (k+1) := by
      intro t
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [eq, two_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha).trans h) h'


private lemma switch_aux (a b c d : ℝ) (hac : a ≤ c) (hbd : b ≤ d)
    (h : dir a b ≠ dir c d) : max a b ≤ min c d ∧ dir c d = -dir a b := by
  unfold dir at *
  split_ifs at * <;> simp_all <;> linarith

private lemma certificate {n : ℕ} (x y : Fin (n+1) → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hX : ∀ i, |x i| ≤ 1) (hY : ∀ i, |y i| ≤ 1)
    (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n+1 → |(∑ i, x i ^ k) - ∑ i, y i ^ k| ≤ D)
    (j : Fin (n+1)) :
    ∃ w : ℝ → ℝ, Continuous w ∧
      (∀ i : Fin (n+1), ∀ t r : ℝ, 0 ≤ r → r ≤ 1 →
        min (x i) (y i) + r ≤ t → t ≤ max (x i) (y i) - r →
        r ^ j.val ≤ dir (x (min i j)) (y (min i j)) * w t) ∧
      ∀ k : ℕ, k + j.val ≤ n → |moment x y w k| ≤ 2 ^ j.val * D := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨fun _ => dir (x 0) (y 0), continuous_const, ?_, ?_⟩
    · intro i t r _ _ _ _
      rw [min_eq_right (Fin.zero_le i)]
      unfold dir
      split <;> simp
    · intro k hk
      simp only [Fin.val_zero, pow_zero, one_mul]
      exact mom_const x y _ (dir_abs _ _) D hD h k (by omega)
  | succ j ih =>
    obtain ⟨w, hw, hi, hm⟩ := ih
    have hstep : j.castSucc < j.succ := Nat.lt_succ_self _
    by_cases he : dir (x j.castSucc) (y j.castSucc) = dir (x j.succ) (y j.succ)
    · refine ⟨w, hw, ?_, ?_⟩
      · intro i t r hr hr' hl hu
        have hb := (pow_le_pow_of_le_one hr hr' (show j.castSucc.val ≤ j.succ.val by omega)).trans
          (hi i t r hr hr' hl hu)
        rcases le_or_gt i j.castSucc with lih | gih
        · rw [min_eq_left (lih.trans hstep.le)]
          rwa [min_eq_left lih] at hb
        · rw [min_eq_right (show j.succ ≤ i from gih)]
          rwa [min_eq_right gih.le, he] at hb
      · intro k hk
        apply (hm k (by omega)).trans
        rw [Fin.val_succ, Fin.val_castSucc, pow_succ]
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by norm_num)
    · let a := max (x j.castSucc) (y j.castSucc)
      have ha : |a| ≤ 1 := by
        rcases max_choice (x j.castSucc) (y j.castSucc) with h1 | h1
        · exact (show a = _ from h1) ▸ hX _
        · exact (show a = _ from h1) ▸ hY _
      obtain ⟨hcut, hneg⟩ := switch_aux _ _ _ _ (hx hstep.le) (hy hstep.le) he
      refine ⟨fun t => (a-t)*w t, by fun_prop, ?_, ?_⟩
      · intro i t r hr hr' hl hu
        have hb := hi i t r hr hr' hl hu
        rw [Fin.val_succ, pow_succ]
        rcases le_or_gt i j.castSucc with lih | gih
        · rw [min_eq_left (lih.trans hstep.le)]
          rw [min_eq_left lih, Fin.val_castSucc] at hb
          have hu' : r ≤ a-t := by
            have : max (x i) (y i) ≤ a := max_le_max (hx lih) (hy lih)
            linarith
          rw [← mul_assoc, mul_right_comm]
          exact mul_le_mul hb hu' hr ((by positivity : 0 ≤ r^j.val).trans hb)
        · have hij : j.succ ≤ i := gih
          rw [min_eq_right hij, hneg]
          rw [min_eq_right gih.le, Fin.val_castSucc] at hb
          have hl' : r ≤ t-a := by
            have : a ≤ min (x i) (y i) := hcut.trans (min_le_min (hx hij) (hy hij))
            linarith
          convert mul_le_mul hb hl' hr ((by positivity : 0 ≤ r^j.val).trans hb) using 1
          ring
      · intro k hk
        rw [Fin.val_succ, pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
        exact mom_step x y w hw a ha k _ (hm k (by omega)) (hm (k+1) (by omega))


private lemma middle {n : ℕ} (w : ℝ → ℝ) (hw : Continuous w)
    (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : ∀ t r : ℝ, 0 ≤ r → r ≤ 1 → min a b + r ≤ t → t ≤ max a b - r →
      r ^ n ≤ dir a b * w t) :
    (|a-b| / 4) ^ (n+1) ≤ ∫ t in b..a, w t := by
  let r := |a-b| / 4
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; linarith [abs_sub a b]
  have hwid : max a b - min a b = 4*r := by
    unfold r
    rcases le_total a b with hl | hl
    · rw [max_eq_right hl, min_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl)]
      ring
    · rw [max_eq_left hl, min_eq_right hl, abs_of_nonneg (sub_nonneg.mpr hl)]
      ring
  have hmid : min a b + r ≤ max a b - r := by linarith
  let v := fun t => dir a b * w t
  have hv : Continuous v := continuous_const.mul hw
  have hv0 : ∀ t ∈ Set.Icc (min a b) (max a b), 0 ≤ v t := by
    intro t ht
    exact (show 0 ≤ (0 : ℝ) ^ n by positivity).trans
      (h t 0 le_rfl zero_le_one (by simpa using ht.1) (by simpa using ht.2))
  calc
    r^(n+1) ≤ ∫ _t in min a b + r..max a b - r, r ^ n := by
      rw [intervalIntegral.integral_const, smul_eq_mul, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ ∫ t in min a b + r..max a b - r, v t :=
      intervalIntegral.integral_mono_on hmid (continuous_const.intervalIntegrable _ _)
        (hv.intervalIntegrable _ _) fun t ht => h t r hr hr' ht.1 ht.2
    _ ≤ ∫ t in min a b..max a b, v t := by
      refine intervalIntegral.integral_mono_interval (by linarith) hmid (by linarith) ?_
        (hv.intervalIntegrable _ _)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact hv0 t ⟨ht.1.le, ht.2⟩
    _ = ∫ t in b..a, w t := by
      unfold v dir
      rw [intervalIntegral.integral_const_mul]
      split
      · next hba => rw [min_eq_right hba, max_eq_left hba, one_mul]
      · next hba =>
        rw [min_eq_left (le_of_not_ge hba), max_eq_right (le_of_not_ge hba),
          neg_one_mul, intervalIntegral.integral_symm]
        simp


theorem gap (s : ℕ) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Fin s → ℝ, Monotone x → Monotone y →
      (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
      ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → k ≤ s →
        |(∑ i, x i ^ k) - ∑ i, y i ^ k| ≤ D) →
      ∀ i, |x i - y i| ^ s ≤ K * D := by
  obtain _ | n := s
  · omega
  refine ⟨4^(n+1) * 2^n, by positivity, ?_⟩
  intro x y hx hy hX hY D hD h i
  obtain ⟨w, hw, hi, hm⟩ := certificate x y hx hy hX hY D hD h (Fin.last n)
  have hl (j : Fin (n+1)) : (|x j - y j| / 4) ^ (n+1) ≤ ∫ t in y j..x j, w t := by
    apply middle w hw _ _ (hX j) (hY j)
    simpa only [min_eq_left (Fin.le_last j), Fin.val_last] using hi j
  have hj (j : Fin (n+1)) (_ : j ∈ univ) : 0 ≤ ∫ t in y j..x j, w t :=
    (show 0 ≤ (|x j - y j| / 4) ^ (n+1) by positivity).trans (hl j)
  have hu := (le_abs_self _).trans (hm 0 (by simp))
  simp only [moment, pow_zero, mul_one, Fin.val_last] at hu
  have hb := ((hl i).trans (Finset.single_le_sum hj (mem_univ i))).trans hu
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (4 : ℝ) ^ (n+1))] at hb
  rwa [mul_comm (2^n * D), ← mul_assoc] at hb

end BV
