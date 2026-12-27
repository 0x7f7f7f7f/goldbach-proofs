import Mathlib

theorem Conjectures.MolsTen.GradientClippingNormCertificate : ∀ (n : ℕ) (g : Fin n → ℝ) (c : ℝ), 0 < c → 0 < c / max (Real.sqrt (∑ i, g i ^ 2)) c ∧ c / max (Real.sqrt (∑ i, g i ^ 2)) c ≤ 1 ∧ ∑ i, (c / max (Real.sqrt (∑ i, g i ^ 2)) c * g i) ^ 2 = (c / max (Real.sqrt (∑ i, g i ^ 2)) c) ^ 2 * ∑ i, g i ^ 2 ∧ (∀ i, |c / max (Real.sqrt (∑ j, g j ^ 2)) c * g i| ≤ c) := by
  intro n g c hc
  set N := Real.sqrt (∑ i, g i ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hmax : 0 < max N c := lt_of_lt_of_le hc (le_max_right N c)
  have hfactor : 0 < c / max N c := div_pos hc hmax
  have hcoord : ∀ i, |g i| ≤ N := by
    intro i
    have hle : g i ^ 2 ≤ ∑ j, g j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (g j)) (Finset.mem_univ i)
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq_eq_abs] at h
  refine ⟨hfactor, by
    rw [div_le_one hmax]; exact le_max_right N c, ?_, fun i => ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [abs_mul, abs_of_pos hfactor]
    rcases le_total N c with h | h
    · rw [max_eq_right h]
      have : c / c = 1 := div_self (ne_of_gt hc)
      rw [this, one_mul]
      exact le_trans (hcoord i) h
    · rw [max_eq_left h]
      rcases eq_or_lt_of_le (le_trans hc.le h) with hN0' | hNpos
      · exfalso; linarith [hN0']
      · rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
        have := mul_le_mul_of_nonneg_left (hcoord i) hc.le
        linarith [this]
