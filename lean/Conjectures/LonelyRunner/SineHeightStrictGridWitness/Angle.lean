import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Defs

-- Uses tiphereth-a's FiniteSpeed.gap and FiniteSpeed.lift_gap.
open FiniteSpeed
namespace SGrid

private theorem cos_gap (x : ℝ) :
    Real.cos (2 * Real.pi * gap x) = Real.cos (2 * Real.pi * x) := by
  have hf : Real.cos (2 * Real.pi * Int.fract x) = Real.cos (2 * Real.pi * x) := by
    rw [Int.fract, show 2 * Real.pi * (x - ↑⌊x⌋) =
      2 * Real.pi * x - ↑⌊x⌋ * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
  unfold gap
  rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h, mul_sub, mul_one, Real.cos_two_pi_sub, hf]

private theorem angle_loss {n B : ℕ} {δ : ℝ} (hs : 0 < Real.sin (Real.pi * δ))
    (h : Real.pi * Real.sqrt (n : ℝ) / (2 * Real.sin (Real.pi * δ)) < (B : ℝ) + 1) :
    (n : ℝ) * (1 - Real.cos (Real.pi / (B + 1 : ℝ))) < 1 - Real.cos (2 * Real.pi * δ) := by
  let t := Real.pi / ((B : ℝ) + 1) / 2
  have ht : 0 ≤ t := by unfold t; positivity
  have hl : Real.sqrt n * t < Real.sin (Real.pi * δ) := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * δ))).mp h
    unfold t
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by norm_num : (0:ℝ) < 2),
      div_lt_iff₀ (by positivity : 0 < (B : ℝ) + 1)]
    linarith
  have ha : |Real.sqrt n * Real.sin t| < |Real.sin (Real.pi * δ)| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg ht)) (Real.sqrt_nonneg _)) hl
  have hh := sq_lt_sq.mpr ha
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))] at hh
  rw [show Real.pi / (B + 1 : ℝ) = 2 * t by unfold t; ring,
    Real.cos_two_mul_eq_one_sub, mul_assoc 2 Real.pi δ, Real.cos_two_mul_eq_one_sub]
  linarith

theorem angle {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hd : δ = 1 / ((n : ℝ) * (↑(n+1 : ℕ) : ℝ)))
    {B : ℕ} (hB : B = ⌊Real.pi * Real.sqrt (n : ℝ) / (2 * Real.sin (Real.pi * δ))⌋₊) :
    1 ≤ B ∧ (n : ℝ) * (1 - Real.cos (Real.pi / (B + 1 : ℝ))) < 1 - Real.cos (2 * Real.pi * δ) ∧
    ∀ a b : ℝ, 1 / (n : ℝ) ≤ gap a → Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (b - a)) →
      1 / (↑(n+1 : ℕ) : ℝ) < gap b := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := by linarith
  have dp : 0 < δ := by rw [hd]; positivity
  have ds : 1 / (↑(n+1 : ℕ) : ℝ) + δ = 1 / (n : ℝ) := by
    rw [hd, Nat.cast_add, Nat.cast_one]
    field_simp
  have dn : δ < 1 := by
    have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ np).mpr (by linarith)
    linarith [show 0 < 1 / (↑(n+1 : ℕ) : ℝ) by positivity]
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi * δ)
    (by nlinarith [Real.pi_pos] : Real.pi * δ < Real.pi)
  refine ⟨?_, angle_loss hs (by rw [hB]; exact Nat.lt_floor_add_one _), ?_⟩
  · rw [hB]
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * δ))]
    have hr := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ n)
    rw [Real.sqrt_one] at hr
    nlinarith [Real.sin_le_one (Real.pi * δ), Real.pi_gt_three]
  · intro a b ha hc
    have hg : gap (b - a) < δ := by
      by_contra! he
      have hm : gap (b - a) ≤ 1 / 2 := by
        unfold gap
        by_cases hi : Int.fract (b-a) ≤ 1/2
        · exact min_le_of_left_le hi
        · exact min_le_of_right_le (by linarith)
      rw [← cos_gap (b - a)] at hc
      exact hc.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left he (by positivity)))
    let d := (gap (b-a) + δ) / 2
    have hr : 1 / (↑(n+1 : ℕ) : ℝ) < 1 / (n : ℝ) - d := by unfold d; linarith
    exact hr.trans_le (lift_gap a b _ d (lt_trans (by positivity) hr)
      (by linarith) (by unfold d; linarith))

end SGrid
