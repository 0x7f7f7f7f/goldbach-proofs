import Mathlib

theorem Conjectures.MolsTen.FlashAttentionOnlineSoftmaxIdentity : ∀ (a b m : ℝ), Real.exp (a - m) + Real.exp (b - m) = Real.exp (-m) * (Real.exp a + Real.exp b) ∧ Real.exp (a - m) / (Real.exp (a - m) + Real.exp (b - m)) = Real.exp a / (Real.exp a + Real.exp b) ∧ 0 < Real.exp (a - m) + Real.exp (b - m) := by
  intro a b m
  have ha : Real.exp (a - m) = Real.exp (-m) * Real.exp a := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hb : Real.exp (b - m) = Real.exp (-m) * Real.exp b := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  refine ⟨by rw [ha, hb]; ring, ?_,
    by positivity⟩
  rw [ha, hb]
  have hden : Real.exp (-m) * Real.exp a + Real.exp (-m) * Real.exp b
      = Real.exp (-m) * (Real.exp a + Real.exp b) := by ring
  rw [hden, mul_div_mul_left _ _ (Real.exp_ne_zero (-m))]
