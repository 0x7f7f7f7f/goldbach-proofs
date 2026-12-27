import Conjectures.TriangleLogSaving.Zd04.Modular.Theta

noncomputable section
open ZetaWindow
open scoped Real
namespace HalfLog.Modular

private def prodPart (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

private lemma prodPart_ne {q : ℂ} (hq : ‖q‖ < 1) : prodPart q ≠ 0 := by
  unfold prodPart
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1)) ?_ ?_
  · intro n
    rw [← sub_eq_add_neg]
    apply sub_ne_zero.mpr
    have h : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    exact fun he => (ne_of_lt h) (by rw [← he, norm_one])
  · simp only [norm_neg, norm_pow]
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)

/- The entire inverted cone maps into one compact subdisc in the q coordinate. -/
private lemma prodPart_lower : ∃ c : ℝ, 0 < c ∧
    ∀ q : ℂ, ‖q‖ ≤ Real.exp (-π) → c ≤ ‖prodPart q‖ := by
  let K := Metric.closedBall (0 : ℂ) (Real.exp (-π))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hn : K.Nonempty := ⟨0, Metric.mem_closedBall_self (Real.exp_pos _).le⟩
  have hsub : K ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
  have hc : ContinuousOn prodPart K :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.mono hsub
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hn hc.norm
  have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball] using hsub hq
  refine ⟨‖prodPart q‖, norm_pos_iff.mpr (prodPart_ne hq'), fun z hz => ?_⟩
  exact hmin (show z ∈ K by simpa [K, Metric.mem_closedBall] using hz)

lemma eta_lower : ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, 1 / 2 ≤ w.im →
    c * Real.exp (-π * w.im / 4) ≤ ‖ModularForm.eta w‖ := by
  obtain ⟨c, hc, hb⟩ := prodPart_lower
  refine ⟨c, hc, fun w hw => ?_⟩
  have hq := hb _ (Function.Periodic.norm_qParam_le_of_one_half_le_im hw)
  change _ ≤ ‖Function.Periodic.qParam 24 w * prodPart (Function.Periodic.qParam 1 w)‖
  rw [norm_mul, Function.Periodic.norm_qParam, mul_comm c]
  have hpi : 0 ≤ π * w.im := mul_nonneg Real.pi_pos.le (by linarith)
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hq hc.le (Real.exp_pos _).le

lemma theta_upper : ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ, 1 / 2 ≤ w.im →
    ‖jacobiTheta (w / 4) - jacobiTheta w‖ ≤ B * Real.exp (-π * w.im / 4) := by
  let D := 2 / (1 - Real.exp (-π * (1 / 8)))
  have hd : 0 < 1 - Real.exp (-π * (1 / 8)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D + D, by positivity, fun w hw => ?_⟩
  have h (z : ℂ) (hz : w.im / 4 ≤ z.im) :
      ‖jacobiTheta z - 1‖ ≤ D * Real.exp (-π * w.im / 4) := by
    have h1 : Real.exp (-π * z.im) ≤ Real.exp (-π * (1 / 8)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by linarith [Real.pi_pos]))
    have h2 : Real.exp (-π * z.im) ≤ Real.exp (-π * w.im / 4) := by
      rw [mul_div_assoc, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left hz (by linarith [Real.pi_pos])
    exact (norm_jacobiTheta_sub_one_le (by linarith : 0 < z.im)).trans
      (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hd (sub_le_sub_left h1 1))
        h2 (Real.exp_pos _).le hD.le)
  rw [← sub_sub_sub_cancel_right (jacobiTheta (w / 4)) (jacobiTheta w) 1, add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (h (w / 4) (by rw [Complex.div_ofNat_im])) (h w (by linarith)))

end HalfLog.Modular
