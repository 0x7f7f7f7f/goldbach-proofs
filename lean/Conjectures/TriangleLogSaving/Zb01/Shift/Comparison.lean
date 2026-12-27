import Conjectures.TriangleLogSaving.Zb01.Shift.Action

/- Two-sided comparisons of the integral norms of commuting polynomial actions. -/
noncomputable section
open MeasureTheory Polynomial
namespace ZeroWindow.Shift

variable {h q a b δ T : ℝ} {P Q P' Q' : ℂ[X]} {d k p : ℕ}

def Control (h q a : ℝ) (P Q : ℂ[X]) : Prop :=
  ∀ f : ℝ → ℂ, Integrable f → mass (act h q P f) ≤ Real.exp a * mass (act h q Q f)

lemma Control.refl (h q : ℝ) (P : ℂ[X]) : Control h q 0 P P := by
  intro f _
  simp

lemma Control.mono (hab : a ≤ b) (hPQ : Control h q a P Q) : Control h q b P Q := by
  intro f hf
  exact (hPQ f hf).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) (mass_nonneg _))

lemma Control.trans (hPQ : Control h q a P Q) (hQR : Control h q b Q P') :
    Control h q (a + b) P P' := by
  intro f hf
  rw [Real.exp_add, mul_assoc]
  exact (hPQ f hf).trans (mul_le_mul_of_nonneg_left (hQR f hf) (Real.exp_pos _).le)

lemma Control.mul (hab : Control h q a P Q) (hcd : Control h q b P' Q') :
    Control h q (a + b) (P * P') (Q * Q') := by
  intro f hf
  calc
    mass (act h q (P * P') f) = mass (act h q P (act h q P' f)) := by rw [act_mul]
    _ ≤ Real.exp a * mass (act h q Q (act h q P' f)) :=
      hab _ (integrable_act h q P' hf)
    _ = Real.exp a * mass (act h q P' (act h q Q f)) := by
      rw [← act_mul, mul_comm Q P', act_mul]
    _ ≤ Real.exp a * (Real.exp b * mass (act h q Q' (act h q Q f))) :=
      mul_le_mul_of_nonneg_left (hcd _ (integrable_act h q Q hf)) (Real.exp_pos _).le
    _ = Real.exp (a + b) * mass (act h q (Q * Q') f) := by
      rw [Real.exp_add, mul_assoc, mul_comm Q Q', act_mul]

lemma Control.pow (hPQ : Control h q a P Q) (p : ℕ) :
    Control h q ((p : ℝ) * a) (P ^ p) (Q ^ p) := by
  induction p with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero, pow_zero]
    exact Control.refl _ _ _
  | succ p ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, pow_succ]
    exact ih.mul hPQ

/- The gap 1-q bounds the cost of changing one unit root. -/
lemma change_root (h : ℝ) (hq : 0 ≤ q) (hlt : q < 1) (hd : 0 ≤ δ)
    {u v : ℂ} (hv : ‖v‖ = 1) (he : ‖u - v‖ ≤ δ) :
    Control h q (δ / (1 - q)) (X - C u) (X - C v) := by
  intro f hf
  have hx : mass (act h q X f) = q * mass f := by
    simpa only [pow_one] using mass_power h hq 1 f
  have hlow : (1 - q) * mass f ≤ mass (act h q (X - C v) f) := by
    have aux := mass_le_sub (integrable_act h q X hf) (integrable_act h q (C v) hf)
    rw [← act_sub, hx, act_const, mass_smul, hv, one_mul] at aux
    linarith
  have herr : ‖u - v‖ * mass f ≤ δ / (1 - q) * mass (act h q (X - C v) f) := by
    have aux := mul_le_mul_of_nonneg_left hlow (div_nonneg hd (sub_nonneg.mpr hlt.le))
    rw [← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at aux
    exact (mul_le_mul_of_nonneg_right he (mass_nonneg _)).trans aux
  have hsub := mass_sub (integrable_act h q (X - C v) hf) (integrable_act h q (C (u - v)) hf)
  have hpoly : X - C v - C (u - v) = X - C u := by
    rw [map_sub]
    abel
  rw [← act_sub, hpoly, act_const, mass_smul] at hsub
  calc
    mass (act h q (X - C u) f)
        ≤ mass (act h q (X - C v) f) + ‖u - v‖ * mass f := hsub
    _ ≤ mass (act h q (X - C v) f) + δ / (1 - q) * mass (act h q (X - C v) f) := by
      exact add_le_add le_rfl herr
    _ = (δ / (1 - q) + 1) * mass (act h q (X - C v) f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (mass_nonneg _)

lemma matched_control (hm : Matched δ d P Q) (h : ℝ) (hq : 0 ≤ q) (hlt : q < 1) (hd : 0 ≤ δ) :
    Control h q ((d : ℝ) * δ / (1 - q)) P Q ∧
    Control h q ((d : ℝ) * δ / (1 - q)) Q P := by
  induction hm with
  | one =>
    rw [Nat.cast_zero, zero_mul, zero_div]
    exact ⟨Control.refl _ _ _, Control.refl _ _ _⟩
  | root hu hv he =>
    rw [Nat.cast_one, one_mul]
    exact ⟨change_root h hq hlt hd hv he,
      change_root h hq hlt hd hu ((norm_sub_rev _ _).trans_le he)⟩
  | mul _ _ ih₁ ih₂ =>
    rw [Nat.cast_add, add_mul, add_div]
    exact ⟨ih₁.1.mul ih₂.1, ih₁.2.mul ih₂.2⟩

lemma matched_degree (hm : Matched δ d P Q) : P.natDegree ≤ d := by
  induction hm with
  | one => simp
  | root => exact natDegree_X_sub_C_le _
  | mul _ _ ih₁ ih₂ => exact natDegree_mul_le.trans (Nat.add_le_add ih₁ ih₂)

lemma block_control (h : ℝ) (hq : 0 ≤ q) (hsmall : q ^ k ≤ 1 / 2) :
    Control h q 1 (X ^ k - 1) 1 ∧ Control h q 1 1 (X ^ k - 1) := by
  constructor
  · intro f hf
    rw [act_sub, act_one]
    have hsub := mass_sub (integrable_act h q (X ^ k) hf) hf
    rw [mass_power h hq] at hsub
    apply le_trans _ (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (mass_nonneg _))
    linarith [mul_le_mul_of_nonneg_right hsmall (mass_nonneg f), mass_nonneg f]
  · intro f hf
    rw [act_sub, act_one]
    have hsub := mass_le_sub (integrable_act h q (X ^ k) hf) hf
    rw [mass_power h hq] at hsub
    apply le_trans _ (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (mass_nonneg _))
    linarith [mul_le_mul_of_nonneg_right hsmall (mass_nonneg f)]

lemma norm_equiv (h : ℝ) (hm : Matched δ d P ((X ^ k - 1) ^ p)) (hd : 0 ≤ δ)
    (hq : 0 ≤ q) (hlt : q < 1) (hp : (p : ℝ) ≤ T) (hsmall : q ^ k ≤ 1 / 2)
    (hcost : (d : ℝ) * δ / (1 - q) ≤ 2 * T) :
    Control h q (3 * T) P 1 ∧ Control h q (3 * T) 1 P := by
  obtain ⟨hPQ, hQP⟩ := matched_control hm h hq hlt hd
  obtain ⟨hQ, hQ'⟩ := block_control h hq hsmall
  have hpow := hQ.pow p
  have hpow' := hQ'.pow p
  rw [one_pow, mul_one] at hpow hpow'
  exact ⟨(hPQ.trans hpow).mono (by linarith), (hpow'.trans hQP).mono (by linarith)⟩

end ZeroWindow.Shift
