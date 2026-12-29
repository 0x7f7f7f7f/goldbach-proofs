import Conjectures.TriangleLogSaving.Wp03.Defs
import Conjectures.TriangleLogSaving.D02dV2

/- Adapted from kamyururi's D02dV2 (crude_scale, crude_risk,
   geometric bound and jlarge), using D02aV2.final_est. Keep each block's
   own log before summing the quadratic weights. -/
noncomputable section
namespace WTot
open Set MeasureTheory ZUpper

private lemma crude_scale {X T : ℝ} (hx : 1 ≤ X) (ht : 1 ≤ T)
    (htx : T ≤ 2*X^2) (Y : ℝ) :
    ZUpper.F Y T ≤ (4 * crudeC * Real.log (2*X)^2) * T := by
  have hu : 0 < T := by linarith
  have hv : 0 < X := by linarith
  have hl : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  have h : Real.log (2*T) ≤ 2 * Real.log (2*X) := by
    have h' := Real.log_le_log (by positivity : 0 < 2*T) (show 2*T ≤ (2*X)^2 by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h'
    exact h'
  have hc := crudeC_pos
  apply (f_crude Y ht).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h 2)
    (show 0 ≤ crudeC*T by positivity)).trans_eq
  ring

private lemma crude_risk {X B : ℝ} (hx : 1 ≤ X) (hb : 1 ≤ B) (hbx : 2*B ≤ 2*X^2)
    (Y : ℝ) : risk Y B ≤ 5 * (4 * crudeC * Real.log (2*X)^2) := by
  let R := 4 * crudeC * Real.log (2*X)^2
  have hr : 0 ≤ R := by have := crudeC_pos; unfold R; positivity
  have hb0 : 0 < B := by linarith
  have h₂ : B ≤ 2*B := by linarith
  have h1 : ZUpper.F Y B ≤ R*B := crude_scale hx hb (h₂.trans hbx) Y
  have h2 : ZUpper.F Y (2*B) ≤ R*(2*B) := crude_scale hx (hb.trans h₂) hbx Y
  have h3 : (ZUpper.F Y (2*B)+ZUpper.F Y B)/B ≤ 3*R := (div_le_iff₀ hb0).mpr (by linarith)
  unfold risk
  apply (add_le_add h3 (show (∫ u in B..2*B, (ZUpper.F Y u+ZUpper.F Y B)/u^2) ≤ 2*R from ?_)).trans_eq
  · unfold R; ring
  calc
    _ ≤ ∫ _u in B..2*B, (2*R)/B := by
      apply intervalIntegral.integral_mono_on h₂ (f_int Y B hb0 h₂) intervalIntegrable_const
      intro u hu
      have hu0 := hb0.trans_le hu.1
      have h4 : ZUpper.F Y u ≤ R*u := crude_scale hx (hb.trans hu.1) (hu.2.trans hbx) Y
      have h5 : ZUpper.F Y B ≤ R*u := h1.trans (mul_le_mul_of_nonneg_left hu.1 hr)
      calc
        (ZUpper.F Y u + ZUpper.F Y B)/u^2 ≤ (2*R*u)/u^2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (2*R)/u := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb0 hu.1
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring

private lemma quad_sum (J : ℕ) :
    (∑ j ∈ Finset.range J, (1/Real.sqrt 2)^j * ((j:ℝ)+2)^2) ≤ 148 := by
  let w := 1 / Real.sqrt 2
  have h0 : 0 < w := by unfold w; positivity
  have hw : w ≤ 3/4 := by
    unfold w
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  let p (j : ℕ) : ℝ := 4*(j:ℝ)^2 + 40*j + 148
  have hp (j : ℕ) : 0 ≤ p j := by unfold p; positivity
  suffices (∑ j ∈ Finset.range J, w^j * ((j:ℝ)+2)^2) + w^J * p J ≤ 148 from
    (le_add_of_nonneg_right (mul_nonneg (pow_nonneg h0.le J) (hp J))).trans this
  induction J with
  | zero => norm_num [p]
  | succ j ih =>
    rw [Finset.sum_range_succ, add_assoc, pow_succ w j, mul_assoc, ← mul_add]
    apply le_trans _ ih
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0.le j)
    apply (add_le_add_right (mul_le_mul_of_nonneg_right hw (hp (j+1))) _).trans_eq
    unfold p
    push_cast
    ring

private lemma short_budget {T V : ℝ} (ht : 1 ≤ T) (hv : T ≤ V) (Y : ℝ) (J : ℕ) :
    budget Y T J ≤ 2961 * crudeC * Real.log (2*V)^2 := by
  have hc := crudeC_pos
  have ht0 : 0 < T := by linarith
  have hv0 : 0 < V := ht0.trans_le hv
  have hlog := Real.log_le_log (by positivity : 0 < 2*T) (by linarith : 2*T ≤ 2*V)
  have hf : ZUpper.F Y T / T ≤ crudeC * Real.log (2*V)^2 := by
    rw [div_le_iff₀ ht0]
    apply (f_crude Y ht).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2) hc.le) ht0.le
  have hrisk (j : ℕ) : risk Y (2^j*T) ≤
      ((j:ℝ)+2)^2 * (20 * crudeC * Real.log (2*V)^2) := by
    have hb : 1 ≤ (2:ℝ)^j*T := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) ht
    apply (crude_risk hb hb (by nlinarith) Y).trans
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2*V)
    have hl : Real.log (2*(2^j*T)) ≤ ((j:ℝ)+2) * Real.log (2*V) := by
      rw [show (2:ℝ)*(2^j*T) = 2^j*(2*T) by ring, Real.log_mul (by positivity)
        (by positivity), Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j),
        Real.log_nonneg (show 1 ≤ 2*V by linarith)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl 2)
      (show 0 ≤ 4*crudeC by positivity)) (by norm_num : (0:ℝ) ≤ 5)).trans_eq
    ring
  have hfee : fee Y T J ≤ 148 * (20 * crudeC * Real.log (2*V)^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (quad_sum J) (by positivity))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrisk j) (by positivity)
  exact (add_le_add hf hfee).trans_eq (by ring)

theorem short (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X →
    ZUpper.Jc X H ≤ C * (H*X*(Real.log (2*X/H))^2 + (Real.log (2*X))^2) := by
  obtain ⟨C,hc,he⟩ := final_est hrh
  have hcc := crudeC_pos
  refine ⟨C * (5922*crudeC + 1),by positivity,?_⟩
  intro X H hx hh hhx
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  obtain ⟨L,hL,hL'⟩ := dyadic_ceil hx
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div hh0).mpr hhx)
    (by norm_num : (1:ℝ)<2)
  have hlow : X/(2*H) < (2:ℝ)^m := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hh0, pow_succ] at hm'
    linarith
  have hmain := (he X H m L hx hh hhx hlow hm hL hL').2.2
  apply hmain.trans
  rw [mul_div_assoc]
  have ht : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hbound := add_le_add (short_budget ht hm X (L-m)) (short_budget ht hm (2*X) (L-m))
  have h2 := mul_le_mul_of_nonneg_left hbound (show 0 ≤ H*X by positivity)
  apply (mul_le_mul_of_nonneg_left (add_le_add_left h2 (Real.log (2*X)^2)) hc.le).trans
  have h3 : 0 ≤ H*X*Real.log (2*(X/H))^2 := by positivity
  have h4 : 0 ≤ 5922*crudeC*Real.log (2*X)^2 := by positivity
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith

end WTot
