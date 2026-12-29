import Conjectures.TriangleLogSaving.Zk04.Defs

/- The Laplace transform conventions and integrability lemma are from
   allezgavin's ZE01. The added term is a one-sided exponential convolution. -/
noncomputable section
open MeasureTheory ZE Set
open scoped Real Convolution
namespace Causal

private def weight (h : ℝ → ℝ) (x : ℝ) := Real.exp (2*x) * h x
private def acc (h : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, weight h t
private def adjusted (T : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  h x + (1/T) * Real.exp (-(2*x)) * acc h x

variable {h : ℝ → ℝ} {T : ℝ}

private lemma weightInt (hh : fast 3 h) : Integrable (weight h) := by
  obtain ⟨hc,C,hC,hb⟩ := hh
  have hi : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]
    norm_num
  refine (hi.const_mul C).mono' (Continuous.aestronglyMeasurable (by unfold weight; fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [weight, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hb x) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_abs_self x])) hC.le

private lemma accZero (hs : posSupp h) {x : ℝ} (hx : x < 0) : acc h x = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  simp [weight, hs t ((mem_Iic.mp ht).trans_lt hx)]

private lemma adjustedSupp (T : ℝ) (hs : posSupp h) : posSupp (adjusted T h) := by
  intro x hx
  simp [adjusted, hs x hx, accZero hs hx]

private lemma adjustedFast (hT : 0 < T) (hh : fast 3 h) (hs : posSupp h) :
    fast 2 (adjusted T h) := by
  have hi := weightInt hh
  have hc : Continuous (acc h) := by
    have he : acc h = fun x => (∫ t in (0:ℝ)..x, weight h t) + acc h 0 := by
      funext x
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
      exact (sub_add_cancel _ _).symm
    rw [he]
    exact (hi.continuous_primitive 0).add continuous_const
  obtain ⟨ch,C,hC,hb⟩ := hh
  let D := ∫ t, ‖weight h t‖
  have hd : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  refine ⟨by unfold adjusted; fun_prop, C + 1/T * D, by positivity, ?_⟩
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · rw [adjustedSupp T hs x hx, abs_zero]
    positivity
  have ha : |acc h x| ≤ D := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (ae_of_all _ fun t => norm_nonneg _))
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hb x).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg x])) hC.le
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/T * Real.exp (-(2*x))),
      abs_of_nonneg hx, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity))
      (Real.exp_pos _).le

private def tilted (z : ℂ) (h : ℝ → ℝ) (x : ℝ) := Complex.exp (z*x) * h x
private def decay (z : ℂ) := (Ici (0 : ℝ)).indicator (fun x => Complex.exp ((z-2)*x))

private lemma tilt_conv (z : ℂ) (h : ℝ → ℝ) (x : ℝ) :
    (tilted z h ⋆[ContinuousLinearMap.mul ℂ ℂ] decay z) x =
    Complex.exp (z*x) * (Real.exp (-(2*x)) * acc h x : ℝ) := by
  rw [convolution_def, acc, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_const_mul, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [ContinuousLinearMap.mul_apply', decay]
  by_cases ht : t ≤ x
  · rw [indicator_of_mem (mem_Iic.mpr ht), indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr ht))]
    unfold weight tilted
    push_cast
    rw [mul_right_comm, ← Complex.exp_add, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    ring_nf
  · rw [indicator_of_notMem (show t ∉ Iic x from ht),
      indicator_of_notMem (show x-t ∉ Ici (0:ℝ) from fun hm => ht (sub_nonneg.mp (mem_Ici.mp hm))), mul_zero]

private lemma adjustedLap (T : ℝ) (hh : fast 3 h) (z : ℂ) (hz : |z.re| < 1) :
    lap (adjusted T h) z = lap h z * (1 + 1/(T*(2-z))) := by
  have hneg : (z-2).re < 0 := by simp; linarith [le_abs_self z.re]
  have hi : Integrable (tilted z h) := lap_int hh (by linarith)
  have hd : Integrable (decay z) :=
    (integrable_indicator_iff measurableSet_Ici).mpr (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_complex_Ioi hneg 0))
  have hval : ∫ x, decay z x = 1/(2-z) := by
    rw [decay, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi hneg]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← neg_sub 2 z, neg_div_neg_eq]
  have he : tilted z (adjusted T h) = fun x => tilted z h x +
      (1/(T:ℂ)) * (tilted z h ⋆[ContinuousLinearMap.mul ℂ ℂ] decay z) x := by
    funext x
    rw [tilt_conv]
    unfold tilted adjusted
    push_cast
    ring
  change (∫ x, tilted z (adjusted T h) x) = _
  rw [he, integral_add hi ((hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hd).const_mul _),
    integral_const_mul, integral_convolution _ hi hd, hval, ContinuousLinearMap.mul_apply']
  change lap h z + _ * (lap h z * _) = _
  rw [div_mul_eq_div_div]
  ring

private lemma early {b : ℝ} (he : ∀ x, x ≤ b → 0 ≤ h x) {x : ℝ} (hx : x ≤ b) :
    0 ≤ acc h x :=
  setIntegral_nonneg measurableSet_Iic fun t ht =>
    mul_nonneg (Real.exp_pos _).le (he t ((mem_Iic.mp ht).trans hx))

private lemma reserve (hT : 0 < T) {n : ℝ} (hn : 2 ≤ n) (hh : fast 3 h)
    (he : ∀ x, x ≤ n/T → 0 ≤ h x)
    (hl : ∀ x, (n-1)/T ≤ x → x ≤ n/T → T/(200*n) ≤ h x) :
    1/(200*n) ≤ acc h (n/T) := by
  have hp : 0 < n := by linarith
  let a := (n-1)/T
  let b := n/T
  have ha : 0 ≤ a := div_nonneg (by linarith) hT.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hT.le
  have hi := weightInt hh
  have hb := early he hab
  have hval : (∫ _ : ℝ in Ioc a b, T/(200*n)) = 1/(200*n) := by
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
    unfold a b
    field_simp
    ring
  have hmon : 1/(200*n) ≤ acc h b - acc h a := by
    rw [← hval, acc, acc, intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn
      measurableSet_Ioc fun t ht => ?_
    have ht0 := ha.trans ht.1.le
    exact (hl t ht.1.le ht.2).trans (le_mul_of_one_le_left (he t ht.2)
      (Real.one_le_exp_iff.mpr (by positivity)))
  exact hmon.trans (sub_le_self _ hb)

private lemma loss (T : ℝ) (hh : fast 3 h)
    (hf : ∀ x : ℝ, -(1/T^4) * Real.exp (-(3*x)) ≤ h x)
    {b x : ℝ} (hb : 0 ≤ b) (hx : b ≤ x) :
    -(1/T^4) ≤ acc h x - acc h b := by
  have hi := weightInt hh
  have hd := (integrableOn_exp_neg_Ioi 0).mono_set
    (show Ioc b x ⊆ Ioi (0:ℝ) from fun _ ht => hb.trans_lt ht.1)
  have hle : (∫ t in Ioc b x, Real.exp (-t)) ≤ 1 := by
    rw [← integral_exp_neg_Ioi_zero]
    refine setIntegral_mono_set (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun t => (Real.exp_pos _).le) ?_
    exact ae_of_all _ fun _ ht => hb.trans_lt ht.1
  rw [acc, acc, intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    intervalIntegral.integral_of_le hx]
  refine le_trans (b := ∫ t in Ioc b x, -(1/T^4) * Real.exp (-t)) ?_ ?_
  · rw [integral_const_mul]
    simpa using mul_le_mul_of_nonpos_left hle (show -(1/T^4) ≤ 0 by simp; positivity)
  · refine setIntegral_mono_on (hd.const_mul _) hi.integrableOn measurableSet_Ioc fun t _ => ?_
    unfold weight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf t) (Real.exp_pos _).le)
    rw [mul_left_comm, ← Real.exp_add, show 2*t + -(3*t) = -t by ring]

private lemma payment (hT : 10000 ≤ T) {n : ℝ} (hn : 2 ≤ n) (hnT : n ≤ T)
    {r : ℝ} (hr : 1/(200*n) - 1/T^4 ≤ r) : 1/T^4 ≤ 1/T * r := by
  have ht : 0 < T := by linarith
  have hp : 0 < n := by linarith
  have hle : 1/(200*T) ≤ 1/(200*n) := by gcongr
  refine le_trans (b := 1/T * (1/(200*T) - 1/T^4)) ?_
    (mul_le_mul_of_nonneg_left ((sub_le_sub hle (le_refl _)).trans hr) (by positivity))
  have hsq : 10000 ≤ T^2 := by nlinarith
  have hc := mul_le_mul_of_nonneg_right hsq ht.le
  field_simp
  nlinarith

theorem buffer : ∀ T : ℝ, 10000 ≤ T → ∀ n : ℕ, 2 ≤ n → (n:ℝ) ≤ T →
    ∀ h : ℝ → ℝ, fast 3 h → posSupp h →
    (∀ x : ℝ, x ≤ (n:ℝ)/T → 0 ≤ h x) →
    (∀ x : ℝ, ((n:ℝ)-1)/T ≤ x → x ≤ (n:ℝ)/T → T/(200*n) ≤ h x) →
    (∀ x : ℝ, -(1/T^4) * Real.exp (-(3*x)) ≤ h x) →
    ∃ f : ℝ → ℝ, fast 2 f ∧ posSupp f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ z : ℂ, |z.re| < 1 → lap f z = lap h z * (1 + 1/(T*(2-z))) := by
  intro T hT n hn hnT h hh hs he hl hf
  have ht : 0 < T := by linarith
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨adjusted T h, adjustedFast ht hh hs, adjustedSupp T hs, ?_, adjustedLap T hh⟩
  intro x
  rcases le_total x ((n:ℝ)/T) with hx | hx
  · exact add_nonneg (he x hx) (mul_nonneg (by positivity) (early he hx))
  have hb : 0 ≤ (n:ℝ)/T := by positivity
  have hres := reserve ht hp hh he hl
  have hmin := loss T hh hf hb hx
  have hpay := payment hT hp hnT (r := acc h x) (by linarith)
  have hex : Real.exp (-(3*x)) ≤ Real.exp (-(2*x)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hdom : 1/T^4 * Real.exp (-(3*x)) ≤ 1/T * Real.exp (-(2*x)) * acc h x := by
    rw [mul_right_comm (1/T)]
    exact mul_le_mul hpay hex (Real.exp_pos _).le ((by positivity : 0 ≤ 1/T^4).trans hpay)
  unfold adjusted
  linarith [hf x]

end Causal
