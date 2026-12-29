import Conjectures.TriangleLogSaving.Zn06.Carrier

noncomputable section
open MeasureTheory ZE Filter
open scoped Topology ContDiff Real
namespace OneSide

variable {a q : ℝ}

private lemma select_deriv (a : ℝ) (w : ℂ) (x : ℝ) :
    HasDerivAt (select a w) (Complex.exp (w*x) *
      (w*cut (a*x) + ((deriv cut (a*x)*a : ℝ):ℂ))) x := by
  have hh := (cut_smooth.differentiable (by simp) (a*x)).hasDerivAt
  have ht := (hh.comp x ((hasDerivAt_id' x).const_mul a)).ofReal_comp
  refine (((Complex.ofRealCLM.hasDerivAt.const_mul w).cexp).mul ht).congr_deriv ?_
  simp
  ring

lemma cut_diff : ∃ D : ℝ, 1 ≤ D ∧ ∀ x, |deriv cut x| ≤ D :=
  (cut_box.der (cut_smooth.continuous_deriv (by simp))).bdd

private lemma select_flux {D : ℝ} (hd : ∀ x, |deriv cut x| ≤ D) (ha : 1 ≤ a)
    {w : ℂ} (hw : |w.re| ≤ 1) :
    Integrable (deriv (select a w)) ∧
    (∫ x, ‖deriv (select a w) x‖) ≤ 6 * (‖w‖ + D*a) := by
  have ha' : 0 < a := by linarith
  have he : deriv (select a w) =
      fun (x : ℝ) => Complex.exp (w*x) * (w*cut (a*x) + ((deriv cut (a*x)*a : ℝ):ℂ)) :=
    funext fun x => (select_deriv a w x).deriv
  have hc : Continuous (deriv (select a w)) := by
    rw [he]
    have ht := cut.continuous
    have hu := cut_smooth.continuous_deriv (by simp)
    fun_prop
  have hs (x : ℝ) (hx : 1 < |x|) : deriv (select a w) x = 0 := by
    have h : 1/a < |x| := (div_le_one ha').mpr ha |>.trans_lt hx
    have heq : select a w =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with t ht
      exact select_vanish ha' w t ht
    rw [heq.deriv_eq]
    simp
  suffices h : ∀ x : ℝ, |x| ≤ 1 → ‖deriv (select a w) x‖ ≤ 3*(‖w‖ + D*a) by
    simpa only [show 2*1*(3*(‖w‖ + D*a)) = 6*(‖w‖ + D*a) by ring]
      using box_l1 hc hs zero_le_one h
  intro x hx
  rw [he,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine mul_le_mul (small_exp hw hx) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
  rw [norm_mul,Complex.norm_of_nonneg cut.nonneg,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos ha']
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) cut.le_one)
    (mul_le_mul_of_nonneg_right (hd _) ha'.le)

lemma pulse_cap (a q x : ℝ) (hx : 0 ≤ x) : ‖pulse a q x‖ ≤ 1 := by
  refine (select_norm _ _ _).trans (Real.exp_le_one_iff.mpr ?_)
  simp [center,point]
  linarith

lemma pulse_probe {D : ℝ} (hd : ∀ x, |deriv cut x| ≤ D) (ha : 1 ≤ a)
    (hc : ‖spec a q 0‖ * ang ≤ (6/a)^2) :
    Probe (pulse a q) (6/a) (6 * (‖1-center q‖ + D*a)) := by
  have ha' : 0 < a := by linarith
  have ht : |(-center q).re| ≤ 1 := by norm_num [center,point]
  have hk : |(1-center q).re| ≤ 1 := by norm_num [center,point]
  have hw : wt (pulse a q) = select a (1-center q) := by
    funext x
    rw [wt,pulse,select,select,Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
    ring_nf
  obtain ⟨hi,hb⟩ := select_flux hd ha hk
  have hv (x : ℝ) (hx : |x| ≤ 1/a) : ‖pulse a q x‖ ≤ 3 :=
    (select_norm _ _ _).trans (small_exp ht (hx.trans ((div_le_one ha').mpr ha)))
  have hs := select_vanish ha' (-center q)
  obtain ⟨hf,hm⟩ := box_l1 (select_cont _ _) hs (by positivity) hv
  have hec : Continuous (err (pulse a q)) := by
    have := select_cont a (-center q)
    unfold err pulse
    fun_prop
  have hes (x : ℝ) (hx : 1/a < |x|) : err (pulse a q) x = 0 := by
    simp [err,pulse,hs x hx]
  have he (x : ℝ) (hx : |x| ≤ 1/a) : ‖err (pulse a q) x‖ ≤ 2*(1/a)*3 := by
    rw [err,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |_ - 1| * ‖pulse a q x‖)]
    have ht : |-x| ≤ 1/a := by simpa using hx
    exact mul_le_mul ((Real.abs_exp_sub_one_le (ht.trans ((div_le_one ha').mpr ha))).trans
      (by gcongr)) (hv x hx) (norm_nonneg _) (by positivity)
  obtain ⟨hei,hme⟩ := box_l1 hec hes (by positivity) he
  refine ⟨select_cont _ _,hf,hm.trans ?_,?_,?_,?_,?_,hei,?_,?_⟩
  · exact le_of_eq (by ring)
  · rw [hw]; exact select_int ha' _
  · rw [hw]; exact fun x => (select_deriv _ _ x).differentiableAt
  · rwa [hw]
  · rwa [hw]
  · refine (integral_mono hei hei.norm (fun x => le_abs_self _)).trans (hme.trans ?_)
    field_simp
    norm_num
  · have hh := select_pair ha' q 0
    simp only [zero_mul,Complex.exp_zero,one_mul] at hh
    rw [← hh,norm_mul,Complex.norm_of_nonneg ang_pos.le]
    exact hc

end OneSide
