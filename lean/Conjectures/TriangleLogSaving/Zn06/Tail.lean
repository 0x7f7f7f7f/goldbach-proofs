import Conjectures.TriangleLogSaving.Zn06.Curve

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval Real
namespace OneSide

variable {F : ℂ → ℂ} {C a : ℝ}

lemma invLine_deriv (hi : Integrable (fun t => F (point a t)))
    (hd : Integrable (fun t => dot F (point a t))) (x : ℝ) :
    HasDerivAt (invLine F a) (invLine (dot F) a x) x := by
  have hn : {w : ℝ | -a*w < -a*x+1} ∈ 𝓝 x :=
    (show Continuous (fun w : ℝ => -a*w) by fun_prop).continuousAt.eventually (gt_mem_nhds (lt_add_one (-a*x)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := invRow F a) (F' := invRow (dot F) a)
    hn (Eventually.of_forall fun w => (invRow_int hi w).aestronglyMeasurable)
    (invRow_int hi x) (invRow_int hd x).aestronglyMeasurable ?_
    (hd.norm.mul_const (Real.exp (-a*x+1))) ?_).2
  · refine ae_of_all _ fun t w hw => ?_
    rw [invRow_norm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hw)) (norm_nonneg _)
  · refine ae_of_all _ fun t w _ => ?_
    refine (((Complex.ofRealCLM.hasDerivAt.const_mul (-(point a t))).cexp).const_mul
      (F (point a t))).congr_deriv ?_
    simp [invRow,ix,dot]
    ring

lemma Trace.pair (h : Trace F C) (ha : |a| ≤ 2) : Pair a F (invLine F 0) :=
  ⟨h.cont ha, h.int ha, h.contour ha⟩

lemma Trace.diff (h : Trace F C) : Differentiable ℝ (invLine F 0) := fun x =>
  (invLine_deriv (h.int (by norm_num : |(0:ℝ)| ≤ 2)) (h.dot_int (by norm_num)) x).differentiableAt

lemma Trace.both (h : Trace F C) (x : ℝ) :
    ‖invLine F 0 x‖ ≤ C*π * Real.exp (-(2*|x|)) ∧
    ‖deriv (invLine F 0) x‖ ≤ C*π * Real.exp (-(2*|x|)) := by
  obtain ⟨b,hb,he⟩ : ∃ b : ℝ, |b| ≤ 2 ∧ -b*x = -(2*|x|) := by
    rcases le_total 0 x with hx|hx
    · exact ⟨2, by norm_num, by rw [abs_of_nonneg hx,neg_mul]⟩
    exact ⟨-2,by norm_num,by rw [abs_of_nonpos hx]; ring⟩
  rw [← funext (h.contour hb), (invLine_deriv (h.int hb) (h.dot_int hb) x).deriv, ← he]
  exact ⟨invLine_bound (fun t => (trace_quad h hb t).1) x,
    invLine_bound (fun t => (trace_quad h hb t).2) x⟩

lemma Trace.der_cont (h : Trace F C) : Continuous (deriv (invLine F 0)) := by
  have hd := h.dot_int (by norm_num : |(0:ℝ)| ≤ 2)
  have hi := h.int (by norm_num : |(0:ℝ)| ≤ 2)
  have he : deriv (invLine F 0) = invLine (dot F) 0 :=
    funext fun x => (invLine_deriv hi hd x).deriv
  rw [he]
  apply continuous_of_dominated (bound := fun t => ‖dot F (point 0 t)‖)
  · exact fun x => (invRow_int hd x).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun t => by simp [invRow_norm]
  · exact hd.norm
  · exact ae_of_all _ fun t => by unfold invRow ix; fun_prop

lemma exp_tail : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]
  norm_num

lemma exp_tail_eval : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]

lemma tail_l1 {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {D : ℝ} (hc : Continuous g)
    (h : ∀ x, ‖g x‖ ≤ D * Real.exp (-|x|)) :
    Integrable g ∧ (∫ x, ‖g x‖) ≤ 2 * D := by
  have hi := exp_tail.const_mul D
  have hg := hi.mono' hc.aestronglyMeasurable (ae_of_all _ h)
  refine ⟨hg,(integral_mono hg.norm hi h).trans ?_⟩
  rw [integral_const_mul,exp_tail_eval,mul_comm]

lemma wt_diff {U : ℝ → ℂ} (hd : Differentiable ℝ U) (x : ℝ) :
    HasDerivAt (wt U) ((Real.exp x:ℂ)*(U x + deriv U x)) x := by
  refine (((Real.hasDerivAt_exp x).ofReal_comp).mul (hd x).hasDerivAt).congr_deriv ?_
  rw [mul_add]

lemma Trace.probe (h : Trace F C) (hc : 0 ≤ C) {A : ℝ} (ha : 0 ≤ A)
    (hs : 4*C*π ≤ A^2) (hb : A ≤ 1) :
    Probe (invLine F 0) A 1 := by
  let U := invLine F 0
  have ht : 2*(C*π) ≤ A^2 := by nlinarith [mul_nonneg hc Real.pi_pos.le]
  have he : A^2 ≤ A := pow_le_of_le_one ha hb (by decide)
  have htc := h.diff.continuous
  have hv (x : ℝ) : ‖U x‖ ≤ C*π * Real.exp (-|x|) :=
    (h.both _).1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg x])) (by positivity))
  obtain ⟨hi,him⟩ := tail_l1 htc hv
  have hw (x : ℝ) : Real.exp x * Real.exp (-(2*|x|)) ≤ Real.exp (-|x|) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [le_abs_self x]
  have hw' (x : ℝ) : ‖(Real.exp x : ℂ)‖ * ‖U x‖ ≤ C*π * Real.exp (-|x|) := by
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (h.both x).1 (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hw _) (by positivity)
  have hwc : Continuous (wt U) := by unfold wt U; fun_prop
  have hwi := (tail_l1 hwc (fun x => by rw [wt,norm_mul]; exact hw' x)).1
  have hd : Differentiable ℝ (wt U) := fun x => (wt_diff h.diff x).differentiableAt
  have hde : deriv (wt U) = fun x => (Real.exp x:ℂ)*(U x + deriv U x) :=
    funext fun x => (wt_diff h.diff x).deriv
  have hdc : Continuous (deriv (wt U)) := by
    rw [hde]
    exact (by fun_prop : Continuous (fun x : ℝ => (Real.exp x:ℂ))).mul (htc.add h.der_cont)
  have hds (x : ℝ) : ‖deriv (wt U) x‖ ≤ 2*(C*π) * Real.exp (-|x|) := by
    rw [hde,norm_mul,two_mul,add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add (hw' x) ?_
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (h.both x).2 (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hw _) (by positivity)
  obtain ⟨hdi,hdm⟩ := tail_l1 hdc hds
  have hec : Continuous (err U) := by unfold err U; fun_prop
  have hes (x : ℝ) : ‖err U x‖ ≤ 2*(C*π) * Real.exp (-|x|) := by
    rw [err,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |_ - 1| * ‖U x‖)]
    have h₁ : |Real.exp (-x)-1| ≤ 2*Real.exp |x| := by
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos (-x),Real.one_le_exp_iff.mpr (abs_nonneg x),
        Real.exp_le_exp.mpr (neg_le_abs x)]
    refine (mul_le_mul h₁ (h.both x).1 (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, show |x| + -(2*|x|) = -|x| by ring]
  obtain ⟨hei,hem⟩ := tail_l1 hec hes
  refine ⟨htc,hi,him.trans (ht.trans he),hwi,hd,hdi,hdm.trans ?_,hei,?_,
    (norm_integral_le_integral_norm _).trans (him.trans ht)⟩
  · linarith
  · apply (integral_mono hei hei.norm (fun x => le_abs_self _)).trans
    linarith

end OneSide
