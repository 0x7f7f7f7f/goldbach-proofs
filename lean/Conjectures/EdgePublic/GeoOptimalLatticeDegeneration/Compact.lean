import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Defs

namespace Short173
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate

def th (τ z : ℂ) := jacobiTheta₂ z τ
def phi (τ z : ℂ) := z + (τ.im : ℂ)/(Real.pi:ℂ) * (jacobiTheta₂' z τ / th τ z)
def refl (τ z : ℂ) := conj (phi τ (conj (phi τ z))) - z
def u (τ z : ℂ) : ℝ := ‖th τ z‖ * Real.exp (-Real.pi * z.im^2 / τ.im)
def box (τ : ℂ) := {z : ℂ | z.re ∈ Set.Icc 0 1 ∧ z.im ∈ Set.Icc (-τ.im/2) (τ.im/2)}
def mom (τ : ℂ) (p : ℝ) := ∫ z in box τ, u τ z ^ p
def good (τ : ℂ) (m h : ℝ) := {z : ℂ | z ∈ box τ ∧ m ≤ u τ z ∧ ‖phi τ z - conj z‖ ≤ h}
def shapes (M : ℝ) := {τ : ℂ | 1/2 ≤ τ.im ∧ τ.im ≤ M ∧ |τ.re| ≤ 1/2}
end
end Short173

namespace Short173.Rect
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate
noncomputable section

def xy (x y : ℝ) : ℂ := (x : ℂ) + Complex.I * (y : ℂ)

theorem box_eq (τ : ℂ) : box τ = Complex.measurableEquivRealProd ⁻¹'
    (Icc (0:ℝ) 1 ×ˢ Icc (-τ.im/2) (τ.im/2)) := rfl

theorem compact (τ : ℂ) : IsCompact (box τ) := by
  have h : IsClosed (box τ) :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  refine (isCompact_closedBall (0:ℂ) (1 + τ.im/2)).of_isClosed_subset h ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
    (by rw [abs_of_nonneg hz.1.1]; exact hz.1.2) (abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2⟩))

theorem area (τ : ℂ) (hτ : 0 < τ.im) : volume.real (box τ) = τ.im := by
  rw [box_eq, Measure.real, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod volume from rfl, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  ring

theorem rows {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (τ : ℂ) (hτ : 0 < τ.im) (F : ℂ → E) (hF : Continuous F) :
    (∫ z in box τ, F z) = (∫ x in (0:ℝ)..1, ∫ y in -τ.im/2..τ.im/2, F (xy x y)) ∧
    (∫ z in box τ, F z) = (∫ y in -τ.im/2..τ.im/2, ∫ x in (0:ℝ)..1, F (xy x y)) := by
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod.symm
  have h := he.restrict_preimage (compact τ).measurableSet
  have ha : MeasurePreserving e
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (-τ.im/2) (τ.im/2))))
      (volume.restrict (box τ)) := by
    rw [Measure.prod_restrict]
    exact h
  have hf : Integrable F (volume.restrict (box τ)) := hF.continuousOn.integrableOn_compact (compact τ)
  have hg := (ha.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hs : -τ.im/2 ≤ τ.im/2 := by linarith
  simp_rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  have hxy (x y : ℝ) : e (x,y) = xy x y := by
    apply Complex.ext <;> simp [e, xy, Complex.measurableEquivRealProd_symm_apply]
  rw [← ha.integral_comp e.measurableEmbedding F, integral_prod (fun p => F (e p)) hg]
  constructor
  · simp only [hxy]
  · rw [integral_integral_swap (f := fun x y => F (e (x,y))) hg]
    simp only [hxy]

theorem th_cont (τ : ℂ) (hτ : 0 < τ.im) : Continuous (th τ) := by
  refine continuous_iff_continuousAt.mpr (fun z => ?_)
  exact (hasDerivAt_jacobiTheta₂_fst z hτ).continuousAt

theorem u_cont (τ : ℂ) (hτ : 0 < τ.im) : Continuous (u τ) := by
  have h := th_cont τ hτ
  unfold u
  fun_prop

theorem up_cont (τ : ℂ) (hτ : 0 < τ.im) (p : ℝ) (hp : 0 ≤ p) :
    Continuous (fun z => u τ z ^ p) :=
  (u_cont τ hτ).rpow_const fun _ => Or.inr hp

theorem u_step (τ z : ℂ) (hτ : 0 < τ.im) : u τ (z+τ) = u τ z := by
  unfold u th
  rw [jacobiTheta₂_add_left', norm_mul, Complex.norm_exp, mul_comm (Real.exp _) ‖_‖,
    mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

theorem translate (f : ℝ → ℝ) (a b d : ℝ) (hp : Function.Periodic f (b-a)) :
    (∫ x in a..b, f (x+d)) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [show a+d+(b-a)=b+d by ring, show a+(b-a)=b by ring] using
    hp.intervalIntegral_add_eq (a+d) a

theorem shift (τ : ℂ) (hτ : 0 < τ.im) (p : ℝ) (hp : 0 ≤ p) (v : ℂ) :
    (∫ z in box τ, u τ (z+v) ^ p) = mom τ p := by
  let F := fun z => u τ z ^ p
  let H := fun y : ℝ => ∫ x in (0:ℝ)..1, F (xy x y)
  have hc := up_cont τ hτ p hp
  have hu (y d : ℝ) : (∫ x in (0:ℝ)..1, F (xy (x+d) y)) = H y := by
    apply translate (fun x => F (xy x y)) 0 1 d
    intro x
    have he : xy (x+(1-0)) y = xy x y + 1 := by unfold xy; push_cast; ring
    simp only [he]
    simp [F, u, th, jacobiTheta₂_add_left]
  have ht : Function.Periodic H (τ.im/2 - -τ.im/2) := by
    rw [show τ.im/2 - -τ.im/2=τ.im by ring]
    intro y
    rw [← hu y (-τ.re)]
    have he (x : ℝ) : xy x (y+τ.im) = xy (x + -τ.re) y + τ := by
      apply Complex.ext <;> simp [xy]
    simp only [H, he, F, u_step τ _ hτ]
  have he (x y : ℝ) : xy x y + v = xy (x+v.re) (y+v.im) := by
    apply Complex.ext <;> simp [xy]
  unfold mom
  rw [(rows τ hτ (fun z => u τ (z+v) ^ p) (hc.comp (continuous_id.add continuous_const) : Continuous (fun z =>
      u τ (z+v) ^ p))).2, (rows τ hτ _ hc).2]
  simp_rw [he]
  change (∫ y in -τ.im/2..τ.im/2, ∫ x in (0:ℝ)..1, F (xy (x+v.re) (y+v.im))) = _
  simp_rw [hu]
  exact translate H _ _ _ ht

theorem row (τ : ℂ) (hτ : 0 < τ.im) (y : ℝ) :
    (∫ x in (0:ℝ)..1, th τ (xy x y)) = 1 := by
  let F := fun (n : ℤ) (x : ℝ) => jacobiTheta₂_term n (xy x y) τ
  have hc (n : ℤ) : Continuous (F n) := by
    unfold F jacobiTheta₂_term xy
    fun_prop
  have hi (n : ℤ) : Integrable (F n) (volume.restrict (Icc 0 1)) :=
    (hc n).continuousOn.integrableOn_compact isCompact_Icc
  have hn (n : ℤ) (x : ℝ) : ‖F n x‖ = ‖jacobiTheta₂_term n (xy 0 y) τ‖ := by
    simp [F, norm_jacobiTheta₂_term, xy]
  have hs : Summable fun n => ∫ x in Icc (0:ℝ) 1, ‖F n x‖ := by
    simpa only [hn, setIntegral_const, Real.volume_real_Icc_of_le (zero_le_one : (0:ℝ) ≤ 1),
        sub_zero, one_smul] using ((summable_jacobiTheta₂_term_iff (xy 0 y) τ).mpr hτ).norm
  rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  change (∫ x in Icc (0:ℝ) 1, ∑' n, F n x) = 1
  rw [← integral_tsum_of_summable_integral_norm hi hs, tsum_eq_single 0]
  · simp [F, jacobiTheta₂_term]
  · intro n hn'
    let d : ℂ := n * (2 * Real.pi * Complex.I)
    have hd : d ≠ 0 := by
      unfold d
      exact mul_ne_zero (by exact_mod_cast hn') (by exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (x : ℝ) : F n x = Complex.exp (d * x) * F n 0 := by
      unfold F xy jacobiTheta₂_term d
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show (F n) = (fun x : ℝ => Complex.exp (d * x) * F n 0) from funext he]
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1), integral_exp_mul_complex hd]
    simp [d, Complex.exp_int_mul_two_pi_mul_I]

theorem mean (τ : ℂ) (hτ : 0 < τ.im) :
    (∫ z in box τ, (th τ z).re) = τ.im := by
  have hi : Integrable (th τ) (volume.restrict (box τ)) :=
    (th_cont τ hτ).continuousOn.integrableOn_compact (compact τ)
  have h := integral_re hi
  change (∫ z in box τ, (th τ z).re) = (∫ z in box τ, th τ z).re at h
  rw [h, (rows τ hτ (th τ) (th_cont τ hτ)).2]
  simp_rw [row τ hτ]
  rw [intervalIntegral.integral_const]
  simp
  ring

theorem lo (M : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ τ ∈ shapes M, ∀ β : ℝ, 2 ≤ β →
      volume.real (box τ) * d ^ β ≤ mom τ β := by
  let d := Real.exp (-Real.pi * M / 4)
  refine ⟨d, Real.exp_pos _, ?_⟩
  intro τ ht β hb
  have hτ : 0 < τ.im := by linarith [ht.1]
  have hb' : 0 ≤ β := by linarith
  have hd : 0 < d := Real.exp_pos _
  let f := fun z => 1 + β * ((th τ z).re - 1)
  have hc := Complex.continuous_re.comp (th_cont τ hτ)
  have hi (g : ℂ → ℝ) (hg : Continuous g) : Integrable g (volume.restrict (box τ)) :=
    hg.continuousOn.integrableOn_compact (compact τ)
  have hmean : (∫ z in box τ, f z) = volume.real (box τ) := by
    unfold f
    have hc' := hi (fun z => (th τ z).re) hc
    have h1 := hi (fun _ => 1) continuous_const
    have hr := hi (fun z => β * ((th τ z).re - 1)) (by fun_prop)
    rw [integral_add h1 hr, integral_const_mul,
      integral_sub hc' h1, mean τ hτ, setIntegral_const, area τ hτ]
    simp
  rw [← hmean, ← integral_mul_const]
  apply setIntegral_mono_on (hi _ (by unfold f; fun_prop)) (hi _ (up_cont τ hτ β hb'))
    (compact τ).measurableSet
  intro z hz
  have hy : z.im ^ 2 ≤ (τ.im/2)^2 := by nlinarith [hz.2.1, hz.2.2]
  have he : d ≤ Real.exp (-Real.pi * z.im^2 / τ.im) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hτ]
    have hy' : z.im ^ 2 ≤ M * τ.im/4 := by nlinarith [ht.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hy' Real.pi_pos.le]
  have hf : f z ≤ ‖th τ z‖ ^ β := by
    have h := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ ‖th τ z‖ - 1 by linarith [norm_nonneg (th τ z)]) (show 1 ≤ β by linarith)
    rw [show 1 + (‖th τ z‖ - 1) = ‖th τ z‖ by ring] at h
    unfold f
    nlinarith [Complex.re_le_norm (th τ z)]
  refine (mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hd.le _)).trans ?_
  rw [← Real.mul_rpow (norm_nonneg _) hd.le]
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left he (norm_nonneg _)) hb'
end

end Short173.Rect

namespace Short173.Mean
open Real MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section

theorem cauchy (f : ℂ → ℂ) (hf : Differentiable ℂ f) (r : ℝ) (hr : 0 < r) :
    r * ‖deriv f 0‖ ≤ circleAverage (fun v => ‖f v‖) 0 r := by
  have eq : circleAverage (fun v : ℂ => (v - 0)⁻¹ • f v) 0 r = deriv f 0 := by
    rw [Real.circleAverage_eq_circleIntegral hr.ne']
    simp_rw [smul_smul, ← sq, inv_pow, ← one_div]
    rw [DifferentiableOn.deriv_eq_smul_circleIntegral hr hf.differentiableOn, one_div]
    exact inv_smul_smul₀ (show 2 * (π:ℂ) * Complex.I ≠ 0 by simp [Real.pi_ne_zero]) (deriv f 0)
  have he : circleAverage (fun v : ℂ => ‖(v - 0)⁻¹ • f v‖) 0 r =
      circleAverage (fun v => r⁻¹ • ‖f v‖) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro v hv
    have hn : ‖v‖ = r := by simpa [Metric.mem_sphere, abs_of_pos hr] using hv
    simp [hn]
  rw [Real.circleAverage_fun_smul, smul_eq_mul] at he
  have hn := Real.norm_circleAverage_le_circleAverage_norm
    (c := 0) (R := r) (f := fun v : ℂ => (v - 0)⁻¹ • f v)
  rw [eq, he] at hn
  exact (le_inv_mul_iff₀ hr).mp hn

theorem jensen (f : ℂ → ℝ) (hf : Continuous f) (h0 : ∀ v, 0 ≤ f v)
    (r β : ℝ) (hβ : 1 ≤ β) :
    (circleAverage f 0 r) ^ β ≤ circleAverage (fun v => f v ^ β) 0 r := by
  have hp : Continuous (fun x : ℝ => x ^ β) := Real.continuous_rpow_const (by linarith)
  have hc := hf.comp (continuous_circleMap 0 r)
  have hc' := hp.comp hc
  have ht : volume (Set.Ioc (0:ℝ) (2*π)) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hh := (convexOn_rpow hβ).map_set_average_le hp.continuousOn isClosed_Ici ht
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (Filter.Eventually.of_forall fun x => h0 (circleMap 0 r x))
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hc'.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  simpa only [setAverage_eq, Real.volume_real_Ioc, sub_zero, max_eq_left Real.two_pi_pos.le,
    circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] using hh

theorem thDiff (τ : ℂ) (ht : 0 < τ.im) : Differentiable ℂ (th τ) :=
  fun z => differentiableAt_jacobiTheta₂_fst z ht

theorem uCont (τ : ℂ) (ht : 0 < τ.im) : Continuous (u τ) := by
  unfold u
  exact (thDiff τ ht).continuous.norm.mul
    ((continuous_const.mul (Complex.continuous_im.pow 2)).div_const _).rexp

theorem uPos (τ z : ℂ) : 0 ≤ u τ z := by unfold u; positivity

theorem compactBox (τ : ℂ) : IsCompact (box τ) := by
  have h : IsClosed (box τ) :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  refine (isCompact_closedBall (0:ℂ) (1 + τ.im/2)).of_isClosed_subset h ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
    (by rw [abs_of_nonneg hz.1.1]; exact hz.1.2) (abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2⟩))

theorem measGood (τ : ℂ) (ht : 0 < τ.im) (m h : ℝ) : MeasurableSet (good τ m h) := by
  have hd : Continuous (fun z => jacobiTheta₂' z τ) := by
    have he : (fun z => jacobiTheta₂' z τ) = deriv (th τ) := by
      funext z
      exact (hasDerivAt_jacobiTheta₂_fst z ht).deriv.symm
    rw [he]
    exact (thDiff τ ht).deriv.continuous
  have hp : Measurable (phi τ) :=
    measurable_id.add (measurable_const.mul
      (hd.measurable.div (thDiff τ ht).continuous.measurable))
  exact (compactBox τ).measurableSet.inter
    ((measurableSet_le measurable_const (uCont τ ht).measurable).inter
      (measurableSet_le (hp.sub Complex.continuous_conj.measurable).norm measurable_const))

def gauged (τ z v : ℂ) : ℂ :=
  th τ (z + v) * Complex.exp (((2*π*z.im / τ.im : ℝ) : ℂ) * Complex.I * v)
    * ((Real.exp (-π*z.im^2/τ.im) : ℝ) : ℂ)

theorem gaugeDiff (τ z : ℂ) (ht : 0 < τ.im) : Differentiable ℂ (gauged τ z) := by
  have hh : Differentiable ℂ (fun v => th τ (z + v)) :=
    (thDiff τ ht).comp ((differentiable_const z).add differentiable_id)
  exact (hh.mul ((differentiable_const (((2*π*z.im / τ.im : ℝ) : ℂ) * Complex.I)).mul differentiable_id).cexp).mul_const _

theorem gaugeDeriv (τ z : ℂ) (ht : 0 < τ.im) (hz : th τ z ≠ 0) :
    (τ.im / π) * ‖deriv (gauged τ z) 0‖ = ‖phi τ z - conj z‖ * u τ z := by
  let c := ((2*π*z.im / τ.im : ℝ) : ℂ) * Complex.I
  let w := ((Real.exp (-π*z.im^2/τ.im) : ℝ) : ℂ)
  have hh : HasDerivAt (fun v : ℂ => th τ (z + v)) (jacobiTheta₂' z τ) 0 := by
    simpa only [Function.comp_def, add_zero, mul_one, th] using
      (hasDerivAt_jacobiTheta₂_fst (z + 0) ht).comp (0:ℂ)
        ((hasDerivAt_id' (0:ℂ)).const_add z)
  have h1 : deriv (gauged τ z) 0 = (jacobiTheta₂' z τ + th τ z * c) * w := by
    have h := (hh.mul ((hasDerivAt_id' (0:ℂ)).const_mul c).cexp).mul_const w
    simpa only [mul_zero, Complex.exp_zero, mul_one, one_mul, add_zero] using! h.deriv
  have h2 : ((τ.im / π : ℝ) : ℂ) * deriv (gauged τ z) 0 =
      (phi τ z - conj z) * (th τ z * w) := by
    rw [h1, phi, add_sub_right_comm, Complex.sub_conj]
    unfold c
    push_cast
    have ht' : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  have h3 := congrArg norm h2
  unfold w at h3
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity),
      Complex.norm_of_nonneg (Real.exp_pos _).le] at h3
  exact h3

theorem gaugeNorm (τ z v : ℂ) :
    ‖gauged τ z v‖ = exp (π * v.im^2 / τ.im) * u τ (z+v) := by
  have he : ((((2*π*z.im / τ.im : ℝ) : ℂ) * Complex.I * v)).re =
      -(2*π*z.im / τ.im) * v.im := by
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re]
    ring
  unfold gauged u
  rw [norm_mul, norm_mul, Complex.norm_exp, he, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.add_im]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm (exp _) ‖th τ (z+v)‖, ← Real.exp_add]
  congr 2
  ring


theorem gaugePowDeriv (τ z : ℂ) (ht : 0 < τ.im) (hz : th τ z ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (τ.im / π) * ‖deriv (gauged τ z ^ n) 0‖ =
      n * ‖phi τ z - conj z‖ * u τ z ^ n := by
  have h0 : ‖gauged τ z 0‖ = u τ z := by simp [gaugeNorm]
  have hpow : u τ z ^ n = u τ z ^ (n - 1) * u τ z := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [deriv_pow (gaugeDiff τ z ht 0), norm_mul, norm_mul, norm_pow, h0,
    Complex.norm_natCast, hpow]
  calc
    _ = (n:ℝ) * u τ z ^ (n-1) * ((τ.im / π) * ‖deriv (gauged τ z) 0‖) := by ring
    _ = _ := by rw [gaugeDeriv τ z ht hz]; ring

theorem gaugePowNorm (τ z v : ℂ) (ht : 1/2 ≤ τ.im)
    (β : ℝ) (hβ : 2 ≤ β) (hv : ‖v‖ = 1 / √β) (n : ℕ) (hn : (n:ℝ) ≤ β / 2) :
    ‖(gauged τ z ^ n) v‖ ≤ exp π * u τ (z+v)^n := by
  have hτ : 0 < τ.im := by linarith
  have hb : 0 < β := by linarith
  have hi := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm v) 2
  rw [sq_abs, hv, div_pow, one_pow, Real.sq_sqrt hb.le] at hi
  have hi' : (n:ℝ)*v.im^2 ≤ τ.im := by
    apply le_trans (mul_le_mul hn hi (sq_nonneg _) (by positivity))
    rw [show β / 2 * (1 / β) = 1/2 by field_simp]
    exact ht
  rw [Pi.pow_apply, norm_pow, gaugeNorm, mul_pow, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (uPos _ _) _)
  rw [Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hτ]
  linarith [mul_le_mul_of_nonneg_left hi' Real.pi_pos.le]

theorem compAvg (g : ℂ → ℂ) (f : ℂ → ℝ) (hg : Differentiable ℂ g)
    (hf : Continuous f) (r : ℝ) (hr : 0 < r)
    (hb : ∀ v, ‖v‖ = r → ‖g v‖ ≤ exp π * f v) :
    r * ‖deriv g 0‖ ≤ exp π * circleAverage f 0 r := by
  refine (cauchy _ hg _ hr).trans ?_
  have hc : Continuous (fun v => exp π * f v) := hf.const_mul _
  have h1 := Real.circleAverage_mono (c := 0) (R := r)
    (hg.continuous.norm.continuousOn.circleIntegrable hr.le)
    (hc.continuousOn.circleIntegrable hr.le)
    (fun v hv => hb v (by simpa [Metric.mem_sphere, abs_of_pos hr] using hv))
  rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
  exact h1

theorem around (τ z : ℂ) (ht : 1/2 ≤ τ.im) (β : ℝ) (hβ : 2 ≤ β)
    (n : ℕ) (hn : (n:ℝ) ≤ β / 2) :
    (1 / √β) * ‖deriv (gauged τ z ^ n) 0‖ ≤
    exp π * circleAverage (fun v => u τ (z+v)^n) 0 (1 / √β) := by
  have hτ : 0 < τ.im := by linarith
  have hb : 0 < β := by linarith
  have hc : Continuous (fun v => u τ (z+v)) :=
    (uCont τ hτ).comp (continuous_const.add continuous_id)
  exact compAvg _ _ ((gaugeDiff τ z hτ).pow _) (hc.pow _) _ (by positivity)
    (fun v hv => gaugePowNorm τ z v ht β hβ hv n hn)

theorem largeGrad (M : ℝ) (hM : 1 ≤ M) (τ : ℂ) (ht : τ ∈ shapes M)
    (β : ℝ) (hβ : 2 ≤ β) (z : ℂ) (hz : th τ z ≠ 0)
    (hbad : 8 * (M / π) * exp π / √β ≤ ‖phi τ z - conj z‖)
    (n : ℕ) (hn : 1 ≤ n) (hlo : β / 4 ≤ (n:ℝ)) (hhi : (n:ℝ) ≤ β / 2) :
    2 * u τ z^n ≤ circleAverage (fun v => u τ (z+v)^n) 0 (1 / √β) := by
  have hm : 0 < M := by linarith
  have hb : 0 < β := by linarith
  have ha := around τ z ht.1 β hβ n hhi
  have hd := gaugePowDeriv τ z (by linarith [ht.1]) hz n hn
  have hG := mul_le_mul hlo hbad (by positivity) (by positivity)
  have hl := div_le_div_of_nonneg_right ht.2.1 Real.pi_pos.le
  apply le_of_mul_le_mul_left _ (show 0 < M / π * exp π by positivity)
  calc
    _ = (1 / √β) * ((β / 4) * (8 * (M / π) * exp π / √β) * u τ z^n) := by
      have : √β ^ 2 = β := Real.sq_sqrt hb.le
      field_simp
      ring_nf
      rw [this]
    _ ≤ (1 / √β) * ((n:ℝ) * ‖phi τ z - conj z‖ * u τ z^n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hG (pow_nonneg (uPos _ _) _)) (by positivity)
    _ = (τ.im / π) * (1 / √β * ‖deriv (gauged τ z ^ n) 0‖) := by
      rw [← hd]
      ring
    _ ≤ M / π * (exp π * circleAverage (fun v => u τ (z+v)^n) 0 (1 / √β)) :=
      mul_le_mul hl ha (by positivity) (by positivity)
    _ = _ := by ring

theorem amplify (x β : ℝ) (hx : 0 ≤ x) (hβ : 2 ≤ β) : 4 * x ^ β ≤ (2*x) ^ β := by
  have h : (4:ℝ) ≤ (2:ℝ)^β := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hβ
    norm_num at hh
    exact hh
  rw [Real.mul_rpow (by norm_num) hx]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem badGrad (M : ℝ) (hM : 1 ≤ M) (τ : ℂ) (ht : τ ∈ shapes M)
    (β : ℝ) (hβ : 2 ≤ β) (z : ℂ) (hz : th τ z ≠ 0)
    (hbad : 8 * (M / π) * exp π / √β ≤ ‖phi τ z - conj z‖) :
    4 * u τ z^β ≤ circleAverage (fun v => u τ (z+v)^β) 0 (1 / √β) := by
  let n := ⌊β / 2⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlo : β / 4 ≤ (n:ℝ) := by linarith [show β/2 < (n:ℝ) + 1 from Nat.lt_floor_add_one _]
  have hhi : (n:ℝ) ≤ β / 2 := Nat.floor_le (by linarith)
  have he : (2:ℝ) ≤ β / n := (le_div_iff₀ hn0).mpr (by linarith)
  have hpow (y : ℂ) : u τ y ^ β = (u τ y ^ n) ^ (β / n : ℝ) := by
    rw [← Real.rpow_natCast_mul (uPos _ _), mul_div_cancel₀ _ hn0.ne']
  have hG := largeGrad M hM τ ht β hβ z hz hbad n hn hlo hhi
  have hc : Continuous (fun v => u τ (z+v)) :=
    (uCont τ (by linarith [ht.1])).comp (continuous_const.add continuous_id)
  have hp (v : ℂ) : 0 ≤ u τ (z+v) ^ n := pow_nonneg (uPos _ _) _
  simp_rw [hpow]
  exact (amplify _ _ (pow_nonneg (uPos _ _) _) he).trans
    ((Real.rpow_le_rpow (mul_nonneg (by norm_num) (pow_nonneg (uPos _ _) _)) hG
      (by linarith)).trans (jensen _ (hc.pow n) hp _ _ (by linarith)))

theorem avgIntegral (s : Set ℂ) (hs : IsCompact s) (f : ℂ → ℝ) (hf : Continuous f)
    (r P : ℝ) (hshift : ∀ v : ℂ, (∫ z in s, f (z+v)) = P) :
    IntegrableOn (fun z => circleAverage (fun v => f (z+v)) 0 r) s ∧
    (∫ z in s, circleAverage (fun v => f (z+v)) 0 r) = P := by
  let g := fun (z : ℂ) (θ : ℝ) => f (z + circleMap 0 r θ)
  have hc : Continuous (Function.uncurry g) :=
    hf.comp (continuous_fst.add ((continuous_circleMap 0 r).comp continuous_snd))
  have hInt : Integrable (Function.uncurry g)
      ((volume.restrict s).prod (volume.restrict (Set.Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    refine (ContinuousOn.integrableOn_compact (hs.prod (isCompact_Icc (a := 0) (b := 2*π)))
      hc.continuousOn).mono_set ?_
    exact fun x hx => ⟨hx.1, Set.Ioc_subset_Icc_self hx.2⟩
  simp_rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine ⟨hInt.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap hInt]
  unfold g
  simp_rw [hshift]
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left Real.two_pi_pos.le,
    smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

theorem splitBound (s G : Set ℂ) (hs : IsCompact s) (hg : MeasurableSet G) (hgs : G ⊆ s)
    (f a : ℂ → ℝ) (hf : Continuous f) (ha : IntegrableOn a s)
    (C : ℝ) (hc : volume.real s * C ≤ ∫ z in s, f z)
    (he : (∫ z in s, a z) = ∫ z in s, f z)
    (hpoint : ∀ z ∈ s, 4 * f z ≤ 4 * G.indicator f z + C + a z) :
    (∫ z in s, f z) ≤ 2 * ∫ z in G, f z := by
  have hi : IntegrableOn f s := ContinuousOn.integrableOn_compact hs hf.continuousOn
  have hC : IntegrableOn (fun _ : ℂ => C) s := integrableOn_const hs.measure_lt_top.ne
  have hG : IntegrableOn (fun z => 4 * G.indicator f z) s :=
    (hi.integrable.indicator hg).const_mul _
  have hGC : IntegrableOn (fun z => 4 * G.indicator f z + C) s := hG.add hC
  have h := setIntegral_mono_on (hi.integrable.const_mul (4:ℝ))
    ((hG.integrable.add hC.integrable).add ha.integrable) hs.measurableSet hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hGC.integrable ha.integrable,
    integral_add hG.integrable hC.integrable, integral_const_mul, integral_const_mul,
    setIntegral_const, setIntegral_indicator hg, Set.inter_eq_self_of_subset_right hgs,
    smul_eq_mul, he] at h
  linarith

theorem half (M : ℝ) (hM : 1 ≤ M)
    (hlo : ∃ d : ℝ, 0 < d ∧ ∀ τ ∈ shapes M, ∀ β : ℝ, 2 ≤ β →
      volume.real (box τ) * d ^ β ≤ mom τ β)
    (hshift : ∀ τ ∈ shapes M, ∀ β : ℝ, 2 ≤ β → ∀ v : ℂ,
      (∫ z in box τ, u τ (z + v) ^ β) = mom τ β) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧ ∀ τ ∈ shapes M, ∀ β : ℝ, 2 ≤ β →
      mom τ β ≤ 2 * ∫ z in good τ m (K / Real.sqrt β), u τ z ^ β := by
  obtain ⟨d,hd,hdlo⟩ := hlo
  have hm : 0 < M := by linarith
  let K := 8 * (M / π) * exp π
  refine ⟨d/2, K, by positivity, by unfold K; positivity, ?_⟩
  intro τ ht β hβ
  have hp : 0 < τ.im := by linarith [ht.1]
  have hb : 0 ≤ β := by linarith
  have hf : Continuous (fun z => u τ z ^ β) := (uCont τ hp).rpow_const (fun _ => .inr hb)
  have hs := compactBox τ
  have hg := measGood τ hp (d/2) (K / √β)
  obtain ⟨hInt, he⟩ := avgIntegral _ hs _ hf (1 / √β) _ (hshift τ ht β hβ)
  apply splitBound (box τ) _ hs hg (fun _ h => h.1) _ _ hf hInt _ (hdlo τ ht β hβ) he
  intro z hz
  have ha : 0 ≤ circleAverage (fun v => u τ (z+v)^β) 0 (1 / √β) :=
    Real.circleAverage_nonneg_of_nonneg fun v _ => Real.rpow_nonneg (uPos _ _) _
  have hD : 0 ≤ d^β := by positivity
  by_cases h : z ∈ good τ (d/2) (K / √β)
  · rw [Set.indicator_of_mem h]
    linarith
  rw [Set.indicator_of_notMem h]
  by_cases hsmall : u τ z < d/2
  · have hpow := Real.rpow_le_rpow (uPos τ z) hsmall.le hb
    have h1 := amplify (d/2) β (by positivity) hβ
    rw [show 2*(d/2) = d by ring] at h1
    linarith
  have hbad : K / √β ≤ ‖phi τ z - conj z‖ := by
    by_contra! hl
    exact h ⟨hz, le_of_not_gt hsmall, hl.le⟩
  have hn : th τ z ≠ 0 := by
    intro h0
    have hz' : u τ z = 0 := by simp [u,h0]
    linarith
  linarith [badGrad M hM τ ht β hβ z hn hbad]

end
end Short173.Mean

namespace Short173.Pack
open Filter Topology Metric

noncomputable def reduce (R : ℝ) (f : ℂ → ℂ) (w x : ℂ) : ℂ :=
  ((R/3 : ℝ) : ℂ) * dslope f w x

theorem factor {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ) (w x : ℂ) :
    ‖x-w‖ * ‖reduce R f w x‖ = (R/3) * ‖f x - f w‖ := by
  rw [reduce, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    mul_left_comm, ← norm_smul, sub_smul_dslope]

theorem analytic {c w : ℂ} {R : ℝ} (hR : 0 < R) (hw : ‖w-c‖ < R/8) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    DifferentiableOn ℂ (reduce R f w) (closedBall c R) := by
  have hw' : w ∈ ball c R := mem_ball_iff_norm.mpr (by linarith)
  exact ((Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hw')).mpr hf).const_mul _

theorem upper {c w : ℂ} {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (hw : ‖w-c‖ < R/8)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall c R))
    (hfB : ∀ x ∈ closedBall c R, ‖f x‖ ≤ B) :
    ∀ x ∈ closedBall c R, ‖reduce R f w x‖ ≤ 4/5 * B := by
  have hg := analytic hR hw hf
  have hww : w ∈ closedBall c R := mem_closedBall_iff_norm.mpr (by linarith)
  intro x hx
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball (c := c) (R := R) Set.Subset.rfl) ?_ ?_
  · intro y hy
    have hy' := frontier_ball_subset_sphere hy
    have hd : 7*R/8 ≤ ‖y-w‖ := by
      have h := norm_sub_norm_le (y-c) (w-c)
      rw [sub_sub_sub_cancel_right, mem_sphere_iff_norm.mp hy'] at h
      linarith
    have hdiff : ‖f y - f w‖ ≤ 2*B := by
      linarith [norm_sub_le (f y) (f w), hfB y (sphere_subset_closedBall hy'), hfB w hww]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 7*R/8)).mp
    calc
      _ ≤ ‖y-w‖ * ‖reduce R f w y‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = R/3 * ‖f y - f w‖ := factor hR f w y
      _ ≤ R/3 * (2*B) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ ≤ _ := by linarith [mul_pos hR hB]
  · rw [closure_ball c hR.ne']
    exact hx

theorem lower {c z w : ℂ} {R b : ℝ} (hR : 0 < R) (hz : ‖z-c‖ < R/8)
    (hw : ‖w-c‖ < R/8) {f : ℂ → ℂ} (hfb : b ≤ ‖f z‖) (hfw : ‖f w‖ ≤ b/4) :
    b ≤ ‖reduce R f w z‖ := by
  have hd : ‖z-w‖ ≤ R/4 := by
    have h := norm_sub_le (z-c) (w-c)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  have hdiff : 3*b/4 ≤ ‖f z - f w‖ := by linarith [norm_sub_norm_le (f z) (f w)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < R/4)).mp
  calc
    _ = R/3 * (3*b/4) := by ring
    _ ≤ R/3 * ‖f z - f w‖ := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = ‖z-w‖ * ‖reduce R f w z‖ := (factor hR f w z).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)

theorem smaller {R r A : ℝ} {n : ℕ} (hR : 0 < R) (hr : 0 < r) {w x : ℂ}
    (hd : r < ‖x-w‖) {f : ℂ → ℂ} (hw : ‖f w‖ ≤ A*r^(n+1)) (hx : ‖f x‖ ≤ A*r^(n+1)) :
    ‖reduce R f w x‖ ≤ (2*R*A/3)*r^n := by
  have hdiff : ‖f x - f w‖ ≤ 2*(A*r^(n+1)) := by linarith [norm_sub_le (f x) (f w)]
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    _ ≤ ‖x-w‖ * ‖reduce R f w x‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
    _ = R/3 * ‖f x - f w‖ := factor hR f w x
    _ ≤ R/3 * (2*(A*r^(n+1))) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem recursion {c z : ℂ} {R b : ℝ} (hR : 0 < R) (hz : ‖z-c‖ < R/8) (hb : 0 < b)
    (n : ℕ) (A B : ℝ) (hB : 0 < B) (hsmall : (4/5:ℝ)^n * B < b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall c R) →
      (∀ w ∈ closedBall c R, ‖f w‖ ≤ B) → b ≤ ‖f z‖ →
      ∃ s : Finset ℂ, s.card ≤ n ∧ ∀ w : ℂ, ‖w-c‖ < R/8 → ‖f w‖ ≤ A * r^n →
        ∃ p ∈ s, ‖w-p‖ ≤ r := by
  classical
  induction n generalizing A B with
  | zero =>
    rw [pow_zero, one_mul] at hsmall
    refine Eventually.of_forall fun _ f _ hfB hfb => False.elim ?_
    have hz' : z ∈ closedBall c R := mem_closedBall_iff_norm.mpr (by linarith)
    exact hsmall.not_ge (hfb.trans (hfB z hz'))
  | succ n ih =>
    rw [pow_succ, mul_assoc] at hsmall
    have hi := ih (2*R*A/3) (4/5 * B) (by positivity) hsmall
    have he : Tendsto (fun r : ℝ => A * r^(n+1)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (h0.pow (n+1)).const_mul A
    filter_upwards [hi, he.eventually (gt_mem_nhds (by positivity : 0 < b/4)),
      self_mem_nhdsWithin] with r hrec hcut hr
    intro f hf hfB hfb
    by_cases hit : ∃ w : ℂ, ‖w-c‖ < R/8 ∧ ‖f w‖ ≤ A * r^(n+1)
    · obtain ⟨w, hw, hfw⟩ := hit
      have hm := lower hR hz hw hfb (hfw.trans hcut.le)
      obtain ⟨s, hcard, hcov⟩ := hrec (reduce R f w) (analytic hR hw hf)
        (upper hR hB hw hf hfB) hm
      refine ⟨insert w s, (Finset.card_insert_le w s).trans (Nat.succ_le_succ hcard), ?_⟩
      intro x hx hfx
      rcases le_or_gt ‖x-w‖ r with hd | hd
      · exact ⟨w, Finset.mem_insert_self _ _, hd⟩
      obtain ⟨p, hps, hp⟩ := hcov x hx (smaller hR hr hd hfw hfx)
      exact ⟨p, Finset.mem_insert_of_mem hps, hp⟩
    · exact ⟨∅, by simp, fun x hx hfx => False.elim (hit ⟨x, hx, hfx⟩)⟩

theorem pack (c z : ℂ) (R B b : ℝ) (hR : 0 < R) (hz : ‖z-c‖ < R/8)
    (hB : 0 < B) (hb : 0 < b) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.closedBall c R) →
      (∀ w ∈ Metric.closedBall c R, ‖f w‖ ≤ B) → b ≤ ‖f z‖ →
      ∃ s : Finset ℂ, s.card ≤ n ∧ ∀ w : ℂ, ‖w-c‖ < R/8 → ‖f w‖ ≤ r^n →
        ∃ p ∈ s, ‖w-p‖ ≤ r := by
  have ht : Tendsto (fun n : ℕ => (4/5:ℝ)^n * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
        (by norm_num)).mul_const B
  obtain ⟨n, hn, hs⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hb))).exists
  refine ⟨n, hn, ?_⟩
  simpa only [one_mul] using recursion hR hz hb n 1 B hB hs

end Short173.Pack

namespace Short173.Reflect

open scoped ComplexConjugate
open Set Filter Topology

theorem ratio (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (c : ℂ) (hc : G c ≠ 0) (C : ℝ) (hb : ∀ z, ‖F z / G z‖ ≤ C) :
    ∃ b : ℂ, ∀ z, F z = b * G z := by
  let q (z : ℂ) := F z / G z
  have hp (z : ℂ) : ∀ᶠ y in 𝓝[≠] z, G y ≠ 0 := by
    by_contra! h
    have ha : AnalyticOnNhd ℂ G Set.univ := fun x _ => hG.analyticAt x
    exact hc (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ c))
  have hq {z} (hz : G z ≠ 0) : DifferentiableAt ℂ q z := (hF z).div (hG z) hz
  let U (z : ℂ) := limUnder (𝓝[≠] z) q
  have ht (z : ℂ) : Tendsto q (𝓝[≠] z) (𝓝 (U z)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    · exact (hp z).mono fun _ hy => hq hy
    · exact isBoundedUnder_of_eventually_le (a := C + ‖q z‖)
        (Eventually.of_forall fun y => (norm_sub_le _ _).trans (add_le_add_left (hb y) _))
  have he {z} (hz : G z ≠ 0) : U z = q z :=
    tendsto_nhds_unique (ht z) (continuousAt_iff_punctured_nhds.mp (hq hz).continuousAt)
  have hU : Differentiable ℂ U := by
    intro z
    apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hp z] with y hy
      apply (hq hy).congr_of_eventuallyEq
      filter_upwards [(hG y).continuousAt.eventually_ne hy] with w hw
      exact he hw
    · apply continuousAt_iff_punctured_nhds.mpr
      exact (ht z).congr' ((hp z).mono fun _ hy => (he hy).symm)
  have hbU : Bornology.IsBounded (Set.range U) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact le_of_tendsto' (ht z).norm hb
  obtain ⟨b,hb'⟩ := hU.exists_const_forall_eq_of_bounded hbU
  refine ⟨b, fun z => ?_⟩
  rw [← hb' z]
  apply tendsto_nhds_unique_of_eventuallyEq
    (continuousAt_iff_punctured_nhds.mp (hF z).continuousAt)
    ((ht z).mul (continuousAt_iff_punctured_nhds.mp (hG z).continuousAt))
  filter_upwards [hp z] with y hy
  exact (div_mul_cancel₀ _ hy).symm

theorem affine (F H : ℂ → ℂ) (c : ℂ) (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) (hfc : F c ≠ 0) (hz : H c = 0) (hd : deriv H c ≠ 0)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ε ≤ ‖z-c‖ → ‖F z / H z‖ ≤ C) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, (z-c)*F z = (a+b*(z-c))*H z := by
  let G := dslope H c
  have hG : Differentiable ℂ G :=
    fun z => ((hH.analyticAt z).dslope c).differentiableAt
  have hc : G c ≠ 0 := by simpa [G] using hd
  have fac (z : ℂ) : (z-c)*G z = H z := by
    simpa only [smul_eq_mul, hz, sub_zero] using sub_smul_dslope H c z
  let a := F c / G c
  have ha : a ≠ 0 := div_ne_zero hfc hc
  let M (z : ℂ) := F z - a*G z
  have hM : Differentiable ℂ M := hF.sub (hG.const_mul a)
  have hm : M c = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hc).symm
  let N := dslope M c
  have hN : Differentiable ℂ N :=
    fun z => ((hM.analyticAt z).dslope c).differentiableAt
  have fac' (z : ℂ) : (z-c)*N z = F z - a*G z := by
    simpa only [smul_eq_mul, hm, sub_zero] using sub_smul_dslope M c z
  have localBound : ∀ᶠ z in 𝓝 c, ‖N z / G z‖ < ‖N c / G c‖ + 1 :=
    ((hN c).continuousAt.div (hG c).continuousAt hc).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp localBound
  obtain ⟨C,hC⟩ := hb ε hε
  let B := max (‖N c / G c‖ + 1) (C + ‖a‖ / ε)
  have hbound (z : ℂ) : ‖N z / G z‖ ≤ B := by
    rcases lt_or_ge ‖z-c‖ ε with h | h
    · exact (hsmall (show dist z c < ε by rwa [dist_eq_norm])).le.trans (le_max_left _ _)
    by_cases hg : G z = 0
    · rw [hg, div_zero, norm_zero]
      exact le_trans (by positivity : 0 ≤ ‖N c / G c‖ + 1) (le_max_left _ _)
    have hne : z-c ≠ 0 := norm_pos_iff.mp (hε.trans_le h)
    have he : N z / G z = F z / H z - a / (z-c) := by
      rw [← fac]
      field_simp
      linear_combination fac' z
    rw [he]
    refine (norm_sub_le _ _).trans (le_trans ?_ (le_max_right _ _))
    rw [norm_div a]
    exact add_le_add (hC z h) (div_le_div_of_nonneg_left (norm_nonneg _) hε h)
  obtain ⟨b,he⟩ := ratio N G hN hG c hc B hbound
  refine ⟨a,b,ha,fun z => ?_⟩
  have hz' := fac' z
  rw [he z] at hz'
  rw [← fac]
  linear_combination -(z-c)*hz'

theorem identity (F G : ℂ → ℂ) (c : ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hfc : F c ≠ 0)
    (hp : ∀ᶠ z in 𝓝 c, conj (G (conj (G z / F z))) = z * conj (F (conj (G z / F z)))) :
    ∀ z : ℂ, F z ≠ 0 → conj (G (conj (G z / F z))) = z * conj (F (conj (G z / F z))) := by
  let Z := {z | F z = 0}
  have hfa : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  have hne : Zᶜ ∈ codiscreteWithin univ :=
    (hfa.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      (fun he => hfc (he (mem_univ c)))
  have hdisc : IsDiscrete Z := by simpa using isDiscrete_of_codiscreteWithin hne
  have hcl : IsClosed Z := isClosed_eq hF.continuous continuous_const
  have hcnt := hcl.isLindelof.countable_of_isDiscrete hdisc
  have hcon : IsPreconnected Zᶜ :=
    (hcnt.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).2
  let φ := fun z => G z / F z
  let F' := fun z : ℂ => conj (F (conj z))
  let G' := fun z : ℂ => conj (G (conj z))
  have hF' : Differentiable ℂ F' := fun z => differentiableAt_conj_conj_iff.mpr (hF (conj z))
  have hG' : Differentiable ℂ G' := fun z => differentiableAt_conj_conj_iff.mpr (hG (conj z))
  have hφ (z : ℂ) (hz : z ∈ Zᶜ) : AnalyticAt ℂ φ z :=
    (hG.analyticAt z).div (hF.analyticAt z) hz
  have hu : AnalyticOnNhd ℂ (fun z => G' (φ z)) Zᶜ :=
    fun z hz => (hG'.analyticAt (φ z)).comp (hφ z hz)
  have hv : AnalyticOnNhd ℂ (fun z => z * F' (φ z)) Zᶜ :=
    fun z hz => analyticAt_id.mul ((hF'.analyticAt (φ z)).comp (hφ z hz))
  exact fun _ hz => hu.eqOn_of_preconnected_of_eventuallyEq hv hcon (show c ∈ Zᶜ from hfc) hp hz

theorem bound (F G : ℂ → ℂ) (c : ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hfc : F c ≠ 0) (hgc : G c = conj c * F c)
    (hp : ∀ᶠ z in 𝓝 c, conj (G (conj (G z / F z))) = z * conj (F (conj (G z / F z)))) :
    let H := fun z => G z - conj c * F z
    deriv H c ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ε ≤ ‖z-c‖ → ‖F z / H z‖ ≤ C := by
  intro H
  let φ := fun z => G z / F z
  let F' := fun z : ℂ => conj (F (conj z))
  let G' := fun z : ℂ => conj (G (conj z))
  let ψ := fun z => G' z / F' z
  have hφc : φ c = conj c := by dsimp only [φ]; rw [hgc, mul_div_cancel_right₀ _ hfc]
  have hfc' : F' (φ c) ≠ 0 := by
    dsimp only [F']
    rw [hφc, Complex.conj_conj, map_ne_zero]
    exact hfc
  have hF' : Differentiable ℂ F' := fun z => differentiableAt_conj_conj_iff.mpr (hF (conj z))
  have hG' : Differentiable ℂ G' := fun z => differentiableAt_conj_conj_iff.mpr (hG (conj z))
  have hφ : DifferentiableAt ℂ φ c := (hG c).div (hF c) hfc
  have hψ : DifferentiableAt ℂ ψ (φ c) := (hG' _).div (hF' _) hfc'
  have hinv (z : ℂ) (hfz : F z ≠ 0) (hz : F' (φ z) ≠ 0) : ψ (φ z) = z :=
    (div_eq_iff hz).mpr (identity F G c hF hG hfc hp z hfz)
  have hnear : ∀ᶠ w in 𝓝 (φ c), F' w ≠ 0 := (hF' _).continuousAt.eventually_ne hfc'
  constructor
  · have he : id =ᶠ[𝓝 c] ψ ∘ φ := by
      filter_upwards [(hF c).continuousAt.eventually_ne hfc,
        hφ.continuousAt.tendsto.eventually hnear] with z hz hz'
      exact (hinv z hz hz').symm
    have hcomp := (hψ.hasDerivAt.comp c hφ.hasDerivAt).congr_of_eventuallyEq he
    have heq := hcomp.unique (hasDerivAt_id c)
    have hd : deriv φ c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      exact zero_ne_one heq
    have heH : H =ᶠ[𝓝 c] fun z => (φ z - conj c) * F z := by
      filter_upwards [(hF c).continuousAt.eventually_ne hfc] with z hz
      dsimp only [H, φ]
      rw [sub_mul, div_mul_cancel₀ _ hz]
    have hh := ((hφ.hasDerivAt.sub_const (conj c)).mul (hF c).hasDerivAt).congr_of_eventuallyEq heH
    rw [hh.deriv, hφc, sub_self, zero_mul, add_zero]
    exact mul_ne_zero hd hfc
  · intro ε hε
    have hball : ∀ᶠ w in 𝓝 (φ c), F' w ≠ 0 ∧ dist (ψ w) c < ε := by
      refine hnear.and ?_
      have h := hψ.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (ψ (φ c)) hε)
      rw [hinv c hfc hfc'] at h
      exact h
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hball
    refine ⟨δ⁻¹, ?_⟩
    intro z hz
    by_cases hfz : F z = 0
    · rw [hfz, zero_div, norm_zero]
      positivity
    have haway : δ ≤ ‖φ z - conj c‖ := by
      by_contra! h
      have hmem : φ z ∈ Metric.ball (φ c) δ := by
        rw [Metric.mem_ball, hφc, dist_eq_norm]
        exact h
      obtain ⟨hne, hl⟩ := hd hmem
      rw [hinv z hfz hne, dist_eq_norm] at hl
      exact hz.not_gt hl
    have he : φ z - conj c = H z / F z := by
      dsimp only [φ, H]
      rw [div_sub' hfz, mul_comm (F z)]
    rw [← inv_div, ← he, norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le haway) hδ).mpr haway

theorem unit_step (τ z : ℂ) : phi τ (z+1) = phi τ z + 1 := by
  unfold phi th
  rw [jacobiTheta₂_add_left, jacobiTheta₂'_add_left]
  ring

theorem period_step (τ z : ℂ) (hz : th τ z ≠ 0) :
    phi τ (z+τ) = phi τ z + conj τ := by
  unfold phi th
  unfold th at hz
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [jacobiTheta₂_add_left', jacobiTheta₂'_add_left', mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have he := Complex.sub_conj τ
  push_cast at he
  rw [show conj τ = τ - 2 * (τ.im : ℂ) * Complex.I by linear_combination -he]
  field_simp
  ring

theorem incompatible (τ c a b : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0)
    (hc : phi τ c = conj c)
    (he : ∀ z : ℂ, th τ z ≠ 0 → z-c = (a+b*(z-c))*(phi τ z-conj c)) : False := by
  have h1 := he (c+1) (by unfold th; rw [jacobiTheta₂_add_left]; exact hf)
  have h2 := he (c+1+1) (by unfold th; rw [jacobiTheta₂_add_left, jacobiTheta₂_add_left]; exact hf)
  rw [unit_step, hc] at h1
  rw [unit_step, unit_step, hc] at h2
  have hb : b = 0 := by linear_combination h1 - h2 / 2
  have ha : a = 1 := by rw [hb] at h1; linear_combination -h1
  have ht := he (c+τ) (by
    unfold th
    rw [jacobiTheta₂_add_left']
    exact mul_ne_zero (Complex.exp_ne_zero _) hf)
  rw [period_step τ c hf, hc, ha, hb] at ht
  have heq : τ = conj τ := by linear_combination ht
  have him := congrArg Complex.im heq
  rw [Complex.conj_im] at him
  linarith

theorem exclude (τ c : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0) (hc : phi τ c = conj c)
    (G : ℂ → ℂ) (hF : Differentiable ℂ (th τ)) (hG : Differentiable ℂ G)
    (hm : ∀ z : ℂ, th τ z ≠ 0 → G z = phi τ z * th τ z)
    (hp : ∀ᶠ z in 𝓝 c, refl τ z = 0) : False := by
  let F := th τ
  have hd (z : ℂ) (hz : F z ≠ 0) : G z / F z = phi τ z :=
    (div_eq_iff hz).mpr (hm z hz)
  have hgc : G c = conj c * F c := by rw [hm c hf, hc]
  have hnear : ∀ᶠ z in 𝓝 c, F z ≠ 0 := (hF c).continuousAt.eventually_ne hf
  have hcont : ContinuousAt (fun z => conj (G z / F z)) c := by
    have hdiv : ContinuousAt (fun z => G z / F z) c :=
      (hG c).continuousAt.div (hF c).continuousAt hf
    exact Complex.continuous_conj.continuousAt.comp hdiv
  have ht : Tendsto (fun z => conj (G z / F z)) (𝓝 c) (𝓝 c) := by
    have he := hcont.tendsto
    simpa only [hd c hf, hc, Complex.conj_conj] using he
  have hident : ∀ᶠ z in 𝓝 c, conj (G (conj (G z / F z))) = z * conj (F (conj (G z / F z))) := by
    filter_upwards [hnear, ht.eventually hnear, hp] with z hz hz' hr
    have he : conj (phi τ (conj (phi τ z))) = z := sub_eq_zero.mp hr
    rw [hm _ hz', map_mul, hd z hz, he]
  have hbound := bound F G c hF hG hf hgc hident
  let H := fun z => G z - conj c * F z
  have hH : Differentiable ℂ H := hG.sub (hF.const_mul _)
  obtain ⟨a,b,_,he⟩ := affine F H c hF hH hf (sub_eq_zero.mpr hgc) hbound.1 hbound.2
  apply incompatible τ c a b hτ hf hc
  intro z hz
  apply mul_right_cancel₀ hz
  have hh : H z = (phi τ z - conj c) * F z := by
    dsimp only [H, F]
    rw [hm z hz, sub_mul]
  rw [mul_assoc, ← hh]
  exact he z

theorem nonzero (τ c : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0) (hc : phi τ c = conj c) :
    ∀ ε : ℝ, 0 < ε → ∃ z : ℂ, ‖z-c‖ < ε ∧ refl τ z ≠ 0 := by
  intro ε hε
  by_contra! hp
  let G := fun z : ℂ => z * th τ z + (τ.im : ℂ)/(Real.pi : ℂ) * jacobiTheta₂' z τ
  have hF : Differentiable ℂ (th τ) := fun z => differentiableAt_jacobiTheta₂_fst z hτ
  have hD : Differentiable ℂ (fun z => jacobiTheta₂' z τ) := by
    have he : (fun z => jacobiTheta₂' z τ) = deriv (th τ) :=
      funext fun z => (hasDerivAt_jacobiTheta₂_fst z hτ).deriv.symm
    rw [he]
    exact hF.deriv
  have hG : Differentiable ℂ G := (differentiable_id.mul hF).add (hD.const_mul _)
  apply exclude τ c hτ hf hc G hF hG
  · intro z hz
    dsimp only [G, phi]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hz]
  · filter_upwards [Metric.ball_mem_nhds c hε] with z hz
    exact hp z (by rwa [Metric.mem_ball, dist_eq_norm] at hz)

end Short173.Reflect

namespace Short173.Local

open scoped ComplexConjugate
open Set Filter Topology Metric

theorem cylinder {τ c : ℂ} {P : ℂ → ℂ → Prop}
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 (τ,c), P p.1 p.2) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ σ in 𝓝 τ, ∀ z ∈ closedBall c R, P σ z := by
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨r, hr, hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hb
  exact ⟨r, hr, ha.mono fun _ hσ z hz => h hσ (hh hz)⟩

theorem jointTh (τ z : ℂ) (hτ : 0 < τ.im) :
    ContinuousAt (fun p : ℂ × ℂ => th p.1 p.2) (τ,z) :=
  (continuousAt_jacobiTheta₂ z hτ).comp (x := (τ,z)) (f := fun p : ℂ × ℂ => (p.2,p.1)) (continuous_snd.prodMk continuous_fst).continuousAt

theorem jointPhi (τ z : ℂ) (hτ : 0 < τ.im) (hf : th τ z ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => phi p.1 p.2) (τ,z) := by
  have hd : ContinuousAt (fun p : ℂ × ℂ => jacobiTheta₂' p.2 p.1) (τ,z) :=
    (continuousAt_jacobiTheta₂' z hτ).comp (x := (τ,z)) (f := fun p : ℂ × ℂ => (p.2,p.1)) (continuous_snd.prodMk continuous_fst).continuousAt
  exact continuous_snd.continuousAt.add <|
    (show ContinuousAt (fun p : ℂ × ℂ => (p.1.im : ℂ)/(Real.pi : ℂ)) (τ,z) by fun_prop).mul
      (hd.div (jointTh τ z hτ) hf)

theorem hol (τ z : ℂ) (hτ : 0 < τ.im) (hf : th τ z ≠ 0) :
    DifferentiableAt ℂ (phi τ) z := by
  have hF : Differentiable ℂ (th τ) := fun x => differentiableAt_jacobiTheta₂_fst x hτ
  have hD : Differentiable ℂ (fun x => jacobiTheta₂' x τ) := by
    have he : (fun x => jacobiTheta₂' x τ) = deriv (th τ) :=
      funext fun x => (hasDerivAt_jacobiTheta₂_fst x hτ).deriv.symm
    rw [he]
    exact hF.deriv
  exact differentiableAt_id.add (((hD z).div (hF z) hf).const_mul _)

theorem regular (τ c : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (τ,c), 0 < p.1.im ∧ th p.1 p.2 ≠ 0 :=
  (((Complex.continuous_im.comp continuous_fst).continuousAt (x := (τ,c))).eventually
    (lt_mem_nhds hτ)).and ((jointTh τ c hτ).eventually_ne hf)

theorem jointDeriv (τ c : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => deriv (phi p.1) p.2) (τ,c) := by
  obtain ⟨r,hr,hh⟩ := cylinder (P := fun σ z => 0 < σ.im ∧ th σ z ≠ 0) (regular τ c hτ hf)
  let U := ball c r
  have hU : IsOpen U := isOpen_ball
  have hc : c ∈ U := mem_ball_self hr
  have h0 (x : ℂ) (hx : x ∈ U) := hh.self_of_nhds x (ball_subset_closedBall hx)
  let F := fun p : ℂ × ℂ => phi p.1
  have hdiff : ∀ᶠ p : ℂ × ℂ in 𝓝 (τ,c), DifferentiableOn ℂ (F p) U := by
    filter_upwards [continuous_fst.continuousAt.tendsto (x := (τ,c)) |>.eventually hh] with p hp
    intro x hx
    have hm := hp x (ball_subset_closedBall hx)
    exact (hol _ _ hm.1 hm.2).differentiableWithinAt
  have hconv : TendstoLocallyUniformlyOn F (phi τ) (𝓝 (τ,c)) U := by
    apply hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro x hx
    have h1 := jointPhi τ x hτ (h0 x hx).2
    have h2 := (hol τ x hτ (h0 x hx).2).continuousAt
    have ht : Tendsto (fun p : (ℂ × ℂ) × ℂ => (p.1.1, p.2))
        (𝓝 (τ,c) ×ˢ 𝓝 x) (𝓝 (τ,x)) :=
      ((continuous_fst.continuousAt (x := (τ,c))).tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd
    exact ((h2.tendsto.comp tendsto_snd).prodMk_nhds (h1.tendsto.comp ht)).mono_right
      (nhds_le_uniformity _)
  have hφ : DifferentiableOn ℂ (phi τ) U := hdiff.self_of_nhds
  have hd : ContinuousAt (deriv (phi τ)) c :=
    ((hφ.analyticAt (hU.mem_nhds hc)).deriv).continuousAt
  have hg : Tendsto Prod.snd (𝓝 (τ,c)) (𝓝[U] c) := by
    rw [hU.nhdsWithin_eq hc]
    exact continuous_snd.continuousAt
  exact (hconv.deriv hdiff hU).tendsto_comp hd.continuousWithinAt hc hg

theorem variation (σ c d : ℂ) (r : ℝ)
    (h : ∀ x ∈ closedBall c r, 0 < σ.im ∧ th σ x ≠ 0 ∧ ‖deriv (phi σ) x - d‖ ≤ 1/2)
    (z w : ℂ) (hz : z ∈ closedBall c r) (hw : w ∈ closedBall c r) :
    ‖phi σ z - phi σ w - d*(z-w)‖ ≤ (1/2) * ‖z-w‖ := by
  have hd (x : ℂ) (hx : x ∈ closedBall c r) :
      HasDerivWithinAt (fun y => phi σ y - d*y) (deriv (phi σ) x - d) (closedBall c r) x := by
    have hp := hol σ x (h x hx).1 (h x hx).2.1
    exact (hp.hasDerivAt.sub (hasDerivAt_const_mul d)).hasDerivWithinAt
  have he := (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun x hx => (h x hx).2.2) hw hz
  rw [show phi σ z - phi σ w - d*(z-w) = phi σ z - d*z - (phi σ w - d*w) by ring]
  exact he

theorem lip (σ c d : ℂ) (r : ℝ)
    (h : ∀ x ∈ closedBall c r, 0 < σ.im ∧ th σ x ≠ 0 ∧ ‖deriv (phi σ) x - d‖ ≤ 1/2)
    (z w : ℂ) (hz : z ∈ closedBall c r) (hw : w ∈ closedBall c r) :
    ‖phi σ z - phi σ w‖ ≤ (‖d‖+1) * ‖z-w‖ := by
  have he := norm_sub_le_norm_sub_add_norm_sub (phi σ z - phi σ w) (d*(z-w)) 0
  rw [sub_zero, sub_zero, norm_mul d] at he
  linarith [variation σ c d r h z w hz hw, norm_nonneg (z-w)]

theorem separate (d a z w v u : ℂ) (ha : 1 ≤ ‖d-a‖)
    (he : conj (z-w) = a*(z-w)) (hv : ‖v-u-d*(z-w)‖ ≤ (1/2)*‖z-w‖) :
    ‖z-w‖ ≤ 2*(‖v-conj z‖+‖u-conj w‖) := by
  have hs : ‖z-w‖ ≤ ‖(d-a)*(z-w)‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) ha
  have hh : (d-a)*(z-w) = ((v-conj z) - (u-conj w)) - (v-u-d*(z-w)) := by
    rw [sub_mul, ← he, map_sub]
    ring
  rw [hh] at hs
  have ht := hs.trans (norm_sub_le _ _)
  linarith only [ht, norm_sub_le (v-conj z) (u-conj w), hv]

theorem directions (σ c d : ℂ) (r R : ℝ) (hsub : closedBall c R ⊆ closedBall c r)
    (h : ∀ x ∈ closedBall c r, 0 < σ.im ∧ th σ x ≠ 0 ∧ ‖deriv (phi σ) x - d‖ ≤ 1/2) :
    (∀ z ∈ closedBall c R, ∀ w ∈ closedBall c R, z.re=w.re →
      ‖z-w‖ ≤ 2*(‖phi σ z-conj z‖+‖phi σ w-conj w‖)) ∨
    (∀ z ∈ closedBall c R, ∀ w ∈ closedBall c R, z.im=w.im →
      ‖z-w‖ ≤ 2*(‖phi σ z-conj z‖+‖phi σ w-conj w‖)) := by
  by_cases hd : 1 ≤ ‖d-(-1)‖
  · left
    intro z hz w hw he
    apply separate d (-1) _ _ _ _ hd _ (variation σ c d r h z w (hsub hz) (hsub hw))
    rw [neg_one_mul]
    apply Complex.ext <;> simp [he]
    ring
  · have h1 : 1 ≤ ‖d-1‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) d (-1)
      rw [norm_sub_rev 1 d, show (1 : ℂ) - (-1) = 2 by norm_num] at hh
      norm_num at hh hd
      linarith
    right
    intro z hz w hw he
    apply separate d 1 _ _ _ _ h1 _ (variation σ c d r h z w (hsub hz) (hsub hw))
    rw [one_mul]
    apply Complex.ext <;> simp [he]

theorem jointRefl (τ z : ℂ) (hτ : 0 < τ.im) (hf : th τ z ≠ 0)
    (hg : th τ (conj (phi τ z)) ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => refl p.1 p.2) (τ,z) := by
  let a := fun p : ℂ × ℂ => (p.1, conj (phi p.1 p.2))
  have ha : ContinuousAt a (τ,z) :=
    continuous_fst.continuousAt.prodMk
      (Complex.continuous_conj.continuousAt.comp (jointPhi τ z hτ hf))
  have hb := (jointPhi τ (conj (phi τ z)) hτ hg).comp (x := (τ,z)) (f := a) ha
  exact (Complex.continuous_conj.continuousAt.comp hb).sub continuous_snd.continuousAt

theorem holRefl (τ z : ℂ) (hτ : 0 < τ.im) (hf : th τ z ≠ 0)
    (hg : th τ (conj (phi τ z)) ≠ 0) : DifferentiableAt ℂ (refl τ) z := by
  have hh : DifferentiableAt ℂ (conj ∘ phi τ ∘ conj) (phi τ z) :=
    differentiableAt_conj_conj_iff.mpr (hol τ _ hτ hg)
  exact (hh.comp z (hol τ z hτ hf)).sub differentiableAt_id

theorem reflBound (σ c d : ℂ) (r : ℝ)
    (h : ∀ x ∈ closedBall c r, 0 < σ.im ∧ th σ x ≠ 0 ∧ ‖deriv (phi σ) x - d‖ ≤ 1/2)
    (z : ℂ) (hz : z ∈ closedBall c r) (hw : conj (phi σ z) ∈ closedBall c r) :
    ‖refl σ z‖ ≤ (‖d‖+2) * ‖phi σ z-conj z‖ := by
  have hi := lip σ c d r h _ _ hw hz
  have he : ‖conj (phi σ z) - z‖ = ‖phi σ z - conj z‖ := by
    rw [← Complex.norm_conj (phi σ z - conj z), map_sub, Complex.conj_conj]
  rw [he] at hi
  rw [refl, ← Complex.norm_conj, map_sub, Complex.conj_conj]
  have hs := norm_sub_le_norm_sub_add_norm_sub (phi σ (conj (phi σ z))) (phi σ z) (conj z)
  linarith only [hi, hs]

theorem pullin (τ c : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0) (he : phi τ c = conj c)
    (r : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ σ in 𝓝 τ, ∀ z ∈ closedBall c R,
      z ∈ closedBall c r ∧ conj (phi σ z) ∈ closedBall c r ∧ ‖refl σ z‖ ≤ 1 := by
  have h0 : conj (phi τ c) = c := by rw [he, Complex.conj_conj]
  have h1 : Tendsto (fun p : ℂ × ℂ => conj (phi p.1 p.2)) (𝓝 (τ,c)) (𝓝 c) := by
    have h := Complex.continuous_conj.continuousAt.comp (jointPhi τ c hτ hf)
    simpa only [Function.comp_def, h0] using h.tendsto
  have h2 := jointRefl τ c hτ hf (by rwa [h0])
  have h3 : ‖refl τ c‖ < 1 := by
    rw [refl, h0, h0, sub_self, norm_zero]
    norm_num
  apply cylinder (P := fun σ z =>
    z ∈ closedBall c r ∧ conj (phi σ z) ∈ closedBall c r ∧ ‖refl σ z‖ ≤ 1)
  exact ((continuous_snd.continuousAt (x := (τ,c))).tendsto.eventually
    (closedBall_mem_nhds _ hr)).and <|
    (h1.eventually (closedBall_mem_nhds _ hr)).and <|
    (h2.norm.eventually (gt_mem_nhds h3)).mono fun _ hh => le_of_lt hh

theorem data (τ c : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0) (he : phi τ c = conj c) :
    ∃ R B : ℝ, 0<R ∧ 0<B ∧
    (∀ z ∈ Metric.closedBall c R, ContinuousAt (fun p : ℂ × ℂ => refl p.1 p.2) (τ,z)) ∧
    ∀ᶠ σ in 𝓝 τ, DifferentiableOn ℂ (refl σ) (Metric.closedBall c R) ∧
    (∀ z ∈ Metric.closedBall c R, ‖refl σ z‖ ≤ B ∧ ‖refl σ z‖ ≤ B*‖phi σ z-conj z‖) ∧
    ((∀ z ∈ Metric.closedBall c R, ∀ w ∈ Metric.closedBall c R, z.re=w.re →
      ‖z-w‖ ≤ 2*(‖phi σ z-conj z‖+‖phi σ w-conj w‖)) ∨
     (∀ z ∈ Metric.closedBall c R, ∀ w ∈ Metric.closedBall c R, z.im=w.im →
      ‖z-w‖ ≤ 2*(‖phi σ z-conj z‖+‖phi σ w-conj w‖))) := by
  let d := deriv (phi τ) c
  have hd : ∀ᶠ p : ℂ × ℂ in 𝓝 (τ,c),
      0 < p.1.im ∧ th p.1 p.2 ≠ 0 ∧ ‖deriv (phi p.1) p.2 - d‖ ≤ 1/2 := by
    filter_upwards [regular τ c hτ hf, (jointDeriv τ c hτ hf).tendsto.eventually
      (closedBall_mem_nhds d (by norm_num : (0 : ℝ) < 1/2))] with p hp hpd
    exact ⟨hp.1, hp.2, by simpa only [mem_closedBall, dist_eq_norm] using hpd⟩
  obtain ⟨r,hr,hh⟩ := cylinder
    (P := fun σ x => 0 < σ.im ∧ th σ x ≠ 0 ∧ ‖deriv (phi σ) x - d‖ ≤ 1/2) hd
  obtain ⟨R,hR,hp⟩ := pullin τ c hτ hf he r hr
  have hsub : closedBall c R ⊆ closedBall c r := fun z hz => (hp.self_of_nhds z hz).1
  refine ⟨R, ‖d‖+2, hR, by positivity, ?_, ?_⟩
  · intro z hz
    exact jointRefl τ z hτ (hh.self_of_nhds z (hsub hz)).2.1
      (hh.self_of_nhds _ (hp.self_of_nhds z hz).2.1).2.1
  filter_upwards [hh, hp] with σ hσ hs
  refine ⟨?_, ?_, directions σ c d r R hsub hσ⟩
  · intro z hz
    have h := hσ _ (hsub hz)
    exact (holRefl σ z h.1 h.2.1 (hσ _ (hs z hz).2.1).2.1).differentiableWithinAt
  · intro z hz
    exact ⟨(hs z hz).2.2.trans (by linarith [norm_nonneg d]),
      reflBound σ c d r hσ z (hsub hz) (hs z hz).2.1⟩

end Short173.Local

namespace Short173.Strip
open MeasureTheory

theorem window (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (h r : ℝ)
    (hh : 0 < h) (hr : 0 < r) (s : Finset ℂ) (dir : ℂ → ℝ)
    (hcover : ∀ x y : ℝ, (x,y) ∈ E → ∃ p ∈ s, |x-dir p| ≤ r)
    (hslice : ∀ x y z : ℝ, (x,y) ∈ E → (x,z) ∈ E → |y-z| ≤ 4*h) :
    volume.real E ≤ (s.card:ℝ)*16*h*r := by
  let U := ⋃ p ∈ s, Set.Icc (dir p-r) (dir p+r)
  have hU : MeasurableSet U := s.measurableSet_biUnion fun _ _ => measurableSet_Icc
  have harea : volume U ≤ (s.card : ENNReal) * ENNReal.ofReal (2*r) := by
    refine (measure_biUnion_finset_le (μ := volume) s
      (fun p => Set.Icc (dir p-r) (dir p+r))).trans ?_
    have hw (p : ℂ) : volume (Set.Icc (dir p-r) (dir p+r)) = ENNReal.ofReal (2*r) := by
      rw [Real.volume_Icc]
      congr 1
      ring
    simp only [hw, Finset.sum_const, nsmul_eq_mul, le_refl]
  have hsec (x : ℝ) : volume (Prod.mk x ⁻¹' E) ≤
      U.indicator (fun _ => ENNReal.ofReal (8*h)) x := by
    rcases (Prod.mk x ⁻¹' E).eq_empty_or_nonempty with he|⟨y,hy⟩
    · rw [he, measure_empty]
      exact bot_le
    obtain ⟨p, hp, hpx⟩ := hcover x y hy
    obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp hpx
    have hxu : x ∈ U := Set.mem_iUnion₂.mpr ⟨p, hp, by
      exact ⟨by linarith, by linarith⟩⟩
    have hsub : Prod.mk x ⁻¹' E ⊆ Set.Icc (y - 4*h) (y + 4*h) := by
      intro z hz
      obtain ⟨hyz, hzy⟩ := abs_sub_le_iff.mp (hslice x y z hy hz)
      exact ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem hxu]
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_Icc]
    congr 1
    ring
  have htotal : volume E ≤ ENNReal.ofReal ((s.card:ℝ)*16*h*r) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hE]
    refine (lintegral_mono hsec).trans ?_
    rw [lintegral_indicator_const hU]
    refine (mul_le_mul_right harea (ENNReal.ofReal (8*h))).trans_eq ?_
    rw [show (s.card:ℝ)*16*h*r = 8*h*((s.card:ℝ)*(2*r)) by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 8*h),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (s.card : ℝ)),
      ENNReal.ofReal_natCast]
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (s.card:ℝ)*16*h*r)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal

theorem axis (E : Set ℂ) (hE : MeasurableSet E) (h r : ℝ) (hh : 0 < h) (hr : 0 < r)
    (s : Finset ℂ) (hcover : ∀ z ∈ E, ∃ p ∈ s, ‖z-p‖ ≤ r)
    (e : ℝ × ℝ → ℂ) (he : MeasurePreserving e volume volume)
    (X Y : ℂ → ℝ) (hX : ∀ z w, |X z - X w| ≤ ‖z-w‖) (hY : ∀ z w, |Y z - Y w| ≤ ‖z-w‖)
    (hex : ∀ x y, X (e (x,y)) = x) (hey : ∀ x y, Y (e (x,y)) = y)
    (hslice : ∀ z ∈ E, ∀ w ∈ E, X z = X w → ‖z-w‖ ≤ 4*h) :
    volume.real E ≤ (s.card:ℝ)*16*h*r := by
  rw [← he.measureReal_preimage hE.nullMeasurableSet]
  apply window _ (he.measurable hE) h r hh hr s X
  · intro x y hy
    obtain ⟨p, hp, hpz⟩ := hcover (e (x,y)) hy
    refine ⟨p, hp, ?_⟩
    simpa only [hex] using (hX (e (x,y)) p).trans hpz
  · intro x y z hy hz
    have hd := hslice (e (x,y)) hy (e (x,z)) hz ((hex x y).trans (hex x z).symm)
    simpa only [hey] using (hY (e (x,y)) (e (x,z))).trans hd

theorem band (E : Set ℂ) (hE : MeasurableSet E) (h r : ℝ) (hh : 0 < h) (hr : 0 < r)
    (s : Finset ℂ) (hcover : ∀ z ∈ E, ∃ p ∈ s, ‖z-p‖ ≤ r)
    (hslice : (∀ z ∈ E, ∀ w ∈ E, z.re=w.re → ‖z-w‖ ≤ 4*h) ∨
              (∀ z ∈ E, ∀ w ∈ E, z.im=w.im → ‖z-w‖ ≤ 4*h)) :
    volume.real E ≤ (s.card:ℝ)*16*h*r := by
  have hRe (z w : ℂ) : |z.re - w.re| ≤ ‖z-w‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hIm (z w : ℂ) : |z.im - w.im| ≤ ‖z-w‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have he := Complex.volume_preserving_equiv_real_prod.symm
  rcases hslice with hx|hy
  · exact axis E hE h r hh hr s hcover _ he Complex.re Complex.im hRe hIm
      (fun _ _ => rfl) (fun _ _ => rfl) hx
  · have swap : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume := Measure.measurePreserving_swap
    exact axis E hE h r hh hr s hcover _ (he.comp swap) Complex.im Complex.re hIm hRe
      (fun _ _ => rfl) (fun _ _ => rfl) hy

end Short173.Strip

namespace Short173.Section
open Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate

theorem region (M m : ℝ) (τ c : ℂ) (hτ : 0 < τ.im) (hf : th τ c ≠ 0)
    (he : phi τ c = conj c) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ (τ,c) ∈ U ∧ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ σ ∈ shapes M,
        volume.real {z | z ∈ good σ m h ∧ (σ,z) ∈ U} ≤ C*h^(1+δ) := by
  obtain ⟨R,B,hR,hB,hcont,hdata⟩ := Local.data τ c hτ hf he
  obtain ⟨z,hz,hf'⟩ := Reflect.nonzero τ c hτ hf he (R/8) (by positivity)
  have hz' : z ∈ Metric.closedBall c R := by rw [Metric.mem_closedBall,dist_eq_norm]; linarith
  let b := ‖refl τ z‖/2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr hf')
  have hcont' : ContinuousAt (fun σ => ‖refl σ z‖) τ := by
    have hc : ContinuousAt (fun σ : ℂ => (σ,z)) τ := by fun_prop
    exact ((hcont z hz').comp (f := fun σ : ℂ => (σ,z)) hc).norm
  have hev : ∀ᶠ σ in 𝓝 τ, b < ‖refl σ z‖ :=
    hcont'.tendsto.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hf'))
  obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp (hev.and hdata)
  obtain ⟨n,hn,hpack⟩ := Pack.pack c z R B b hR hz hB hb
  let d := (n:ℝ)⁻¹
  have hd : 0 < d := by unfold d; positivity
  let U := V ×ˢ Metric.ball c (R/8)
  have hu : IsOpen U := ho.prod Metric.isOpen_ball
  refine ⟨U,hu,⟨hm,Metric.mem_ball_self (by positivity)⟩,(n:ℝ)*16*B^d,d,by positivity,hd,?_⟩
  have ht : Tendsto (fun h : ℝ => (B*h)^d) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht' : Tendsto (fun h : ℝ => B*h) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
            (show Tendsto (fun h => B*h) (𝓝 (0:ℝ)) (𝓝 (B*0)) from
              (show Continuous (fun h => B*h) by fun_prop).tendsto 0))
      simpa only [Real.zero_rpow hd.ne'] using ht'.rpow_const (Or.inr hd.le)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Real.rpow_pos_of_pos (mul_pos hB (mem_Ioi.mp hh)) _
  filter_upwards [ht.eventually hpack,self_mem_nhdsWithin] with h hp hh
  have hh' : 0 < h := hh
  intro σ hσ
  have hσ' : 0 < σ.im := by linarith [hσ.1]
  let E := {w | w ∈ good σ m h ∧ (σ,w) ∈ U}
  have hme : MeasurableSet E :=
    (Mean.measGood σ hσ' m h).inter (hu.measurableSet.preimage
      (measurable_const.prodMk measurable_id))
  by_cases hv : σ ∈ V
  · obtain ⟨hlo,hder,hbound,hdir⟩ := hV hv
    obtain ⟨s,hcard,hcov⟩ := hp (refl σ) hder (fun w hw => (hbound w hw).1) hlo.le
    have hr : 0 < (B*h)^d := Real.rpow_pos_of_pos (mul_pos hB hh') _
    have hw (w : ℂ) (hw : w ∈ E) : ‖w-c‖ < R/8 := by
      rw [← dist_eq_norm]
      exact hw.2.2
    have hw' (w : ℂ) (ha : w ∈ E) : w ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hw w ha]
    have hcover : ∀ w ∈ E, ∃ p ∈ s, ‖w-p‖ ≤ (B*h)^d := by
      intro w ha
      apply hcov w (hw w ha)
      rw [Real.rpow_inv_natCast_pow (mul_pos hB hh').le hn.ne']
      exact (hbound w (hw' w ha)).2.trans (mul_le_mul_of_nonneg_left ha.1.2.2 hB.le)
    refine (Strip.band E hme h ((B*h)^d) hh' hr s hcover ?_).trans ?_
    · rcases hdir with hd'|hd'
      · left
        intro w ha x hx he'
        exact (hd' w (hw' w ha) x (hw' x hx) he').trans (by linarith [ha.1.2.2,hx.1.2.2])
      · right
        intro w ha x hx he'
        exact (hd' w (hw' w ha) x (hw' x hx) he').trans (by linarith [ha.1.2.2,hx.1.2.2])
    · change (s.card:ℝ)*16*h*(B*h)^d ≤ _
      rw [Real.mul_rpow hB.le hh'.le, Real.rpow_add hh', Real.rpow_one]
      have ht' : (s.card:ℝ) ≤ n := by exact_mod_cast hcard
      calc
        _ ≤ (n:ℝ)*16*h*(B^d*h^d) := by gcongr
        _ = _ := by ring
  · have hn' : E = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hw => hv hw.2.1
    change volume.real E ≤ _
    rw [hn', measureReal_empty]
    positivity
end Short173.Section

namespace Short173.Global
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section

theorem compactShapes (M : ℝ) : IsCompact (shapes M) := by
  have hc : IsClosed (shapes M) :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re.abs continuous_const))
  refine (isCompact_closedBall (0:ℂ) (1+M)).of_isClosed_subset hc ?_
  intro τ ht
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im τ).trans
  rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ τ.im)]
  linarith [ht.2.1, ht.2.2]

theorem boxSubset {M : ℝ} {τ : ℂ} (ht : τ ∈ shapes M) :
    box τ ⊆ Metric.closedBall (0:ℂ) (1+M) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hi : |z.im| ≤ τ.im/2 := abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2⟩
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_nonneg hz.1.1]
  linarith [hz.1.2, ht.1, ht.2.1]

theorem swapCont (f : ℂ → ℂ → ℂ) (τ z : ℂ)
    (hf : ContinuousAt (fun p : ℂ × ℂ => f p.1 p.2) (z,τ)) :
    ContinuousAt (fun p : ℂ × ℂ => f p.2 p.1) (τ,z) := by
  have hs : ContinuousAt Prod.swap (τ,z) := continuous_swap.continuousAt
  have hh : ContinuousAt ((fun p : ℂ × ℂ => f p.1 p.2) ∘ Prod.swap) (τ,z) :=
    ContinuousAt.comp (f := Prod.swap) (x := (τ,z)) hf hs
  exact hh

theorem uJoint (τ z : ℂ) (ht : 0 < τ.im) :
    ContinuousAt (fun p : ℂ × ℂ => u p.1 p.2) (τ,z) := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => th p.1 p.2) (τ,z) :=
    swapCont jacobiTheta₂ τ z (continuousAt_jacobiTheta₂ z ht)
  have h1 : ContinuousAt (fun p : ℂ × ℂ => p.1.im) (τ,z) :=
    (Complex.continuous_im.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun p : ℂ × ℂ => p.2.im) (τ,z) :=
    (Complex.continuous_im.comp continuous_snd).continuousAt
  exact hc.norm.mul (((continuousAt_const.mul (h2.pow 2)).div h1 ht.ne').rexp)

theorem gapJoint (τ z : ℂ) (ht : 0 < τ.im) (hz : th τ z ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => ‖phi p.1 p.2 - conj p.2‖) (τ,z) := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => th p.1 p.2) (τ,z) :=
    swapCont jacobiTheta₂ τ z (continuousAt_jacobiTheta₂ z ht)
  have hd : ContinuousAt (fun p : ℂ × ℂ => jacobiTheta₂' p.2 p.1) (τ,z) :=
    swapCont jacobiTheta₂' τ z (continuousAt_jacobiTheta₂' z ht)
  have h1 : Continuous (fun p : ℂ × ℂ => (p.1.im : ℂ) / (Real.pi:ℂ)) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_fst)).div_const _
  have hp : ContinuousAt (fun p : ℂ × ℂ => phi p.1 p.2) (τ,z) :=
    continuous_snd.continuousAt.add (h1.continuousAt.mul (hd.div hc hz))
  exact (hp.sub (Complex.continuous_conj.comp continuous_snd).continuousAt).norm

def small (M m : ℝ) (U : Set (ℂ × ℂ)) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ ∈ shapes M,
    volume.real {z | z ∈ good τ m h ∧ (τ,z) ∈ U} ≤ C*h^(1+δ)

theorem emptyBound {M m : ℝ} {U : Set (ℂ × ℂ)}
    (hempty : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ z : ℂ, z ∈ good τ m h → (τ,z) ∉ U) :
    small M m U := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  filter_upwards [hempty, self_mem_nhdsWithin] with h hh hpos
  intro τ _
  have he : {z | z ∈ good τ m h ∧ (τ,z) ∈ U} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz => hh τ z hz.1 hz.2
  rw [he, measureReal_empty]
  have : 0 < h := hpos
  positivity

theorem mono {M m : ℝ} {U V : Set (ℂ × ℂ)} (hUV : U ⊆ V) (hv : small M m V) :
    small M m U := by
  obtain ⟨C,δ,hC,hδ,hh⟩ := hv
  refine ⟨C,δ,hC,hδ,?_⟩
  filter_upwards [hh] with h hh
  intro τ ht
  apply le_trans _ (hh τ ht)
  exact measureReal_mono (fun _ hz => ⟨hz.1,hUV hz.2⟩)
    (measure_ne_top_of_subset (fun _ hz => boxSubset ht hz.1.1)
      (isCompact_closedBall _ _).measure_lt_top.ne)

theorem unionBound {M m : ℝ} {U V : Set (ℂ × ℂ)} (hu : small M m U) (hv : small M m V) :
    small M m (U ∪ V) := by
  obtain ⟨A,α,hA,hα,ha⟩ := hu
  obtain ⟨B,β,hB,hβ,hb⟩ := hv
  refine ⟨A+B, min α β, by positivity, by positivity, ?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with h hu hv hp hl
  intro τ ht
  have hpos : 0 < h := hp
  have hle : h ≤ 1 := le_of_lt hl
  have he : {z | z ∈ good τ m h ∧ (τ,z) ∈ U ∪ V} =
      {z | z ∈ good τ m h ∧ (τ,z) ∈ U} ∪ {z | z ∈ good τ m h ∧ (τ,z) ∈ V} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, and_or_left]
  rw [he, add_mul]
  apply le_trans (measureReal_union_le _ _)
  exact add_le_add ((hu τ ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hpos hle (add_le_add le_rfl (min_le_left _ _))) hA.le))
    ((hv τ ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hpos hle (add_le_add le_rfl (min_le_right _ _))) hB.le))

theorem cover (M m : ℝ) (_hM : 1 ≤ M) (hm : 0 < m)
    (hloc : ∀ τ c : ℂ, 0 < τ.im → th τ c ≠ 0 → phi τ c = conj c →
      ∃ U : Set (ℂ × ℂ), IsOpen U ∧ (τ,c) ∈ U ∧
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ σ ∈ shapes M,
        volume.real {z | z ∈ good σ m h ∧ (σ,z) ∈ U} ≤ C*h^(1+δ)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ ∈ shapes M,
      volume.real (good τ m h) ≤ C*h^(1+δ) := by
  let S := shapes M ×ˢ Metric.closedBall (0:ℂ) (1+M)
  have hc : IsCompact S := (compactShapes M).prod (isCompact_closedBall _ _)
  have hv : small M m S := by
    refine hc.induction_on (p := small M m)
      (emptyBound (Eventually.of_forall fun _ _ _ _ => Set.notMem_empty _))
      (fun _ _ hst ht => mono hst ht) (fun _ _ hs ht => unionBound hs ht) ?_
    rintro ⟨τ,c⟩ hp
    have ht : τ ∈ shapes M := hp.1
    have ht' : 0 < τ.im := by linarith [ht.1]
    by_cases ha : u τ c < m
    · let A := {p : ℂ × ℂ | u p.1 p.2 < m}
      have hA : A ∈ 𝓝 (τ,c) := (uJoint τ c ht') (Iio_mem_nhds ha)
      refine ⟨A,mem_nhdsWithin_of_mem_nhds hA,emptyBound ?_⟩
      exact Eventually.of_forall fun _ _ _ hz hbad => not_lt_of_ge hz.2.1 hbad
    have hn : th τ c ≠ 0 := by
      intro h
      exact ha (by simpa [u,h] using hm)
    by_cases he : phi τ c = conj c
    · obtain ⟨U,ho,hu,hU⟩ := hloc τ c ht' hn he
      exact ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu),hU⟩
    let r := ‖phi τ c - conj c‖ / 2
    have hpos : 0 < ‖phi τ c - conj c‖ := norm_sub_pos_iff.mpr he
    have hr : 0 < r := half_pos hpos
    let A := {p : ℂ × ℂ | r < ‖phi p.1 p.2 - conj p.2‖}
    have hA : A ∈ 𝓝 (τ,c) := (gapJoint τ c ht' hn) (Ioi_mem_nhds (half_lt_self hpos))
    refine ⟨A,mem_nhdsWithin_of_mem_nhds hA,emptyBound ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with h hh
    intro σ z hz hbad
    exact not_lt_of_ge (hz.2.2.trans (le_of_lt hh)) hbad
  obtain ⟨C,δ,hC,hδ,hh⟩ := hv
  refine ⟨C,δ,hC,hδ,?_⟩
  filter_upwards [hh] with h hh
  intro τ ht
  have eq : good τ m h = {z | z ∈ good τ m h ∧ (τ,z) ∈ S} :=
    Set.ext fun z => ⟨fun hz => ⟨hz, ht, boxSubset ht hz.1⟩, fun hz => hz.1⟩
  rw [eq]
  exact hh τ ht

end
end Short173.Global

namespace Short173.Ending
open MeasureTheory Filter Topology

theorem compact (τ : ℂ) : IsCompact (box τ) := by
  have hs : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-τ.im/2) (τ.im/2)) :=
    isCompact_Icc.prod isCompact_Icc
  exact Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage hs

theorem nonneg (τ z : ℂ) : 0 ≤ u τ z := by unfold u; positivity

theorem integrability {τ : ℂ} (hτ : 0 < τ.im) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (fun z => u τ z ^ β) (box τ) := by
  have hth : Continuous (th τ) := continuous_iff_continuousAt.mpr
    (fun z => (differentiableAt_jacobiTheta₂_fst z hτ).continuousAt)
  have hu : Continuous (u τ) := by
    unfold u
    exact hth.norm.mul (by fun_prop)
  exact (hu.rpow_const (fun _ => Or.inr hβ)).continuousOn.integrableOn_compact (compact τ)

theorem cs (E : Set ℂ) (hE : volume E ≠ ⊤) (f : ℂ → ℝ) (hf : IntegrableOn f E)
    (h2 : IntegrableOn (fun z => f z ^ 2) E) :
    (∫ z in E, f z)^2 ≤ volume.real E * ∫ z in E, f z ^ 2 := by
  by_cases h0 : volume E = 0
  · rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
    simp
  let x := volume.real E
  let y := ∫ z in E, f z
  have hx : 0 < x := ENNReal.toReal_pos h0 hE
  have hi := Integrable.const_mul h2 (x^2)
  have hj := Integrable.const_mul hf (2*x*y)
  have hk : IntegrableOn (fun _ : ℂ => y^2) E := integrableOn_const hE
  have hn : 0 ≤ ∫ z in E, x^2 * f z ^ 2 - (2*x*y)*f z + y^2 := by
    apply integral_nonneg
    intro z
    change 0 ≤ x^2 * f z ^ 2 - (2*x*y)*f z + y^2
    nlinarith [sq_nonneg (x * f z - y)]
  have hij : IntegrableOn (fun z => x^2 * f z ^ 2 - (2*x*y)*f z) E := hi.sub hj
  rw [integral_add hij hk, integral_sub hi hj, integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hn
  apply (mul_le_mul_iff_right₀ hx).mp
  dsimp only [x, y] at *
  linarith

theorem ratio {τ : ℂ} (hτ : 1/2 ≤ τ.im) {β : ℝ} (hβ : 2 ≤ β)
    (E : Set ℂ) (hE : E ⊆ box τ) (hf : mom τ β ≤ 2 * ∫ z in E, u τ z ^ β) :
    (mom τ β / τ.im)^2 / (mom τ (2*β) / τ.im) ≤ 8 * volume.real E := by
  have ht : 0 < τ.im := by linarith
  have hb : 0 < β := by linarith
  have hefin : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE) (compact τ).measure_lt_top).ne
  have hv : 0 ≤ volume.real E := measureReal_nonneg
  have hpos (a : ℝ) : 0 ≤ mom τ a :=
    integral_nonneg (fun z => Real.rpow_nonneg (nonneg τ z) _)
  have hi := integrability ht hb.le
  have hs : (fun z => (u τ z ^ β)^2) = (fun z => u τ z ^ (2*β)) := by
    funext z
    rw [mul_comm (2:ℝ), Real.rpow_mul (nonneg τ z), Real.rpow_two]
  have hj : IntegrableOn (fun z => (u τ z ^ β)^2) (box τ) := by
    rw [hs]
    exact integrability ht (by positivity)
  have hCS := cs E hefin _ (hi.mono_set hE) (hj.mono_set hE)
  have hm : (∫ z in E, (u τ z ^ β)^2) ≤ mom τ (2*β) := by
    have hu : (∫ z in E, (u τ z ^ β)^2) ≤ ∫ z in box τ, (u τ z ^ β)^2 :=
      setIntegral_mono_set hj (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hz => hE hz)
    rw [hs] at hu ⊢
    exact hu
  have hsq : mom τ β ^ 2 ≤ 4 * volume.real E * mom τ (2*β) := by
    have ht' := (sq_le_sq₀ (hpos β) ((hpos β).trans hf)).mpr hf
    have hbound := hCS.trans (mul_le_mul_of_nonneg_left hm hv)
    nlinarith
  rcases (hpos (2*β)).eq_or_lt with hz | hmom
  · rw [← hz, zero_div, div_zero]
    positivity
  rw [div_le_iff₀ (div_pos hmom ht), div_pow, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) ht]
  refine (mul_le_mul_of_nonneg_right hsq ht.le).trans ?_
  have haux : 4*τ.im ≤ 8*τ.im^2 := by nlinarith
  have := mul_le_mul_of_nonneg_right haux (mul_nonneg hv hmom.le)
  linarith

theorem globalArea (M m : ℝ) (hM : 1 ≤ M)
    (ha : ∀ τ ∈ shapes M, volume.real (box τ) = τ.im)
    (hg : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ ∈ shapes M,
      volume.real (good τ m h) ≤ C*h^(1+δ)) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ h : ℝ, 0 < h → ∀ τ ∈ shapes M,
      volume.real (good τ m h) ≤ D*h^(1+δ) := by
  obtain ⟨C, δ, hC, hδ, hsmall⟩ := hg
  change {h : ℝ | ∀ τ ∈ shapes M, volume.real (good τ m h) ≤ C * h^(1+δ)} ∈ 𝓝[>] (0:ℝ) at hsmall
  obtain ⟨ε, hε, hcover⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  have he : 0 < ε := hε
  have hMp : 0 < M := zero_lt_one.trans_le hM
  let D := C + M / ε^(1+δ)
  have hDC : C ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D, δ, hC.trans_le hDC, hδ, ?_⟩
  intro h hh τ hτ
  rcases lt_or_ge h ε with hl | hl
  · have hbound : volume.real (good τ m h) ≤ C * h^(1+δ) :=
      hcover (show h ∈ Set.Ioo 0 ε from ⟨hh, hl⟩) τ hτ
    exact hbound.trans (mul_le_mul_of_nonneg_right hDC (by positivity))
  · have hsub : good τ m h ⊆ box τ := fun _ hx => hx.1
    have hτ' : τ.im ≤ M := hτ.2.1
    have hd : M / ε^(1+δ) ≤ D := le_add_of_nonneg_left hC.le
    have hepow : 0 < ε^(1+δ) := by positivity
    have hD : 0 < D := hC.trans_le hDC
    calc
      _ ≤ volume.real (box τ) := measureReal_mono hsub (compact τ).measure_lt_top.ne
      _ = τ.im := ha τ hτ
      _ ≤ M := hτ'
      _ ≤ D * ε^(1+δ) := (div_le_iff₀ hepow).mp hd
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he.le hl (by positivity)) hD.le

theorem finish (M m K : ℝ) (hM : 1 ≤ M) (hm : 0 < m) (hK : 0 < K)
    (ha : ∀ τ ∈ shapes M, volume.real (box τ) = τ.im)
    (hf : ∀ τ ∈ shapes M, ∀ β : ℝ, 2 ≤ β →
      mom τ β ≤ 2 * ∫ z in good τ m (K / Real.sqrt β), u τ z ^ β)
    (hg : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ ∈ shapes M,
      volume.real (good τ m h) ≤ C*h^(1+δ)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ τ ∈ shapes M, ∀ β : ℝ, 2 ≤ β →
       (mom τ β/τ.im)^2/(mom τ (2*β)/τ.im) ≤ C*β^(-(1:ℝ)/2-δ) := by
  have _ := hm
  obtain ⟨D, δ, hD, hδ, harea⟩ := globalArea M m hM ha hg
  refine ⟨8*D*K^(1+δ), δ/2, by positivity, by positivity, ?_⟩
  intro τ hτ β hβ
  have hb : 0 < β := by linarith
  have hs : good τ m (K / Real.sqrt β) ⊆ box τ := fun _ hx => hx.1
  refine (ratio hτ.1 hβ _ hs (hf τ hτ β hβ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (harea (K/Real.sqrt β) (by positivity) τ hτ)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  rw [Real.div_rpow hK.le (Real.sqrt_nonneg β), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hb.le, show -(1:ℝ)/2-δ/2 = -(1/2*(1+δ)) by ring,
    Real.rpow_neg hb.le, div_eq_mul_inv (K^(1+δ)) _]
  ring

end Short173.Ending

namespace Short173.Convert

open MeasureTheory

theorem term (a σ x y : ℝ) (ha : 0 < a) (n : ℤ) :
    Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*(2*Real.pi*x) : ℝ) : ℂ) -
      ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ)) =
    jacobiTheta₂_term n ((x:ℂ) + Complex.I * ((Real.sqrt a*y : ℝ) : ℂ)) (⟨σ,a⟩:ℂ) *
      ((Real.exp (-Real.pi*y^2)) : ℂ) := by
  rw [jacobiTheta₂_term, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hh : (⟨σ,a⟩ : ℂ) = (σ : ℂ) + (a : ℂ) * Complex.I :=
    (Complex.re_add_im (⟨σ,a⟩ : ℂ)).symm
  have hs : (↑(Real.sqrt a) : ℂ)^2 = ↑a := by exact_mod_cast Real.sq_sqrt ha.le
  rw [hh]
  push_cast
  linear_combination -(Real.pi : ℂ) * (n : ℂ)^2 * hs -
    (Real.pi : ℂ) * (2 * (n : ℂ) * (Real.sqrt a : ℂ) * (y : ℂ) +
      (n : ℂ)^2 * (a : ℂ)) * Complex.I_sq

theorem norm (a σ x y : ℝ) (ha : 0 < a) :
    ‖∑' n : ℤ,
      Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*(2*Real.pi*x) : ℝ) : ℂ) -
        ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))‖ =
    u (⟨σ,a⟩:ℂ) ((x:ℂ) + Complex.I * ((Real.sqrt a*y : ℝ) : ℂ)) := by
  simp_rw [term a σ x y ha]
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold u th jacobiTheta₂
  simp only [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
  rw [mul_pow, Real.sq_sqrt ha.le, show -Real.pi * (a*y^2) / a = -Real.pi * y^2 by field_simp]

theorem scale (a : ℝ) (ha : 0 < a) (f g : ℝ → ℝ → ℝ)
    (he : ∀ x y, f (2*Real.pi*x) y = g x (Real.sqrt a*y)) :
    (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), f t y) /
      (2*Real.pi*Real.sqrt a) = (∫ x in (0:ℝ)..1, ∫ y in -a/2..a/2, g x y) / a := by
  have hp : 2*Real.pi ≠ 0 := by positivity
  have hs : Real.sqrt a ≠ 0 := by positivity
  have hh := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), f t y) hp
  rw [mul_zero, mul_one, smul_eq_mul] at hh
  have h1 : Real.sqrt a * (-Real.sqrt a / 2) = -a/2 := by
    rw [← mul_div_assoc, mul_neg, Real.mul_self_sqrt ha.le]
  have h2 : Real.sqrt a * (Real.sqrt a / 2) = a/2 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt ha.le]
  simp_rw [he, intervalIntegral.integral_comp_mul_left (g _) hs, h1, h2, smul_eq_mul] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  have h3 := Real.sq_sqrt ha.le
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm _ (2 * Real.pi)⁻¹, ← hh,
    mul_right_comm, ← pow_two, inv_pow, h3, mul_comm, ← div_eq_mul_inv]

theorem eq_mom (a σ p : ℝ) (ha : 0 < a)
    (hrow : (∫ z in box (⟨σ,a⟩:ℂ), u (⟨σ,a⟩:ℂ) z ^ p) =
      (∫ x in (0:ℝ)..1, ∫ y in -a/2..a/2, u (⟨σ,a⟩:ℂ) ((x:ℂ) + Complex.I * (y:ℂ)) ^ p)) :
    (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
I a σ p = mom (⟨σ,a⟩:ℂ) p / a) := by
  intro U I
  rw [mom, hrow]
  exact scale a ha (fun t y => ‖U a σ t y‖^p)
    (fun x y => u (⟨σ,a⟩:ℂ) ((x:ℂ) + Complex.I * (y:ℂ)) ^ p)
    (fun x y => congrArg (fun v : ℝ => v^p) (norm a σ x y ha))

end Short173.Convert

theorem Long173.Old.compactRaw : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
let _tri := Real.sqrt 3/2
let reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

∀ M : ℝ, 1 ≤ M → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ a σ β : ℝ,
 reduced a σ → a ≤ M → 2 ≤ β → G a σ β ≤ C*β^(-(1:ℝ)/2-δ))) := by
  intro U I G _tri reduced M hM
  obtain ⟨m,K,hm,hK,hf⟩ := Short173.Mean.half M hM (Short173.Rect.lo M)
    (fun τ ht p hp v => Short173.Rect.shift τ (by linarith [ht.1]) p (by linarith) v)
  have hg := Short173.Global.cover M m hM hm (Short173.Section.region M m)
  obtain ⟨C,δ,hC,hδ,hb⟩ := Short173.Ending.finish M m K hM hm hK
    (fun τ ht => Short173.Rect.area τ (by linarith [ht.1])) hf hg
  refine ⟨C,δ,hC,hδ,?_⟩
  intro a σ β hr ha hβ
  obtain ⟨ha',hs,hr'⟩ := hr
  let τ : ℂ := ⟨σ,a⟩
  have ht : τ ∈ Short173.shapes M := by
    refine ⟨?_,ha,hs⟩
    change 1/2 ≤ a
    obtain ⟨hl,hu⟩ := abs_le.mp hs
    nlinarith
  have he (p : ℝ) (hp : 0 ≤ p) : I a σ p = Short173.mom τ p / a :=
    Short173.Convert.eq_mom a σ p ha'
      (Short173.Rect.rows τ ha' _ (Short173.Rect.up_cont τ ha' p hp)).1
  unfold G
  rw [he β (by linarith), he (2*β) (by linarith)]
  exact hb τ ht β hβ
