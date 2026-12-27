import Conjectures.TriangleLogSaving.Ze01.Defs
import Conjectures.TriangleLogSaving.Zd04.Positive.Result

/- Differentiation under the integral and the strip estimate adapt xiao-qiu-qiu's
   TriangleLogSaving.Zd04.Positive.Regular and .Result. Here the second factor
   need only be continuous with the specified exponential bound. -/
noncomputable section
open MeasureTheory Filter
namespace ZE

private def cv (k f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t : ℝ, k t * f (x-t)

private def et (t : ℝ) : ℝ := Real.exp (-|t|)

private lemma etMass : (∫ t : ℝ, et t) = 2 := by
  unfold et
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]

private lemma etInt : Integrable et := by
  apply Integrable.of_integral_ne_zero
  rw [etMass]
  norm_num

variable {f k : ℝ → ℝ}

private lemma boundedD (hf : reg f) (j : ℕ) : ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv j f x| ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.2 j
  refine ⟨C, fun x => (h x).trans (mul_le_of_le_one_right hC.le ?_)⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

private lemma boundD {j : ℕ} {C : ℝ} (hp : prob k)
    (h : ∀ y, |iteratedDeriv j f y| ≤ C) (x t : ℝ) :
    ‖k t * iteratedDeriv j f (x-t)‖ ≤ k t * C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.1 t)]
  exact mul_le_mul_of_nonneg_left (h _) (hp.1 t)

private lemma intD (hf : reg f) (hp : prob k) (j : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ => k t * iteratedDeriv j f (x-t)) := by
  have hc := ContDiff.continuous_iteratedDeriv' j (hf.1 j)
  obtain ⟨C, h⟩ := boundedD hf j
  refine (hp.2.1.mul_const C).mono' ?_ (ae_of_all _ (boundD hp h x))
  exact hp.2.1.aestronglyMeasurable.mul
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

private lemma cvDeriv (hf : reg f) (hp : prob k) (j : ℕ) (x : ℝ) :
    HasDerivAt (cv k (iteratedDeriv j f)) (cv k (iteratedDeriv (j+1) f) x) x := by
  let F (n : ℕ) (y t : ℝ) := k t * iteratedDeriv n f (y-t)
  obtain ⟨C, h⟩ := boundedD hf (j+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F j) (F' := F (j+1)) (s := Set.univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun y => (intD hf hp j y).aestronglyMeasurable)
    (intD hf hp j x) (intD hf hp (j+1) x).aestronglyMeasurable
    (ae_of_all _ fun t y _ => boundD hp h y t) (hp.2.1.mul_const C) ?_).2
  refine ae_of_all _ fun t y _ => ?_
  have hd := ContDiff.differentiable_iteratedDeriv' j (hf.1 (j+1))
  have he := (hd (y-t)).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const t)
  simpa only [F, iteratedDeriv_succ, Function.comp_def, mul_one] using he.const_mul (k t)

private lemma cvIter (hf : reg f) (hp : prob k) (j : ℕ) :
    iteratedDeriv j (cv k f) = cv k (iteratedDeriv j f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (cvDeriv hf hp j x).deriv

private lemma cvReg (hf : reg f) (hk : fast 2 k) (hp : prob k) : reg (cv k f) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j (cv k f)) := by
    rw [cvIter hf hp]
    exact fun x => (cvDeriv hf hp j x).differentiableAt
  constructor
  · intro l
    exact contDiff_nat_iff_iteratedDeriv.mpr
      ⟨fun j _ => (hd j).continuous, fun j _ => hd j⟩
  intro j
  obtain ⟨C,hC,h⟩ := hf.2 j
  obtain ⟨B,hB,b⟩ := hk.2
  refine ⟨2*(B*C), by positivity, fun x => ?_⟩
  rw [cvIter hf hp, cv, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t : ℝ, B*C * et x * et t := by
      refine norm_integral_le_of_norm_le (etInt.const_mul _) ?_
      refine ae_of_all _ fun t => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (b t) (h (x-t)) (abs_nonneg _) (by positivity)).trans ?_
      unfold et
      rw [mul_mul_mul_comm, mul_assoc (B*C), ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have ht := abs_sub_le x t 0
      simp only [sub_zero] at ht
      linarith
    _ = _ := by
      rw [integral_const_mul, etMass]
      unfold et
      ring

private lemma cvSym (hs : sym f) (ht : sym k) : sym (cv k f) := by
  intro x
  unfold cv
  rw [← integral_neg_eq_self (fun t : ℝ => k t * f (-x-t)) volume]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [ht, show -x - -t = -(x-t) by ring, hs]

private lemma cvMass (hf : Integrable f) (hk : Integrable k) :
    (∫ x : ℝ, cv k f x) = (∫ t : ℝ, k t) * ∫ y : ℝ, f y :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hk hf

private lemma cvProb (hf : prob f) (hk : prob k) : prob (cv k f) := by
  have h : (∫ x : ℝ, cv k f x) = 1 := by
    rw [cvMass hf.2.1 hk.2.1, hk.2.2, hf.2.2, one_mul]
  exact ⟨fun x => integral_nonneg fun t => mul_nonneg (hk.1 t) (hf.1 (x-t)),
    integrable_of_integral_eq_one h, h⟩

private lemma fastReg (hf : reg f) : fast 1 f := by
  obtain ⟨C,hC,h⟩ := hf.2 0
  exact ⟨(hf.1 0).continuous, C, hC, fun x => by simpa using h x⟩

private lemma fastTwo (hk : fast 2 k) : fast 1 k := by
  obtain ⟨C,hC,h⟩ := hk.2
  refine ⟨hk.1,C,hC,fun x => (h x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg x])) hC.le

private def tilted (f : ℝ → ℝ) (x : ℝ) := Real.exp (x/2) * f x

private lemma tiltInt (hf : fast 1 f) : Integrable (tilted f) := by
  obtain ⟨C,hC,h⟩ := hf.2
  have hc : Continuous (tilted f) := by
    have := hf.1
    unfold tilted
    fun_prop
  refine ((etInt.comp_div (R := 2) (by norm_num)).const_mul C).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [tilted, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (h x) (Real.exp_pos _).le).trans ?_
  dsimp only [et]
  rw [mul_left_comm, ← Real.exp_add, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_abs_self x])) hC.le

private lemma costTilt (hf : fast 1 f) (hs : sym f) :
    cost f = ∫ x : ℝ, tilted f x := by
  have hi := tiltInt hf
  have hj : Integrable (fun x : ℝ => tilted f (-x)) := hi.comp_neg
  calc
    cost f = ∫ x : ℝ, (tilted f x + tilted f (-x))/2 := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only [tilted]
      rw [Real.cosh_eq, hs, neg_div]
      ring
    _ = _ := by
      rw [integral_div, integral_add hi hj, integral_neg_eq_self]
      ring

private lemma cvCost (hf : reg f) (hs : sym f) (hk : fast 2 k) (ht : sym k) (hp : prob k) :
    cost f * cost k = cost (cv k f) := by
  have he : tilted (cv k f) = cv (tilted k) (tilted f) := by
    funext x
    unfold tilted cv
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only
    rw [show x/2 = t/2 + (x-t)/2 by ring, Real.exp_add]
    ring
  rw [costTilt (fastReg hf) hs, costTilt (fastTwo hk) ht,
    costTilt (fastReg (cvReg hf hk hp)) (cvSym hs ht), he,
    cvMass (tiltInt (fastReg hf)) (tiltInt (fastTwo hk)), mul_comm]
private lemma strip_bound {s : ℂ} (hs : zero s) (j : ℕ) (x : ℝ) :
    ‖(x : ℂ)^j * Complex.exp ((s-1/2)*x)‖ ≤
      4^j * (j.factorial : ℝ) * Real.exp (3*|x|/4) := by
  have hr : ((s-1/2) * (x : ℂ)).re ≤ |x|/2 := by
    have ha : |s.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (s-1/2).re = s.re-1/2 by norm_num]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hp := Real.pow_div_factorial_le_exp (x := |x|/4) (by positivity) j
  rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ (by positivity)] at hp
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  refine (mul_le_mul hp (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [show 3*|x|/4 = |x|/4 + |x|/2 by ring, Real.exp_add]
  exact le_of_eq (by ring)

private def mom (f : ℝ → ℝ) (s : ℂ) (j : ℕ) (x : ℝ) :=
  (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x

private lemma momInt (hf : fast 1 f) {s : ℂ} (hs : zero s) (j : ℕ) :
    Integrable (mom f s j) := by
  obtain ⟨C,hC,h⟩ := hf.2
  have hc : Continuous (mom f s j) := by
    have := hf.1
    unfold mom
    fun_prop
  let A := 4^j * (j.factorial : ℝ)
  refine ((etInt.comp_div (R := 4) (by norm_num)).const_mul (A*C)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [mom, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (strip_bound hs j x) (h x) (abs_nonneg _) (by positivity)).trans ?_
  dsimp only [et, A]
  rw [mul_mul_mul_comm, ← Real.exp_add, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact le_of_eq (by congr 2; ring)

private lemma cvJ (hf : fast 1 f) (hk : fast 1 k) {s : ℂ} (hs : zero s) (j : ℕ) :
    J (cv k f) s j = ∑ i ∈ Finset.range (j+1),
      (j.choose i : ℂ) * (J k s i * J f s (j-i)) := by
  let term (i : ℕ) (p : ℝ × ℝ) :=
    (j.choose i : ℂ) * (mom k s i p.2 * mom f s (j-i) (p.1-p.2))
  have hi (i : ℕ) : Integrable (term i) (volume.prod volume) :=
    ((momInt hk hs i).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      (momInt hf hs (j-i))).const_mul (j.choose i : ℂ)
  have he (x t : ℝ) :
      (x:ℂ)^j * Complex.exp ((s-1/2)*x) * ((k t * f (x-t) : ℝ) : ℂ) =
        ∑ i ∈ Finset.range (j+1), term i (x,t) := by
    have hx : (x:ℂ) = (t:ℂ) + ((x-t:ℝ):ℂ) := by push_cast; ring
    rw [hx, mul_add (s-1/2), Complex.exp_add, Complex.ofReal_mul, add_pow,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [term, mom]
    ring
  calc
    J (cv k f) s j = ∫ p : ℝ × ℝ, ∑ i ∈ Finset.range (j+1), term i p
        ∂(volume.prod volume) := by
      rw [integral_prod _ (integrable_finsetSum _ (f := term) (fun i _ => hi i))]
      unfold J cv
      simp_rw [← he, integral_const_mul, integral_complex_ofReal]
    _ = _ := by
      rw [integral_finsetSum _ (f := term) (fun i _ => hi i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_prod _ (hi i)]
      unfold term
      simp_rw [integral_const_mul]
      exact congrArg ((j.choose i : ℂ) * ·) (integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
        (momInt hk hs i) (momInt hf hs (j-i)))

theorem convolve {T : ℝ} {c : ℝ} (hf : c ∈ costs (Set.Iic T)) {k : ℝ → ℝ}
    (hk : fast 2 k) (hks : sym k) (hkp : prob k)
    (hkh : ∀ s : ℂ, zero s → T < |s.im| → kills k s) :
    c * cost k ∈ costs Set.univ := by
  obtain ⟨f,hr,hp,hs,hz,rfl⟩ := hf
  refine ⟨cv k f, cvReg hr hk hkp, cvProb hp hkp, cvSym hs hks, ?_, cvCost hr hs hk hks hkp⟩
  intro s h _
  rcases le_or_gt |s.im| T with ht | ht
  · obtain ⟨ho,hj⟩ := hz s h ht
    refine ⟨ho, fun j hlt => ?_⟩
    rw [cvJ (fastReg hr) (fastTwo hk) h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hj (j-i) (lt_of_le_of_lt (Nat.sub_le _ _) hlt), mul_zero, mul_zero]
  · obtain ⟨ho,hj⟩ := hkh s h ht
    refine ⟨ho, fun j hlt => ?_⟩
    rw [cvJ (fastReg hr) (fastTwo hk) h]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hj i (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hlt),
      zero_mul, mul_zero]

/- The positive filler uses xiao-qiu-qiu's ZetaWindow.phi from Za01 and
   the translated lower bound from Zd04.Positive.Regular at twice the rate. -/
open ZetaWindow (phi phi_env phi_cont phi_lower phi_decay phi_smooth phi_sym decay_super)

private def doubleTail (x : ℝ) := Real.exp (-(2*|x|))

private lemma doubleProb : prob doubleTail := by
  have h : (∫ x : ℝ, doubleTail x) = 1 := by
    have he : doubleTail = fun x => et (2*x) := by
      ext x
      simp [doubleTail, et, abs_mul]
    rw [he, Measure.integral_comp_mul_left, etMass]
    norm_num
  exact ⟨fun _ => (Real.exp_pos _).le, integrable_of_integral_eq_one h, h⟩

private lemma doubleSym : sym doubleTail := by
  intro x
  simp [doubleTail]

private lemma doubleFast : fast 2 doubleTail := by
  refine ⟨by unfold doubleTail; fun_prop, 1, zero_lt_one, fun x => ?_⟩
  rw [doubleTail, abs_of_pos (Real.exp_pos _), one_mul]

private lemma phiPos (x : ℝ) : 0 < phi x := (Real.exp_pos _).trans_le (phi_lower x)

private lemma phiInt : Integrable phi := by
  obtain ⟨C,_,h⟩ := decay_super phi_env 1
  refine (etInt.const_mul C).mono' phi_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa [Real.norm_eq_abs, et] using h x

private def scalePhi := (∫ x : ℝ, phi x)⁻¹

private lemma scalePos : 0 < scalePhi :=
  inv_pos.mpr (integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    phi_cont phiInt (fun x => (phiPos x).le) (phiPos 0).ne')

private def seedPhi (x : ℝ) := scalePhi * phi x

private lemma seedPos (x : ℝ) : 0 < seedPhi x := mul_pos scalePos (phiPos x)

private lemma seedProb : prob seedPhi := by
  refine ⟨fun x => (seedPos x).le, phiInt.const_mul scalePhi, ?_⟩
  unfold seedPhi
  rw [integral_const_mul]
  exact inv_mul_cancel₀ ((inv_pos.mp scalePos).ne')

private lemma seedSym : sym seedPhi := by
  intro x
  rw [seedPhi, phi_sym, seedPhi]

private lemma seedReg : reg seedPhi := by
  refine ⟨fun l => contDiff_const.mul (phi_smooth l), fun j => ?_⟩
  obtain ⟨C,hC,h⟩ := decay_super (phi_decay j) 1
  refine ⟨scalePhi*C,mul_pos scalePos hC,fun x => ?_⟩
  unfold seedPhi
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos scalePos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using h x) scalePos.le

private lemma seedFast : fast 3 seedPhi := by
  obtain ⟨C,hC,h⟩ := decay_super phi_env 3
  refine ⟨continuous_const.mul phi_cont,scalePhi*C,mul_pos scalePos hC,fun x => ?_⟩
  rw [seedPhi, abs_mul, abs_of_pos scalePos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using h x) scalePos.le

private lemma seedKills (s : ℂ) (hs : zero s) : kills seedPhi s := by
  have hv : ZetaWindow.vanish phi := by
    apply (ZetaWindow.vanish_iff (ZetaWindow.trans_diff phi_cont phi_env)
      (ZetaWindow.trans_deriv phi_cont phi_env)).mpr
    exact ⟨fun _ => 1, differentiable_const _, fun z => by simp [ZetaWindow.phi_transform]⟩
  refine ⟨(hv s hs).1, fun j hj => ?_⟩
  calc
    J seedPhi s j = (scalePhi : ℂ) * ZetaWindow.J phi s j := by
      unfold J ZetaWindow.J seedPhi
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [Complex.ofReal_mul]
      ring
    _ = 0 := by rw [(hv s hs).2 j hj, mul_zero]

private lemma shiftedSeed (x : ℝ) :
    cv doubleTail seedPhi x = ∫ y : ℝ, doubleTail (x-y) * seedPhi y := by
  unfold cv
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_self]

private lemma fillerFast : fast 2 (cv doubleTail seedPhi) := by
  obtain ⟨C,hC,h⟩ := seedFast.2
  refine ⟨((cvReg seedReg doubleFast doubleProb).1 0).continuous,
    2*C, by positivity, fun x => ?_⟩
  rw [shiftedSeed, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y : ℝ, C * doubleTail x * et y := by
      refine norm_integral_le_of_norm_le (etInt.const_mul _) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (doubleProb.1 (x-y))]
      refine (mul_le_mul_of_nonneg_left (h y) (doubleProb.1 (x-y))).trans ?_
      unfold doubleTail et
      rw [mul_left_comm, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      have ht := abs_sub_le x y 0
      simp only [sub_zero] at ht
      linarith
    _ = _ := by
      rw [integral_const_mul, etMass]
      unfold doubleTail
      ring

private lemma fillerLower :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c * Real.exp (-(2*|x|)) ≤ cv doubleTail seedPhi x := by
  have hi (x : ℝ) : Integrable (fun y : ℝ => doubleTail (x-y) * seedPhi y) := by
    have hh := intD seedReg doubleProb 0 x
    rw [iteratedDeriv_zero] at hh
    simpa only [sub_sub_self] using hh.comp_sub_left x
  have h0 : Integrable (fun y : ℝ => doubleTail y * seedPhi y) := by
    simpa only [zero_sub, doubleTail, abs_neg] using hi 0
  refine ⟨∫ y : ℝ, doubleTail y * seedPhi y, ?_, fun x => ?_⟩
  · exact integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (doubleFast.1.mul seedFast.1) h0 (fun y => mul_nonneg (doubleProb.1 y) (seedPos y).le)
      (mul_pos (Real.exp_pos (-(2*|(0:ℝ)|))) (seedPos 0)).ne'
  rw [shiftedSeed, ← integral_mul_const]
  refine integral_mono (h0.mul_const _) (hi x) fun y => ?_
  dsimp only
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (seedPos y).le
  unfold doubleTail
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := abs_sub_le x 0 y
  simp only [sub_zero, zero_sub, abs_neg] at ht
  linarith

theorem filler : ∃ f : ℝ → ℝ, reg f ∧ fast 2 f ∧ sym f ∧ prob f ∧
    (∀ s : ℂ, zero s → kills f s) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c * Real.exp (-(2*|x|)) ≤ f x := by
  refine ⟨cv doubleTail seedPhi, cvReg seedReg doubleFast doubleProb, fillerFast,
    cvSym seedSym doubleSym, cvProb seedProb doubleProb, ?_, fillerLower⟩
  intro s hs
  obtain ⟨ho,hj⟩ := seedKills s hs
  refine ⟨ho, fun j hlt => ?_⟩
  rw [cvJ (fastReg seedReg) (fastTwo doubleFast) hs]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hj (j-i) (lt_of_le_of_lt (Nat.sub_le _ _) hlt), mul_zero, mul_zero]

end ZE
