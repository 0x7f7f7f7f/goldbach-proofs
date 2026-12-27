import Conjectures.TriangleLogSaving.Zc03.Defs
import Conjectures.TriangleLogSaving.Zd04.Positive.Result

/- Adapted from allezgavin’s Ze01.Convolve and Ze01.Normalize.
   Differentiation under the integral and the strip estimate adapt xiao-qiu-qiu's
   TriangleLogSaving.Zd04.Positive.Regular and .Result. Here the second factor
   need only be continuous with the specified exponential bound. -/
noncomputable section
open MeasureTheory Filter
namespace ZC

private def cv (k f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t : ℝ, k t * f (x-t)

private def et (t : ℝ) : ℝ := Real.exp (-|t|)

private lemma etMass : (∫ t : ℝ, et t) = 2 := by
  unfold et
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]

private lemma etInt : Integrable et := by
  apply Integrable.of_integral_ne_zero
  rw [etMass]
  norm_num

private def kernel (k : ℝ → ℝ) := (∀ x, 0 ≤ k x) ∧ Integrable k

private def reg (f : ℝ → ℝ) :=
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
variable {f k : ℝ → ℝ}

private lemma boundedD (hf : reg f) (j : ℕ) : ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv j f x| ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.2 j
  refine ⟨C, fun x => (h x).trans (mul_le_of_le_one_right hC.le ?_)⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

private lemma boundD {j : ℕ} {C : ℝ} (hp : kernel k)
    (h : ∀ y, |iteratedDeriv j f y| ≤ C) (x t : ℝ) :
    ‖k t * iteratedDeriv j f (x-t)‖ ≤ k t * C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.1 t)]
  exact mul_le_mul_of_nonneg_left (h _) (hp.1 t)

private lemma intD (hf : reg f) (hp : kernel k) (j : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ => k t * iteratedDeriv j f (x-t)) := by
  have hc := ContDiff.continuous_iteratedDeriv' j (hf.1 j)
  obtain ⟨C, h⟩ := boundedD hf j
  refine (hp.2.mul_const C).mono' ?_ (ae_of_all _ (boundD hp h x))
  exact hp.2.aestronglyMeasurable.mul
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

private lemma cvDeriv (hf : reg f) (hp : kernel k) (j : ℕ) (x : ℝ) :
    HasDerivAt (cv k (iteratedDeriv j f)) (cv k (iteratedDeriv (j+1) f) x) x := by
  let F (n : ℕ) (y t : ℝ) := k t * iteratedDeriv n f (y-t)
  obtain ⟨C, h⟩ := boundedD hf (j+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F j) (F' := F (j+1)) (s := Set.univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun y => (intD hf hp j y).aestronglyMeasurable)
    (intD hf hp j x) (intD hf hp (j+1) x).aestronglyMeasurable
    (ae_of_all _ fun t y _ => boundD hp h y t) (hp.2.mul_const C) ?_).2
  refine ae_of_all _ fun t y _ => ?_
  have hd := ContDiff.differentiable_iteratedDeriv' j (hf.1 (j+1))
  have he := (hd (y-t)).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const t)
  simpa only [F, iteratedDeriv_succ, Function.comp_def, mul_one] using he.const_mul (k t)

private lemma cvIter (hf : reg f) (hp : kernel k) (j : ℕ) :
    iteratedDeriv j (cv k f) = cv k (iteratedDeriv j f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (cvDeriv hf hp j x).deriv

private lemma cvSmooth (hf : reg f) (hp : kernel k) :
    ∀ l : ℕ, ContDiff ℝ l (cv k f) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j (cv k f)) := by
    rw [cvIter hf hp]
    exact fun x => (cvDeriv hf hp j x).differentiableAt
  intro l
  exact contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun j _ => (hd j).continuous, fun j _ => hd j⟩

private lemma cvSym (hs : sym f) (ht : sym k) : sym (cv k f) := by
  intro x
  unfold cv
  rw [← integral_neg_eq_self (fun t : ℝ => k t * f (-x-t)) volume]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [ht, show -x - -t = -(x-t) by ring, hs]

private lemma nSlow {a b : ℝ} (h : b ≤ a) (hf : fast a f) : fast b f := by
  obtain ⟨C,hC,hf'⟩ := hf.2
  refine ⟨hf.1,C,hC,fun x => (hf' x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h (abs_nonneg _)))) hC.le

private lemma strip_bound {s : ℂ} (hs : ZetaWindow.zero s) (j : ℕ) (x : ℝ) :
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

private lemma momInt (hf : fast 1 f) {s : ℂ} (hs : ZetaWindow.zero s) (j : ℕ) :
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

private lemma cvJ (hf : fast 1 f) (hk : fast 1 k) {s : ℂ} (hs : ZetaWindow.zero s) (j : ℕ) :
    ZetaWindow.J (cv k f) s j = ∑ i ∈ Finset.range (j+1),
      (j.choose i : ℂ) * (ZetaWindow.J k s i * ZetaWindow.J f s (j-i)) := by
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
    ZetaWindow.J (cv k f) s j = ∫ p : ℝ × ℝ, ∑ i ∈ Finset.range (j+1), term i p
        ∂(volume.prod volume) := by
      rw [integral_prod _ (integrable_finsetSum _ (f := term) (fun i _ => hi i))]
      unfold ZetaWindow.J cv
      simp_rw [← he, integral_const_mul, integral_complex_ofReal]
    _ = _ := by
      rw [integral_finsetSum _ (f := term) (fun i _ => hi i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_prod _ (hi i)]
      unfold term
      simp_rw [integral_const_mul]
      exact congrArg ((j.choose i : ℂ) * ·) (integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
        (momInt hk hs i) (momInt hf hs (j-i)))


private lemma rhoZero {y : ℝ} (hy : hit y) : ZetaWindow.zero (rho y) := by
  refine ⟨?_, ?_, hy.2⟩ <;> norm_num [rho, atI]

private lemma JEq (f : ℝ → ℝ) (y : ℝ) (j : ℕ) :
    J f y j = ZetaWindow.J f (rho y) j := by
  unfold J ZetaWindow.J rho atI
  simp only [add_sub_cancel_left, Complex.ofReal_mul, mul_assoc]

/- The positive filler uses xiao-qiu-qiu's ZetaWindow.phi from Za01 and
   the translated lower bound from Zd04.Positive.Regular at rate a. -/
open ZetaWindow (phi phi_env phi_cont phi_lower phi_decay phi_smooth phi_sym decay_super)

private def tail (a x : ℝ) := Real.exp (-(a*|x|))

private lemma tailKernel {a : ℝ} (ha : 0 < a) : kernel (tail a) := by
  refine ⟨fun _ => (Real.exp_pos _).le, ?_⟩
  have he : tail a = fun x => et (a*x) := by
    ext x
    simp [tail, et, abs_mul, abs_of_pos ha]
  rw [he]
  exact etInt.comp_mul_left' ha.ne'

private lemma tailSym (a : ℝ) : sym (tail a) := by
  intro x
  simp [tail]

private lemma tailFast (a : ℝ) : fast a (tail a) := by
  refine ⟨by unfold tail; fun_prop, 1, zero_lt_one, fun x => ?_⟩
  rw [tail, abs_of_pos (Real.exp_pos _), one_mul]

private lemma phiPos (x : ℝ) : 0 < phi x := (Real.exp_pos _).trans_le (phi_lower x)

private lemma phiReg : reg phi := by
  refine ⟨phi_smooth, fun j => ?_⟩
  obtain ⟨C,hC,h⟩ := decay_super (phi_decay j) 1
  exact ⟨C,hC,fun x => by simpa using h x⟩

private lemma phiFast : fast 3 phi := by
  obtain ⟨C,hC,h⟩ := decay_super phi_env 3
  exact ⟨phi_cont,C,hC,fun x => by simpa only [neg_mul] using h x⟩

private lemma shiftedSeed (a x : ℝ) :
    cv (tail a) phi x = ∫ y : ℝ, tail a (x-y) * phi y := by
  unfold cv
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_self]

private lemma fillerFast {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    fast a (cv (tail a) phi) := by
  obtain ⟨C,hC,h⟩ := phiFast.2
  refine ⟨(cvSmooth phiReg (tailKernel ha) 0).continuous,
    2*C, by positivity, fun x => ?_⟩
  rw [shiftedSeed, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y : ℝ, C * tail a x * et y := by
      refine norm_integral_le_of_norm_le (etInt.const_mul _) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((tailKernel ha).1 (x-y))]
      refine (mul_le_mul_of_nonneg_left (h y) ((tailKernel ha).1 (x-y))).trans ?_
      unfold tail et
      rw [mul_left_comm, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      have ht := abs_sub_le x y 0
      simp only [sub_zero] at ht
      linarith [mul_le_mul_of_nonneg_left ht ha.le, mul_le_mul_of_nonneg_right ha2 (abs_nonneg y)]
    _ = _ := by
      rw [integral_const_mul, etMass]
      unfold tail
      ring

private lemma fillerLower {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c * Real.exp (-(a*|x|)) ≤ cv (tail a) phi x := by
  have hi (x : ℝ) : Integrable (fun y : ℝ => tail a (x-y) * phi y) := by
    have hh := intD phiReg (tailKernel ha) 0 x
    rw [iteratedDeriv_zero] at hh
    simpa only [sub_sub_self] using hh.comp_sub_left x
  have h0 : Integrable (fun y : ℝ => tail a y * phi y) := by
    simpa only [zero_sub, tail, abs_neg] using hi 0
  refine ⟨∫ y : ℝ, tail a y * phi y, ?_, fun x => ?_⟩
  · exact integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      ((tailFast a).1.mul phi_cont) h0 (fun y => mul_nonneg ((tailKernel ha).1 y) (phiPos y).le)
      (mul_pos (Real.exp_pos (-(a*|(0:ℝ)|))) (phiPos 0)).ne'
  rw [shiftedSeed, ← integral_mul_const]
  refine integral_mono (h0.mul_const _) (hi x) fun y => ?_
  dsimp only
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (phiPos y).le
  unfold tail
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := abs_sub_le x 0 y
  simp only [sub_zero, zero_sub, abs_neg] at ht
  linarith [mul_le_mul_of_nonneg_left ht ha.le]

private lemma filler {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) :
    ∃ q : ℝ → ℝ, (∀ l : ℕ, ContDiff ℝ l q) ∧ fast a q ∧ sym q ∧
    (∀ y, hit y → kill q y) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c * Real.exp (-(a*|x|)) ≤ q x := by
  have ha0 : 0 < a := by linarith
  refine ⟨cv (tail a) phi, cvSmooth phiReg (tailKernel ha0), fillerFast ha0 ha2,
    cvSym phi_sym (tailSym a), ?_, fillerLower ha0⟩
  have hv : ZetaWindow.vanish phi := by
    apply (ZetaWindow.vanish_iff (ZetaWindow.trans_diff phi_cont phi_env)
      (ZetaWindow.trans_deriv phi_cont phi_env)).mpr
    exact ⟨fun _ => 1, differentiable_const _, fun z => by simp [ZetaWindow.phi_transform]⟩
  intro y hy
  have hs := rhoZero hy
  obtain ⟨ho,hj⟩ := hv (rho y) hs
  refine ⟨ho, fun j hlt => ?_⟩
  rw [JEq, cvJ (nSlow (by norm_num) phiFast) (nSlow ha.le (tailFast a)) hs]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hj (j-i) (lt_of_le_of_lt (Nat.sub_le _ _) hlt), mul_zero, mul_zero]

private lemma Jsum (hf : fast 1 f) (hk : fast 1 k) {y : ℝ} (hy : hit y)
    (j : ℕ) : J (fun x => f x + k x) y j = J f y j + J k y j := by
  rw [JEq, JEq f, JEq k]
  refine Eq.trans ?_ (integral_add
    (momInt hf (rhoZero hy) j) (momInt hk (rhoZero hy) j))
  unfold ZetaWindow.J
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [Complex.ofReal_add, mul_add]

private lemma Jmul (a y : ℝ) (j : ℕ) :
    J (fun x => a * f x) y j = a * J f y j := by
  rw [J, J, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [Complex.ofReal_mul a (f x), mul_left_comm _ (a:ℂ) (f x:ℂ)]

theorem positive {a C : ℝ} (ha : 1 < a) (ha2 : a ≤ 2) (hc : 0 < C) :
    ∃ E : ℝ, 0 < E ∧ ∀ (g : ℝ) (r : ℝ → ℝ), hit g → (∀ l : ℕ, ContDiff ℝ l r) → sym r →
      (∀ x, |r x| ≤ C * Real.exp (-(a*|x|))) →
      (∀ y, hit y → y ≠ g → kill r y) → 0 < ‖J r g 0‖ →
      ∃ f : ℝ → ℝ, (∀ l : ℕ, ContDiff ℝ l f) ∧ sym f ∧ (∀ x, 0 ≤ f x) ∧
        Integrable (fun x : ℝ => Real.exp |x| * f x) ∧
        (∀ y, hit y → y ≠ g → kill f y) ∧ ‖J f g 0‖ = 1 ∧
        ‖J r g 0‖ * (∫ x : ℝ, Real.exp |x| * f x) ≤ E := by
  obtain ⟨q, hq, ⟨hqcont,B,hB,hb⟩, hsq, hvq, c, hcp, hl⟩ := filler ha ha2
  let D := C/c
  have hD : 0 < D := div_pos hc hcp
  let H := fun x => (C+D*B) * tail (a-1) x
  have hi : Integrable H := (tailKernel (sub_pos.mpr ha)).2.const_mul _
  have hn : 0 ≤ ∫ x, H x := integral_nonneg fun x =>
    mul_nonneg (by positivity) (Real.exp_pos _).le
  refine ⟨(∫ x, H x) + 1, by positivity, ?_⟩
  intro g r hg hr hsr hrb hvr hm
  let u := fun x => r x + D * q x
  have hu (l : ℕ) : ContDiff ℝ l u := (hr l).add (contDiff_const.mul (hq l))
  have hu0 (x : ℝ) : 0 ≤ u x := by
    have h : |r x| ≤ D * q x := by
      refine (hrb x).trans ?_
      rw [show C * Real.exp (-(a*|x|)) = D * (c * Real.exp (-(a*|x|))) by
        unfold D; field_simp]
      exact mul_le_mul_of_nonneg_left (hl x) hD.le
    unfold u
    linarith [neg_le_abs (r x)]
  have hub (x : ℝ) : Real.exp |x| * u x ≤ H x := by
    calc
      _ ≤ Real.exp |x| * (C * Real.exp (-(a*|x|)) + D * (B * Real.exp (-(a*|x|)))) :=
        mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans (hrb x))
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb x)) hD.le)) (Real.exp_pos _).le
      _ = H x := by
        unfold H tail
        rw [← mul_assoc D, ← add_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  have hui : Integrable (fun x : ℝ => Real.exp |x| * u x) := by
    have h := (hu 0).continuous
    refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu0 x))]
    exact hub x
  have hr1 : fast 1 r := nSlow ha.le ⟨(hr 0).continuous,C,hc,hrb⟩
  have hd1 : fast 1 (fun x => D * q x) := by
    refine nSlow ha.le ⟨continuous_const.mul hqcont,D*B,by positivity,fun x => ?_⟩
    rw [abs_mul, abs_of_pos hD, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb x) hD.le
  have hJ (y : ℝ) (hy : hit y) (j : ℕ) (hj : j < mu y) : J u y j = J r y j := by
    unfold u
    rw [Jsum hr1 hd1 hy, Jmul, (hvq y hy).2 j hj, mul_zero, add_zero]
  let m := ‖J r g 0‖
  have hm0 : 0 < m := hm
  let v := fun x => m⁻¹ * u x
  have he : (fun x : ℝ => Real.exp |x| * v x) =
      fun x : ℝ => m⁻¹ * (Real.exp |x| * u x) :=
    funext fun _ => mul_left_comm _ _ _
  refine ⟨v,fun l => contDiff_const.mul (hu l),?_,fun x => mul_nonneg
    (inv_pos.mpr hm0).le (hu0 x),?_,?_,?_,?_⟩
  · intro x
    simp only [v,u,hsr x,hsq x]
  · rw [he]
    exact hui.const_mul _
  · intro y hy hne
    obtain ⟨ho,hj⟩ := hvr y hy hne
    refine ⟨ho,fun j hlt => ?_⟩
    unfold v
    rw [Jmul, hJ y hy j hlt, hj j hlt, mul_zero]
  · unfold v
    rw [Jmul, hJ g hg 0 (hvq g hg).1, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm0)]
    exact inv_mul_cancel₀ hm0.ne'
  · rw [he, integral_const_mul, ← mul_assoc, show ‖J r g 0‖ = m from rfl,
      mul_inv_cancel₀ hm0.ne', one_mul]
    exact (integral_mono hui hi hub).trans (le_add_of_nonneg_right zero_le_one)

end ZC
