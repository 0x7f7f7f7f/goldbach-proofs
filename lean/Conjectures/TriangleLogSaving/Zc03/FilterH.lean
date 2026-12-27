import Conjectures.TriangleLogSaving.Zc03.Defs

/- Product convergence and removal of a single factor adapted from
   ZE01.FilterH by allezgavin. -/
noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace ZC

private def scaleH (b : ℝ) := Real.pi / (4 * b)
private def angleH (b y : ℝ) (z : ℂ) := (scaleH b : ℂ) * (z - atI y)
private def notch (b y : ℝ) (z : ℂ) :=
  Complex.tan (angleH b y z) * Complex.tan (angleH b (-y) z)
private def majorH (b : ℝ) (z : ℂ) :=
  16 * ‖Complex.cos (2 * (scaleH b : ℂ) * z)‖

private lemma angleBound {b : ℝ} (hb : 1 < b) (y : ℝ) {z : ℂ} (hz : |z.re| < b) :
    |(angleH b y z).re| < Real.pi / 4 := by
  have hp : 0 < b := by linarith
  simp only [angleH, atI, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero]
  rw [abs_mul, abs_of_pos (show 0 < scaleH b by unfold scaleH; positivity)]
  refine (mul_lt_mul_of_pos_left hz (show 0 < scaleH b by unfold scaleH; positivity)).trans_eq ?_
  unfold scaleH
  field_simp

private lemma cosLower {z : ℂ} (hz : |z.re| < Real.pi / 4) :
    Real.exp z.im ≤ 4 * ‖Complex.cos z‖ ∧
      Real.exp (-z.im) ≤ 4 * ‖Complex.cos z‖ := by
  have h : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    rw [Complex.cos_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hc : 1/2 ≤ Real.cos z.re := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have hr := hz.trans (show Real.pi / 4 < 1 by linarith [Real.pi_lt_four])
    obtain ⟨hl,hu⟩ := abs_lt.mp hr
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hc (Real.cosh_pos z.im).le
  rw [← h, Real.cosh_eq] at hh
  constructor <;> linarith [Complex.re_le_norm (Complex.cos z),
    Real.exp_pos z.im, Real.exp_pos (-z.im)]

private lemma cosNe {z : ℂ} (hz : |z.re| < Real.pi / 4) : Complex.cos z ≠ 0 := by
  have h := (cosLower hz).1
  exact norm_pos_iff.mp (by linarith [Real.exp_pos z.im])

private lemma tanSmall {z : ℂ} (hz : |z.re| < Real.pi / 4) :
    ‖Complex.tan z‖ ≤ 1 := by
  have h := Complex.cos_add z (conj z)
  rw [Complex.add_conj, Complex.cos_conj, Complex.sin_conj, Complex.mul_conj,
    Complex.mul_conj, ← Complex.ofReal_cos, ← Complex.ofReal_sub,
    Complex.ofReal_inj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  have hn : 0 ≤ Real.cos (2*z.re) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [Complex.tan_eq_sin_div_cos, norm_div, div_le_one (norm_pos_iff.mpr (cosNe hz))]
  nlinarith [norm_nonneg (Complex.cos z), norm_nonneg (Complex.sin z)]

private lemma notchStrip {b : ℝ} (hb : 1 < b) (y : ℝ) : Strip b (notch b y) := by
  intro z hz
  have aux (v : ℝ) : AnalyticAt ℂ (fun w => Complex.tan (angleH b v w)) z := by
    have hs : Differentiable ℂ (fun w => Complex.sin (angleH b v w)) := by
      unfold angleH
      fun_prop
    have hc : Differentiable ℂ (fun w => Complex.cos (angleH b v w)) := by
      unfold angleH
      fun_prop
    exact (hs.analyticAt z).div (hc.analyticAt z) (cosNe (angleBound hb v hz))
  exact (aux y).mul (aux (-y))

private lemma notchSmall {b : ℝ} (hb : 1 < b) (y : ℝ) {z : ℂ} (hz : |z.re| < b) :
    ‖notch b y z‖ ≤ 1 := by
  rw [notch, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (tanSmall (angleBound hb y hz))).trans
    (tanSmall (angleBound hb (-y) hz))

private lemma notchNear {b y : ℝ} (hb : 1 < b) (h2 : b ≤ 2) (hy : 0 < y)
    {z : ℂ} (hz : |z.re| < b) :
    ‖notch b y z - 1‖ ≤ majorH b z * weight y := by
  let u := angleH b y z
  let v := angleH b (-y) z
  have hu : |u.re| < Real.pi/4 := angleBound hb y hz
  have hv : |v.re| < Real.pi/4 := angleBound hb (-y) hz
  have he : 1 - notch b y z = Complex.cos (u + v) / (Complex.cos u * Complex.cos v) := by
    change 1 - Complex.tan u * Complex.tan v = _
    rw [Complex.cos_add, Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos]
    have ha := cosNe hu
    have hd := cosNe hv
    field_simp
  have hs : u + v = 2 * (scaleH b : ℂ) * z := by
    simp only [u,v,angleH,atI,Complex.ofReal_neg]
    ring
  have hp : 0 < b := by linarith
  have hsc : 1/10 ≤ 2 * scaleH b := by
    unfold scaleH
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have him : y/10 ≤ -u.im + v.im := by
    simp [u,v,angleH,atI]
    nlinarith [mul_le_mul_of_nonneg_right hsc hy.le]
  have h := (Real.exp_le_exp.mpr him)
  rw [Real.exp_add] at h
  have hd := h.trans (mul_le_mul (cosLower hu).2 (cosLower hv).1 (Real.exp_pos _).le
    (by positivity))
  rw [norm_sub_rev, he, norm_div, norm_mul, hs, majorH, weight, abs_of_pos hy,
    neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀
      (mul_pos (norm_pos_iff.mpr (cosNe hu)) (norm_pos_iff.mpr (cosNe hv))) (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (Complex.cos (2 * (scaleH b : ℂ) * z)))]

private lemma nearMul {x y : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖x*y-1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  rw [show x*y-1 = (x-1)+x*(y-1) by ring]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

private lemma nearPow {x : ℂ} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖x^n - 1‖ ≤ (n : ℝ) * ‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm ((n:ℝ)*_)]
    exact (nearMul hx).trans (add_le_add le_rfl ih)


private lemma productRegular {b : ℝ} {ι : Type} {u : ι → ℝ} (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i)
    (f : ι → ℂ → ℂ)
    (ha : ∀ i, Strip b (f i))
    (hbound : ∀ i z, |z.re| < b →
      ‖f i z - 1‖ ≤ majorH b z * u i)
    (w : ℂ) (hw : |w.re| < b) :
    AnalyticAt ℂ (fun z => ∏' i, f i z) w ∧ Multipliable (fun i => f i w) := by
  let K := {z : ℂ | |z.re| < b ∧ majorH b z < majorH b w + 1}
  have hc : Continuous (majorH b) := by unfold majorH; fun_prop
  have hK : IsOpen K := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt hc continuous_const)
  have hmem : w ∈ K := ⟨hw, by linarith⟩
  have hdiff : ∀ i, DifferentiableOn ℂ (f i) K :=
    fun i z hz => (ha i z hz.1).differentiableAt.differentiableWithinAt
  have hprod : HasProdLocallyUniformlyOn f (fun z => ∏' i, f i z) K := by
    have h := Summable.hasProdLocallyUniformlyOn_one_add
      (f := fun i z => f i z - 1) hK (hu.mul_left (majorH b w + 1))
      (Eventually.of_forall fun i z hz => (hbound i z hz.1).trans
        (mul_le_mul_of_nonneg_right hz.2.le (hu0 i)))
      (fun i => (hdiff i).continuousOn.sub continuousOn_const)
    simpa only [show ∀ a : ℂ, 1 + (a - 1) = a from fun a => by ring] using h
  refine ⟨?_, (hprod.hasProd hmem).multipliable⟩
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  exact (hprod.differentiableOn (Eventually.of_forall fun _ =>
    DifferentiableOn.fun_finsetProd fun i _ => hdiff i) hK).analyticAt (hK.mem_nhds hmem)


private def factorH {g : ℝ} (b : ℝ) (i : Roots g) (z : ℂ) := notch b i.val z ^ mu i.val

private def chargeH {g : ℝ} (i : Roots g) : ℝ := mu i.val * weight i.val

private lemma chargePos {g : ℝ} (i : Roots g) : 0 ≤ chargeH i := by
  unfold chargeH weight
  positivity

private lemma factorStrip {b g : ℝ} (hb : 1 < b) (i : Roots g) : Strip b (factorH b i) :=
  fun z hz => (notchStrip hb i.val z hz).fun_pow _

private lemma factorNear {b g : ℝ} (hb : 1 < b) (h2 : b ≤ 2) (i : Roots g)
    (z : ℂ) (hz : |z.re| < b) : ‖factorH b i z - 1‖ ≤ majorH b z * chargeH i := by
  refine (nearPow (notchSmall hb i.val hz) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (notchNear hb h2 i.property.1.1 hz)
    (Nat.cast_nonneg _)).trans ?_
  unfold chargeH
  exact le_of_eq (mul_left_comm _ _ _)

private lemma factorEven {b g : ℝ} (i : Roots g) (z : ℂ) :
    factorH b i (-z) = factorH b i z := by
  have he (y : ℝ) : angleH b y (-z) = -angleH b (-y) z := by
    simp only [angleH,atI,Complex.ofReal_neg]
    ring
  simp only [factorH, notch, he, neg_neg, Complex.tan_neg, neg_mul_neg, mul_comm]

private lemma factorConj {b g : ℝ} (i : Roots g) (z : ℂ) :
    factorH b i (conj z) = conj (factorH b i z) := by
  have he (y : ℝ) : angleH b y (conj z) = conj (angleH b (-y) z) := by
    simp [angleH,atI,sub_eq_add_neg]
  simp only [factorH, notch, he, neg_neg, Complex.tan_conj, map_pow, map_mul, mul_comm]

private lemma tanhAbs (x : ℝ) : |Real.tanh x| = Real.tanh |x| := by
  have hn (v : ℝ) (hv : 0 ≤ v) : 0 ≤ Real.tanh v := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hv) (Real.cosh_pos _).le
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (hn x hx)]
  · have h := hn (-x) (by linarith)
    rw [Real.tanh_neg] at h
    rw [abs_of_nonpos hx, Real.tanh_neg, abs_of_nonpos (by linarith : Real.tanh x ≤ 0)]

private lemma factorEval {b g : ℝ} (hb : 1 < b) (hg : hit g) (i : Roots g) :
    ‖factorH b i (atI g)‖ = pair b g i.val := by
  have hp : 0 < b := by linarith
  have he (y : ℝ) : ‖Complex.tan (angleH b y (atI g))‖ =
      Real.tanh (Real.pi * |g-y| / (4*b)) := by
    have ha : angleH b y (atI g) = ((scaleH b * (g-y) : ℝ) : ℂ) * Complex.I := by
      unfold angleH atI
      push_cast
      ring
    rw [ha, Complex.tan_mul_I, ← Complex.ofReal_tanh, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, tanhAbs, abs_mul,
      abs_of_pos (show 0 < scaleH b by unfold scaleH; positivity)]
    unfold scaleH
    congr 1
    ring
  rw [factorH, norm_pow, notch, norm_mul, he, he, sub_neg_eq_add,
    abs_of_pos (add_pos hg.1 i.property.1.1), pair]

private def rawH (b g : ℝ) (z : ℂ) := ∏' i : Roots g, factorH b i z

private lemma rawDiv {b g : ℝ} (hb : 1 < b) (h2 : b ≤ 2)
    (hs : Summable (fun i : Roots g => chargeH i)) (s : Roots g) :
    divAt (rawH b g) (atI s.val) (mu s.val) := by
  classical
  let f := fun i : Roots g => fun z : ℂ => if i = s then 1 else factorH b i z
  have hf (i : Roots g) : Strip b (f i) := by
    by_cases hi : i = s
    · simp only [f, ite_eq_left hi]
      exact fun _ _ => analyticAt_const
    · simp only [f, ite_eq_right hi]
      exact factorStrip hb i
  have hn (i : Roots g) (z : ℂ) (hz : |z.re| < b) :
      ‖f i z - 1‖ ≤ majorH b z * chargeH i := by
    dsimp [f]
    split
    · rw [sub_self, norm_zero]
      exact mul_nonneg (by unfold majorH; positivity) (chargePos i)
    · exact factorNear hb h2 i z hz
  have reg := productRegular hs chargePos f hf hn
  have hm : |(atI s.val).re| < b := by simp [atI]; linarith
  have hzero : notch b s.val (atI s.val) = 0 := by simp [notch, angleH]
  refine ⟨fun z => dslope (notch b s.val) (atI s.val) z ^ mu s.val * (∏' i, f i z),
    (((notchStrip hb s.val _ hm).dslope _).fun_pow _).mul (reg _ hm).1, ?_⟩
  filter_upwards [(isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hm] with z hz
  have hupdate : Function.update (fun i => factorH b i z) s 1 = fun i => f i z := by
    funext i
    by_cases hi : i = s <;> simp [f, hi]
  have hp : Multipliable (Function.update (fun i => factorH b i z) s 1) := by
    rw [hupdate]
    exact (reg z hz).2
  have hsplit : rawH b g z = factorH b s z * ∏' i, f i z :=
    Multipliable.tprod_eq_mul_tprod_ite' s hp
  rw [hsplit, factorH, ← mul_assoc, ← mul_pow]
  have he := sub_smul_dslope (notch b s.val) (atI s.val) z
  rw [hzero, sub_zero, smul_eq_mul] at he
  rw [he]

theorem filterH {b g : ℝ} (hb : 1 < b) (h2 : b ≤ 2) (hg : hit g)
    (hs : Summable (fun y : Roots g => (mu y.val : ℝ) * weight y.val)) :
    ∃ P : ℂ → ℂ, Strip b P ∧ RealEven b P ∧ (∀ z : ℂ, |z.re| < b → ‖P z‖ ≤ 1) ∧
      ‖P (atI g)‖ = full b g ∧ ∀ y, hit y → y ≠ g → divAt P (atI y) (mu y) := by
  have reg := productRegular (u := fun i : Roots g => chargeH i) hs chargePos (factorH b)
    (factorStrip hb) (factorNear hb h2)
  refine ⟨rawH b g, fun z hz => (reg z hz).1, ⟨?_, ?_⟩, ?_, ?_,
    fun y hy hn => rawDiv hb h2 hs ⟨y,hy,hn⟩⟩
  · intro z _
    simp only [rawH, factorEven]
  · intro z hz
    change rawH b g (conj z) = conj (rawH b g z)
    have ht := ((reg z hz).2.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).tprod_eq
    simpa only [rawH, factorConj, Function.comp_apply] using ht
  · intro z hz
    have ht : Tendsto (fun s : Finset (Roots g) => ∏ i ∈ s, factorH b i z)
        atTop (𝓝 (rawH b g z)) := (reg z hz).2.hasProd
    apply le_of_tendsto ht.norm
    refine Eventually.of_forall fun s => ?_
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by
      rw [factorH, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (notchSmall hb i.val hz))
  · have hm : |(atI g).re| < b := by simp [atI]; linarith
    have hn := (reg _ hm).2.hasProd.norm.tprod_eq.symm
    simpa only [rawH, full, factorEval hb hg] using hn

end ZC
