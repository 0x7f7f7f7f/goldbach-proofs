import Conjectures.TriangleLogSaving.Rv03.WindowDefs

/- Clipped trigonometric profiles and the one-dimensional estimate are
   adapted from Conjectures.TriangleLogSaving.SM12.Weight. We keep each
   scale outside its differentiability bound to obtain a single constant. -/
noncomputable section
namespace TriangleRv03
open Set Filter
open scoped ComplexConjugate

private def bell (x : ℝ) := if |x| < 1 then Real.cos (Real.pi*x/2)^2 else 0
private def clip (lo hi x : ℝ) := max lo (min hi x)

private theorem clip_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clip lo hi x ∈ Icc lo hi := by
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem clip_eq {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : clip lo hi x = x := by
  simp [clip, min_eq_right hx.2, max_eq_right hx.1]

private theorem clip_lo {lo hi x : ℝ} (h : lo ≤ hi) (hx : x ≤ lo) : clip lo hi x = lo := by
  simp [clip, min_eq_right (hx.trans h), max_eq_left hx]

private theorem clip_hi {lo hi x : ℝ} (h : lo ≤ hi) (hx : hi ≤ x) : clip lo hi x = hi := by
  simp [clip, min_eq_left hx, max_eq_right h]

private theorem clip_lip (lo hi : ℝ) : LipschitzWith 1 (clip lo hi) := by
  exact ((LipschitzWith.id.const_min hi).const_max lo)

private theorem clip_deriv {lo hi : ℝ} (hlt : lo < hi) {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hlo : F' lo = 0) (hhi : F' hi = 0) (x : ℝ) :
    HasDerivAt (fun y => F (clip lo hi y)) (F' (clip lo hi x)) x := by
  rcases lt_trichotomy x lo with hx | he | hx
  · rw [clip_lo hlt.le hx.le, hlo]
    apply (hasDerivAt_const x (F lo)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [clip_lo hlt.le (mem_Iio.mp hy).le]
  · subst x
    rw [clip_lo hlt.le le_rfl, hlo]
    have h₁ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Iic lo) lo := by
      apply (hasDerivAt_const lo (F lo)).hasDerivWithinAt.congr
      · intro y hy
        rw [clip_lo hlt.le (mem_Iic.mp hy)]
      · rw [clip_lo hlt.le le_rfl]
    have h₂ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Icc lo hi) lo := by
      have hf := hF lo
      rw [hlo] at hf
      apply hf.hasDerivWithinAt.congr
      · intro y hy
        rw [clip_eq hy]
      · rw [clip_lo hlt.le le_rfl]
    exact (h₁.union h₂).hasDerivAt (by
      rw [show Iic lo ∪ Icc lo hi = Iic hi by
        ext y; simp only [mem_union, mem_Icc, mem_Iic]; constructor
        · rintro (hy | hy)
          · exact hy.trans hlt.le
          · exact hy.2
        · intro hy
          rcases le_total y lo with hy' | hy'
          · exact Or.inl hy'
          · exact Or.inr ⟨hy', hy⟩]
      exact Iic_mem_nhds hlt)
  · rcases lt_trichotomy x hi with hx' | he | hx'
    · rw [clip_eq ⟨hx.le, hx'.le⟩]
      apply (hF x).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hx hx'] with y hy
      rw [clip_eq ⟨hy.1.le, hy.2.le⟩]
    · subst x
      rw [clip_hi hlt.le le_rfl, hhi]
      have h₁ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Ici hi) hi := by
        apply (hasDerivAt_const hi (F hi)).hasDerivWithinAt.congr
        · intro y hy
          rw [clip_hi hlt.le (mem_Ici.mp hy)]
        · rw [clip_hi hlt.le le_rfl]
      have h₂ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Icc lo hi) hi := by
        have hf := hF hi
        rw [hhi] at hf
        apply hf.hasDerivWithinAt.congr
        · intro y hy
          rw [clip_eq hy]
        · rw [clip_hi hlt.le le_rfl]
      exact (h₁.union h₂).hasDerivAt (by
        rw [show Ici hi ∪ Icc lo hi = Ici lo by
          ext y; simp only [mem_union, mem_Icc, mem_Ici]; constructor
          · rintro (hy | hy)
            · exact hlt.le.trans hy
            · exact hy.1
          · intro hy
            rcases le_total hi y with hy' | hy'
            · exact Or.inl hy'
            · exact Or.inr ⟨hy, hy'⟩]
        exact Ici_mem_nhds hlt)
    · rw [clip_hi hlt.le hx'.le, hhi]
      apply (hasDerivAt_const x (F hi)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx'] with y hy
      rw [clip_hi hlt.le (mem_Ioi.mp hy).le]

private def trig (x : ℝ) := (Real.cos (Real.pi*x/2))^2
private def dtrig (x : ℝ) :=
  2 * Real.cos (Real.pi*x/2) * (-Real.sin (Real.pi*x/2) * (Real.pi/2))

private theorem trig_deriv (x : ℝ) : HasDerivAt trig (dtrig x) x := by
  have h₀ : HasDerivAt (fun t : ℝ => Real.pi*t/2) (Real.pi/2) x := by
    simpa using (((hasDerivAt_id x).const_mul Real.pi).div_const 2)
  have hc : HasDerivAt (fun t : ℝ => Real.cos (Real.pi*t/2))
      (-Real.sin (Real.pi*x/2) * (Real.pi/2)) x :=
    by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi*x/2)).comp x h₀
  convert hc.pow 2 using 1
  · rfl
  · simp [dtrig]

private theorem trig_zero_neg : trig (-1) = 0 := by
  unfold trig
  rw [show Real.pi * (-1)/2 = -(Real.pi/2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  norm_num

private theorem trig_zero_pos : trig 1 = 0 := by simp [trig]


private theorem bell_eq (x : ℝ) : bell x = trig (clip (-1) 1 x) := by
  by_cases hx : |x| < 1
  · have ⟨hl, hr⟩ := abs_lt.mp hx
    rw [clip_eq ⟨hl.le, hr.le⟩]
    simp [bell, hx, trig]
  · rw [bell, ite_eq_right hx]
    rcases le_or_gt x (-1) with h | h
    · rw [clip_lo (by norm_num) h, trig_zero_neg]
    · have hr : 1 ≤ x := le_of_not_gt fun he => hx (abs_lt.mpr ⟨h, he⟩)
      rw [clip_hi (by norm_num) hr, trig_zero_pos]

private def edge (x : ℝ) := trig (clip 0 1 x)

private theorem edge_left {x : ℝ} (hx : x ≤ 0) : edge x = 1 := by
  rw [edge, clip_lo (by norm_num) hx]
  simp [trig]

private theorem cut_one (x : ℝ) : cut x = edge (|x| - 1) := by
  unfold cut
  split
  · rename_i hx
    exact (edge_left (by linarith : |x| - 1 ≤ 0)).symm
  · rename_i hx
    split
    · rename_i hh
      rw [edge, clip_eq (show |x|-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith, by linarith⟩)]
      rfl
    · rename_i hh
      rw [edge, clip_hi (by norm_num) (by linarith), trig_zero_pos]

private theorem cut_factor (x : ℝ) :
    cut x = edge (-1 + 1*x) * edge (-1 + (-1)*x) := by
  rw [cut_one]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, edge_left (by linarith : -1 + (-1)*x ≤ 0), mul_one]
    congr 1
    ring
  · rw [abs_of_nonpos h, edge_left (by linarith : -1 + 1*x ≤ 0), one_mul]
    congr 1
    ring

private theorem dtrig_neg : dtrig (-1) = 0 := by
  unfold dtrig
  rw [show Real.pi * (-1)/2 = -(Real.pi/2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  ring

private theorem dtrig_zero : dtrig 0 = 0 := by simp [dtrig]
private theorem dtrig_one : dtrig 1 = 0 := by simp [dtrig]

private def Dreg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ (∀ x, DifferentiableAt ℝ f x) ∧
    (∀ x, ‖f x‖ ≤ K) ∧ (∀ x, ‖deriv f x‖ ≤ K) ∧
    ∀ x y, ‖deriv f x - deriv f y‖ ≤ K * |x-y|

private theorem Dreg.lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {K : ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hK : ∀ x, ‖deriv f x‖ ≤ K) (x y : ℝ) :
    ‖f x - f y‖ ≤ K * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun z _ => hf z) (fun z _ => hK z) (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ y) (mem_univ x))

private theorem Dreg.affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Dreg f) (s a : ℝ) :
    Dreg (fun t => f (a+s*t)) := by
  rcases hf with ⟨K,hK,hd,hb,hb',hl⟩
  have hder (x : ℝ) :
      HasDerivAt (fun t => f (a+s*t)) (s • deriv f (a+s*x)) x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hd (a+s*x)).hasDerivAt.scomp x (((hasDerivAt_id x).const_mul s).const_add a)
  have h₁ := mul_nonneg hK (abs_nonneg s)
  have h₂ := mul_nonneg hK (sq_nonneg (|s|))
  refine ⟨K*(1+|s|)^2, by positivity, fun x => (hder x).differentiableAt,
    ?_, ?_, ?_⟩
  · intro x
    exact (hb _).trans (by nlinarith)
  · intro x
    rw [(hder x).deriv, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |s| *K := mul_le_mul_of_nonneg_left (hb' _) (abs_nonneg _)
      _ ≤ _ := by nlinarith
  · intro x y
    rw [(hder x).deriv, (hder y).deriv, ← smul_sub, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |s| *(K* |(a+s*x)-(a+s*y)|) :=
        mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _)
      _ = (K* |s| ^2)* |x-y| := by
        rw [show a+s*x-(a+s*y) = s*(x-y) by ring, abs_mul]
        ring
      _ ≤ _ := by
        gcongr
        nlinarith [abs_nonneg s, mul_nonneg hK (abs_nonneg s)]

private theorem Dreg.mul
    {f g₀ : ℝ → ℝ} (hf : Dreg f) (hg : Dreg g₀) :
    Dreg (fun t => f t * g₀ t) := by
  rcases hf with ⟨K,hK,hdf,hf₀,hf₁,hf₂⟩
  rcases hg with ⟨J,hJ,hdg,hg₀,hg₁,hg₂⟩
  have hder (x : ℝ) :
      HasDerivAt (fun t => f t * g₀ t) (deriv f x * g₀ x + f x * deriv g₀ x) x :=
    (hdf x).hasDerivAt.mul (hdg x).hasDerivAt
  refine ⟨4*K*J, by positivity, fun x => (hder x).differentiableAt, ?_, ?_, ?_⟩
  · intro x
    exact ((norm_mul_le _ _).trans (mul_le_mul (hf₀ x) (hg₀ x) (norm_nonneg _) hK)).trans
      (by nlinarith [mul_nonneg hK hJ])
  · intro x
    rw [(hder x).deriv]
    have hfirst := (norm_mul_le (deriv f x) (g₀ x)).trans
      (mul_le_mul (hf₁ x) (hg₀ x) (norm_nonneg _) hK)
    have hsecond := (norm_mul_le (f x) (deriv g₀ x)).trans
      (mul_le_mul (hf₀ x) (hg₁ x) (norm_nonneg _) hK)
    exact (norm_add_le _ _).trans (by nlinarith)
  · intro x y
    rw [(hder x).deriv, (hder y).deriv]
    have h₁ : ‖deriv f x * g₀ x - deriv f y * g₀ y‖ ≤ 2*K*J* |x-y| := by
      rw [show deriv f x * g₀ x - deriv f y * g₀ y =
        (deriv f x - deriv f y)*g₀ x + deriv f y*(g₀ x-g₀ y) by ring]
      have hA := (norm_mul_le (deriv f x - deriv f y) (g₀ x)).trans
        (mul_le_mul (hf₂ x y) (hg₀ x) (norm_nonneg _) (by positivity))
      have hB := (norm_mul_le (deriv f y) (g₀ x-g₀ y)).trans
        (mul_le_mul (hf₁ y) (Dreg.lip hdg hg₁ x y) (norm_nonneg _) hK)
      exact (norm_add_le _ _).trans (by linarith)
    have h₂ : ‖f x * deriv g₀ x - f y * deriv g₀ y‖ ≤ 2*K*J* |x-y| := by
      rw [show f x * deriv g₀ x - f y * deriv g₀ y =
        (f x-f y)*deriv g₀ x + f y*(deriv g₀ x-deriv g₀ y) by ring]
      have hA := (norm_mul_le (f x-f y) (deriv g₀ x)).trans
        (mul_le_mul (Dreg.lip hdf hf₁ x y) (hg₁ x) (norm_nonneg _) (by positivity))
      have hB := (norm_mul_le (f y) (deriv g₀ x-deriv g₀ y)).trans
        (mul_le_mul (hf₀ y) (hg₂ x y) (norm_nonneg _) hK)
      exact (norm_add_le _ _).trans (by linarith)
    rw [show deriv f x * g₀ x + f x * deriv g₀ x -
      (deriv f y * g₀ y + f y * deriv g₀ y) =
      (deriv f x * g₀ x - deriv f y * g₀ y) +
        (f x * deriv g₀ x - f y * deriv g₀ y) by ring]
    exact (norm_add_le _ _).trans (by linarith)


private theorem dtrig_eq (x : ℝ) : dtrig x = -(Real.pi/2)*Real.sin (Real.pi*x) := by
  rw [show Real.pi*x = 2*(Real.pi*x/2) by ring, Real.sin_two_mul]
  unfold dtrig
  ring

private theorem Dreg.trigClip {lo hi : ℝ} (hlt : lo < hi)
    (hlo : dtrig lo = 0) (hhi : dtrig hi = 0) :
    Dreg (fun x => trig (clip lo hi x)) := by
  have hd := clip_deriv hlt trig_deriv hlo hhi
  refine ⟨16, by norm_num, fun x => (hd x).differentiableAt, ?_, ?_, ?_⟩
  · intro x
    change ‖Real.cos (Real.pi*clip lo hi x/2)^2‖ ≤ 16
    rw [Real.norm_eq_abs, abs_pow]
    have hc := Real.abs_cos_le_one (Real.pi*clip lo hi x/2)
    nlinarith [abs_nonneg (Real.cos (Real.pi*clip lo hi x/2))]
  · intro x
    rw [(hd x).deriv, dtrig_eq, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    have hs := Real.abs_sin_le_one (Real.pi*clip lo hi x)
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.pi/2), Real.pi_lt_four]
  · intro x y
    rw [(hd x).deriv, (hd y).deriv, dtrig_eq, dtrig_eq, ← mul_sub, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    have hc : |clip lo hi x - clip lo hi y| ≤ |x-y| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (clip_lip lo hi).dist_le_mul x y
    calc
      _ ≤ (Real.pi/2)* |Real.pi*clip lo hi x - Real.pi*clip lo hi y| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by positivity)
      _ = (Real.pi^2/2)* |clip lo hi x-clip lo hi y| := by
        rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
        ring
      _ ≤ 16* |x-y| := by
        exact mul_le_mul (by nlinarith [Real.pi_lt_four, Real.pi_pos]) hc (abs_nonneg _) (by norm_num)


private theorem Dreg.bell_reg : Dreg bell := by
  rw [show bell = fun y => trig (clip (-1) 1 y) from funext bell_eq]
  exact Dreg.trigClip (by norm_num) dtrig_neg dtrig_one

private theorem Dreg.cut_reg : Dreg cut := by
  have he : Dreg edge := Dreg.trigClip (by norm_num) dtrig_zero dtrig_one
  rw [show cut = fun x => edge (-1 + 1*x) * edge (-1 + (-1)*x) from funext cut_factor]
  exact (he.affine 1 (-1)).mul (he.affine (-1) (-1))

theorem cut_continuous : Continuous cut := by
  obtain ⟨_, _, hd, _⟩ := Dreg.cut_reg
  exact continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt

private theorem Dreg.smoothCompact {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) : Dreg f := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdd : ContDiff ℝ 0 (deriv (deriv f)) := hd.deriv'
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := hs.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨E, hE⟩ := hs.deriv.deriv.exists_bound_of_continuous hdd.continuous
  have hC₀ := (norm_nonneg (f 0)).trans (hC 0)
  have hD₀ := (norm_nonneg (deriv f 0)).trans (hD 0)
  have hE₀ := (norm_nonneg (deriv (deriv f) 0)).trans (hE 0)
  have hdiff := hf.differentiable (by norm_num)
  have hdiff' := hd.differentiable (by norm_num)
  refine ⟨C+D+E, by positivity, hdiff, fun x => (hC x).trans (by linarith),
    fun x => (hD x).trans (by linarith), fun x y => ?_⟩
  exact (Dreg.lip hdiff' hE x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))


private def atten (x : ℝ) := cut x * Real.exp (-x)

private theorem Dreg.atten_reg : Dreg atten := by
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun x => Real.exp (-x) * b x
  have hf : Dreg f :=
    Dreg.smoothCompact ((Real.contDiff_exp.comp contDiff_id.neg).mul b.contDiff)
      b.hasCompactSupport.mul_left
  have he : atten = fun x => cut x * f x := by
    funext x
    by_cases hx : |x| ≤ 2
    · have hb : b x = 1 :=
        b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b] using hx)
      simp only [atten, f, hb, mul_one]
    · have hz : cut x = 0 := by
        simp [cut, show ¬ |x| ≤ 1 by linarith, show ¬ |x| < 2 by linarith]
      simp [atten, hz]
  rw [he]
  exact Dreg.cut_reg.mul hf

private theorem Dreg.ofReal {f : ℝ → ℝ} (hf : Dreg f) :
    Dreg (fun x => (f x : ℂ)) := by
  rcases hf with ⟨K,hK,hd,hb,hb',hl⟩
  have hder (x : ℝ) :
      HasDerivAt (fun t => (f t : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
    (hd x).hasDerivAt.ofReal_comp
  refine ⟨K,hK,fun x => (hder x).differentiableAt, ?_, ?_, ?_⟩
  · intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x
  · intro x
    rw [(hder x).deriv, Complex.norm_real]
    exact hb' x
  · intro x y
    rw [(hder x).deriv, (hder y).deriv, ← Complex.ofReal_sub, Complex.norm_real]
    exact hl x y

private theorem Dreg.phase : Dreg (fun x : ℝ => Complex.exp (Complex.I*(x:ℂ))) := by
  let E := fun x : ℝ => Complex.exp (Complex.I*(x:ℂ))
  have hd (x : ℝ) : HasDerivAt E (E x * Complex.I) x := by
    simpa [E] using (((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).cexp)
  have hb (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal x
  have hb' (x : ℝ) : ‖deriv E x‖ ≤ 1 := by
    rw [(hd x).deriv, norm_mul, hb, Complex.norm_I, one_mul]
  refine ⟨1,zero_le_one,fun x => (hd x).differentiableAt,fun x => (hb x).le,hb',fun x y => ?_⟩
  rw [(hd x).deriv, (hd y).deriv, ← sub_mul, norm_mul, Complex.norm_I, mul_one]
  exact Dreg.lip (fun x => (hd x).differentiableAt) hb' x y


private theorem central_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ x, DifferentiableAt ℝ f x)
    (hl : ∀ x y, ‖deriv f x - deriv f y‖ ≤ K * |x-y|) (x d : ℝ) :
    ‖f (x+d) + f (x-d) - (2:ℝ) • f x‖ ≤ 2*K* |d| ^2 := by
  let F : ℝ → E := fun t => f (x+d*t) + f (x+(-d)*t)
  have hder (t : ℝ) :
      HasDerivAt F (d • (deriv f (x+d*t) - deriv f (x+(-d)*t))) t := by
    have hp := (hd (x+d*t)).hasDerivAt.scomp t (((hasDerivAt_id t).const_mul d).const_add x)
    have hm := (hd (x+(-d)*t)).hasDerivAt.scomp t
      (((hasDerivAt_id t).const_mul (-d)).const_add x)
    rw [smul_sub, sub_eq_add_neg]
    simpa only [F, Function.comp_def, id_eq, mul_one, neg_smul, Pi.add_def] using hp.add hm
  have hf := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hder t).hasDerivWithinAt)
    (C := 2*K* |d| ^2) (by
      intro t ht
      rw [norm_smul, Real.norm_eq_abs]
      have ht₀ := ht.1
      have ht₁ := ht.2
      calc
        _ ≤ |d| *(K* |(x+d*t)-(x+(-d)*t)|) :=
          mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _)
        _ = (2*K* |d| ^2)*t := by
          rw [show x+d*t-(x+(-d)*t) = 2*d*t by ring, abs_mul, abs_mul, abs_of_nonneg ht₀,
            abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ht₁.le)
  simpa [F, sub_eq_add_neg, two_smul] using hf


/-- The argument of a real profile has a symmetric increment bounded by L. -/
private def Axial (L : ℝ) (p : ℂ → ℝ) : Prop :=
  Continuous p ∧ ∀ z u, ∃ d : ℝ, |d| ≤ L * ‖u‖ ∧
    p (z+u) = p z + d ∧ p (z-u) = p z - d

/-- The three bounds carry respectively zero, one and two scale factors. -/
private structure WindowReg (L A : ℝ) (f : ℂ → ℂ) : Prop where
  nn : 0 ≤ A
  cont : Continuous f
  size : ∀ z, ‖f z‖ ≤ A
  step : ∀ z u, ‖f (z+u) - f z‖ ≤ A * (L * ‖u‖)
  diff : ∀ z u, ‖f (z+u) + f (z-u) - 2*f z‖ ≤ A * (L * ‖u‖)^2

private theorem Dreg.scaled {f : ℝ → ℂ} (hf : Dreg f) :
    ∃ A : ℝ, ∀ (L : ℝ) (p : ℂ → ℝ), Axial L p → WindowReg L A (fun z => f (p z)) := by
  obtain ⟨C, hC, hd, hb, hv, hl⟩ := hf
  refine ⟨2*C, ?_⟩
  intro L p hp
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine ⟨by positivity, hc.comp hp.1, fun z => (hb _).trans (by linarith), ?_, ?_⟩
  · intro z u
    obtain ⟨d,hv',h₁,_⟩ := hp.2 z u
    rw [h₁]
    have hh := Dreg.lip hd hv (p z + d) (p z)
    rw [add_sub_cancel_left] at hh
    exact hh.trans (mul_le_mul (by linarith) hv' (abs_nonneg _) (by positivity))
  · intro z u
    obtain ⟨d,hv',h₁,h₂⟩ := hp.2 z u
    rw [h₁,h₂]
    have hh := central_bound hC hd hl (p z) d
    rw [two_smul, ← two_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hv' 2) (by positivity))

namespace WindowReg

variable {L A B : ℝ} {f g : ℂ → ℂ}

private theorem back (h : WindowReg L A f) (z u : ℂ) :
    ‖f (z-u) - f z‖ ≤ A * (L * ‖u‖) := by
  simpa only [sub_eq_add_neg, norm_neg] using h.step z (-u)

private theorem mul (hf : WindowReg L A f) (hg : WindowReg L B g) (hL : 0 ≤ L) :
    WindowReg L (4*A*B) (fun z => f z * g z) := by
  have hA := hf.nn
  have hB := hg.nn
  refine ⟨by positivity, hf.cont.mul hg.cont, ?_, ?_, ?_⟩
  · intro z
    rw [norm_mul]
    exact (mul_le_mul (hf.size _) (hg.size _) (norm_nonneg _) hA).trans
      (by nlinarith only [mul_nonneg hA hB])
  · intro z u
    rw [show f (z+u) * g (z+u) - f z * g z =
      (f (z+u) - f z) * g (z+u) + f z * (g (z+u) - g z) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    refine (add_le_add
      (mul_le_mul (hf.step z u) (hg.size _) (norm_nonneg _) (by positivity))
      (mul_le_mul (hf.size z) (hg.step z u) (norm_nonneg _) hA)).trans ?_
    linarith only [show 0 ≤ A*B*(L*‖u‖) by positivity]
  · intro z u
    let U := (f (z+u) + f (z-u) - 2*f z) * g z
    let V := f z * (g (z+u) + g (z-u) - 2*g z)
    let P := (f (z+u) - f z) * (g (z+u) - g z)
    let Q := (f (z-u) - f z) * (g (z-u) - g z)
    have hu : ‖U‖ ≤ (A*(L*‖u‖)^2)*B := by
      unfold U
      rw [norm_mul]
      exact mul_le_mul (hf.diff z u) (hg.size z) (norm_nonneg _) (by positivity)
    have hv : ‖V‖ ≤ A*(B*(L*‖u‖)^2) := by
      unfold V
      rw [norm_mul]
      exact mul_le_mul (hf.size z) (hg.diff z u) (norm_nonneg _) hA
    have hp : ‖P‖ ≤ (A*(L*‖u‖))*(B*(L*‖u‖)) := by
      unfold P
      rw [norm_mul]
      exact mul_le_mul (hf.step z u) (hg.step z u) (norm_nonneg _) (by positivity)
    have hq : ‖Q‖ ≤ (A*(L*‖u‖))*(B*(L*‖u‖)) := by
      unfold Q
      rw [norm_mul]
      exact mul_le_mul (hf.back z u) (hg.back z u) (norm_nonneg _) (by positivity)
    rw [show f (z+u)*g (z+u) + f (z-u)*g (z-u) - 2*(f z*g z) =
      (U+V)+(P+Q) by unfold U V P Q; ring]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le U V).trans (add_le_add hu hv))
      ((norm_add_le P Q).trans (add_le_add hp hq))).trans_eq (by ring))

private theorem bar (hf : WindowReg L A f) :
    WindowReg L A (fun z => conj (f z)) := by
  refine ⟨hf.nn, continuous_star.comp hf.cont, ?_, ?_, ?_⟩
  · intro z
    simpa only [Complex.norm_conj] using hf.size z
  · intro z u
    rw [← map_sub, Complex.norm_conj]
    exact hf.step z u
  · intro z u
    have hh := hf.diff z u
    simpa only [map_sub, map_add, map_mul, map_ofNat] using
      (show ‖conj (f (z+u) + f (z-u) - 2*f z)‖ ≤ _ by rw [Complex.norm_conj]; exact hh)

private theorem finish (hf : WindowReg L A f) (hle : A ≤ B) :
    diffBound (B * L^2) f := by
  refine ⟨hf.cont, ?_⟩
  intro z u _
  refine (hf.diff z u).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (sq_nonneg _)

end WindowReg

private theorem axial_horiz {a L : ℝ} (c : ℝ) (ha : 4 ≤ a) (hL : 100 ≤ L) :
    Axial L (fun z => (z.re-c)/a) := by
  have hap : 0 < a := by linarith
  refine ⟨(Complex.continuous_re.sub continuous_const).div_const a, ?_⟩
  intro z u
  refine ⟨u.re/a, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hap]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans
      ((Complex.abs_re_le_norm u).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))
  · simp only [Complex.add_re]
    ring
  · simp only [Complex.sub_re]
    ring

private theorem axial_phase {L : ℝ} (hL : 0 ≤ L) :
    Axial L (fun z => L*z.re) := by
  refine ⟨continuous_const.mul Complex.continuous_re, ?_⟩
  intro z u
  refine ⟨L*u.re, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) hL
  · simp only [Complex.add_re, mul_add]
  · simp only [Complex.sub_re, mul_sub]

private theorem axial_vert {L s : ℝ} (hs : 0 ≤ s) (hu : s ≤ L) :
    Axial L (fun z => s*z.im) := by
  refine ⟨continuous_const.mul Complex.continuous_im, ?_⟩
  intro z u
  refine ⟨s*u.im, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul hu (Complex.abs_im_le_norm u) (abs_nonneg _) (hs.trans hu)
  · simp only [Complex.add_im, mul_add]
  · simp only [Complex.sub_im, mul_sub]

private theorem exp_split (z : ℂ) (L : ℝ) :
    Complex.exp (Complex.I * L * z) =
    Complex.exp (Complex.I * ((L*z.re : ℝ) : ℂ)) * (Real.exp (-(L*z.im)) : ℂ) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

theorem window_diff :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : ℕ) (t E L : ℝ) (j : ℕ),
    1000 ≤ K → 4 ≤ E/K → E/K ≤ 16 → 100 ≤ L → j < K →
    diffBound (A * L^2) (wt K t E L j) ∧
    diffBound (A * L^2) (wtSq K t E L j) ∧
    diffBound (A * L^2) (dome K t E L j) := by
  obtain ⟨G,hg⟩ := Dreg.bell_reg.ofReal.scaled
  obtain ⟨V,hv⟩ := Dreg.atten_reg.ofReal.scaled
  obtain ⟨P,hp⟩ := Dreg.phase.scaled
  obtain ⟨C,hc⟩ := Dreg.cut_reg.ofReal.scaled
  let A := 4 * (4*G*V) * P
  let B := 4 * A * A
  let D := 4 * C * C
  refine ⟨max 1 (max A (max B D)), le_max_left _ _, ?_⟩
  intro K t E L j _ ha _ hL _
  let a := E / K
  let c := t + ((j:ℝ) + 1/2)*a
  have hl : 0 ≤ L := by linarith
  have hx := axial_horiz c ha hL
  have hy := axial_vert hl le_rfl
  have hw : WindowReg L A (wt K t E L j) := by
    have he : wt K t E L j = fun z =>
        (bell ((z.re - c)/a) : ℂ) * (atten (L*z.im) : ℂ) *
        Complex.exp (Complex.I * ((L*z.re:ℝ):ℂ)) := by
      funext z
      simp only [wt, a, c, bell, atten, exp_split z L, Complex.ofReal_mul]
      ring
    rw [he]
    exact ((hg L _ hx).mul (hv L _ hy) hl).mul (hp L _ (axial_phase hl)) hl
  have hs : WindowReg L B (wtSq K t E L j) := by
    have he : wtSq K t E L j = fun z => wt K t E L j z * conj (wt K t E L j z) := by
      funext z
      rw [wtSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [he]
    exact hw.mul hw.bar hl
  have hd : WindowReg L D (dome K t E L j) := by
    have he : dome K t E L j = fun z =>
        (cut ((z.re-c)/a) : ℂ) * (cut ((L/2)*z.im) : ℂ) := by
      funext z
      simp only [dome, a, c, Complex.ofReal_mul, show L*z.im/2 = L/2*z.im by ring]
    rw [he]
    exact (hc L _ hx).mul (hc L _ (axial_vert (s := L/2) (by linarith) (by linarith))) hl
  exact ⟨hw.finish ((le_max_left A _).trans (le_max_right _ _)),
    hs.finish (((le_max_left B D).trans (le_max_right A _)).trans (le_max_right _ _)),
    hd.finish (((le_max_right B D).trans (le_max_right A _)).trans (le_max_right _ _))⟩

end TriangleRv03
