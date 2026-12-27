import Conjectures.TriangleLogSaving.Ze01.Defs

/- Local bilateral differentiation. The domination argument follows
from the Za01.Laplace.Result proof by xiao-qiu-qiu, on smaller discs inside the strip. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace ZE

private def row (f : ℝ → ℝ) (j : ℕ) (z : ℂ) (x : ℝ) :=
  (x:ℂ)^j * Complex.exp (z*x) * f x

private lemma etInt : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]
  norm_num

private lemma dom {a C : ℝ} {f : ℝ → ℝ} (_hc : 0 < C)
    (hb : ∀ x : ℝ, |f x| ≤ C * Real.exp (-(a*|x|)))
    {z : ℂ} (hz : |z.re| < a-1) (j : ℕ) (x : ℝ) :
    ‖row f j z x‖ ≤ (2^j * (j.factorial : ℝ) * C) * Real.exp (-|x/2|) := by
  have hre : (z*(x:ℂ)).re ≤ (a-1)*|x| := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact (le_abs_self _).trans ((abs_mul z.re x).le.trans
      (mul_le_mul_of_nonneg_right hz.le (abs_nonneg _)))
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hp := Real.pow_div_factorial_le_exp (x := |x|/2) (by positivity) j
  rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ (by positivity)] at hp
  simp only [row,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  refine (mul_le_mul (mul_le_mul hp (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
    (by positivity)) (hb x) (abs_nonneg _) (by positivity)).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq <| calc
    _ = 2^j * (j.factorial : ℝ) * C *
        Real.exp (|x|/2 + (a-1)*|x| + -(a*|x|)) := by rw [Real.exp_add,Real.exp_add];ring
    _ = _ := by congr 2; ring

private lemma row_int {a : ℝ} {f : ℝ → ℝ} (hf : fast a f)
    {z : ℂ} (hz : |z.re| < a-1) (j : ℕ) : Integrable (row f j z) := by
  obtain ⟨h,C,hc,hb⟩ := hf
  refine ((etInt.comp_div (R := 2) (by norm_num)).const_mul (2^j*(j.factorial:ℝ)*C)).mono'
    ?_ (ae_of_all _ (dom hc hb hz j))
  apply Continuous.aestronglyMeasurable
  unfold row
  fun_prop

lemma lap_int {a : ℝ} {f : ℝ → ℝ} (hf : fast a f)
    {z : ℂ} (hz : |z.re| < a-1) :
    Integrable (fun x : ℝ => Complex.exp (z*x) * (f x:ℂ)) := by
  have h := row_int hf hz 0
  unfold row at h
  simpa using h

private lemma diff {a : ℝ} {f : ℝ → ℝ} (hf : fast a f)
    {z : ℂ} (hz : |z.re| < a-1) (j : ℕ) :
    HasDerivAt (fun w => ∫ x, row f j w x) (∫ x, row f (j+1) z x) z := by
  have hn : {w : ℂ | |w.re| < a-1} ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hz
  obtain ⟨C,hc,hb⟩ := hf.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := row f j) (F' := row f (j+1))
    hn (eventually_of_mem hn fun _ hw => (row_int hf hw j).aestronglyMeasurable)
    (row_int hf hz j) (row_int hf hz (j+1)).aestronglyMeasurable ?_
    ((etInt.comp_div (R := 2) (by norm_num)).const_mul (2^(j+1)*((j+1).factorial:ℝ)*C)) ?_).2
  · exact ae_of_all _ fun x _ hw => dom hc hb hw (j+1) x
  · refine ae_of_all _ fun x w _ => ?_
    have h := ((hasDerivAt_id' w).mul_const (x : ℂ)).cexp
    unfold row
    convert (h.const_mul ((x:ℂ)^j)).mul_const (f x : ℂ) using 1
    ring

lemma lap_analytic {a : ℝ} {f : ℝ → ℝ} (hf : fast a f)
    {z : ℂ} (hz : |z.re| < a-1) : AnalyticAt ℂ (lap f) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(isOpen_lt Complex.continuous_re.abs
    (continuous_const (y := a-1))).mem_nhds hz] with w hw
  unfold lap
  simpa [row] using (diff hf hw 0).differentiableAt

private lemma lap_deriv {a : ℝ} {f : ℝ → ℝ} (hf : fast a f)
    {z : ℂ} (hz : |z.re| < a-1) (j : ℕ) : iteratedDeriv j (lap f) z = ∫ x, row f j z x := by
  induction j generalizing z with
  | zero => simp [lap,row]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (lap f) =ᶠ[𝓝 z] fun w => ∫ x, row f j w x := by
      filter_upwards [(isOpen_lt Complex.continuous_re.abs
        (continuous_const (y := a-1))).mem_nhds hz] with w hw
      exact ih hw
    rw [he.deriv_eq, (diff hf hz j).deriv]

lemma lap_even {f : ℝ → ℝ} (_hf : fast 4 f) (hs : sym f) : RealEven (lap f) := by
  constructor
  · intro z _
    unfold lap
    rw [← integral_neg_eq_self (f := fun x : ℝ => Complex.exp (-z*x) * (f x:ℂ))]
    simp [hs _]
  · intro z _
    simp [lap, ← integral_conj, ← Complex.exp_conj]

lemma yields {f : ℝ → ℝ} (hf : fast 2 f) {s : ℂ} (hs : zero s)
    (ho : 0 < analyticOrderNatAt riemannZeta s)
    (hd : divAt (lap f) (s-1/2) (analyticOrderNatAt riemannZeta s)) : kills f s := by
  have hz : |(s-1/2).re| < 2-1 := by
    have e : (s-1/2).re = s.re - 1/2 := by norm_num
    rw [e]; exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
  have ha := lap_analytic hf hz
  have hh : (analyticOrderNatAt riemannZeta s : ENat) ≤ analyticOrderAt (lap f) (s-1/2) := by
    obtain ⟨g,hg,h⟩ := hd
    exact (natCast_le_analyticOrderAt ha).mpr ⟨g,hg,h⟩
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha] at hh
  refine ⟨ho, fun j hj => ?_⟩
  have he := hh j hj
  rw [lap_deriv hf hz] at he
  exact he

end ZE
