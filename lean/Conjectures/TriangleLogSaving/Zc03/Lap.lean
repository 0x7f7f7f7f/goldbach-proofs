import Conjectures.TriangleLogSaving.Zc03.Defs

/- Adapted from ZE01 by allezgavin. Local bilateral differentiation. The domination argument follows
from the Za01.Laplace.Result proof by xiao-qiu-qiu, on smaller discs inside the strip. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace ZC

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

theorem mu_pos {y : ℝ} (hy : hit y) : 0 < mu y := by
  have hρ : rho y ≠ 1 := by
    intro h
    have e := congrArg Complex.re h
    norm_num [rho, atI] at e
  have hA : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ riemannZeta z := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => differentiableAt_riemannZeta hw)
  have hcon : IsPreconnected {z : ℂ | z ≠ 1} :=
    ((isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ by norm_num : 1 < Module.rank ℝ ℂ) 1).isPreconnected)
  have hn : analyticOrderAt riemannZeta (rho y) ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hA z hz) hcon hρ (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  refine Nat.pos_of_ne_zero fun hm => ?_
  have hh := Nat.cast_analyticOrderNatAt hn
  unfold mu at hm
  rw [hm,Nat.cast_zero] at hh
  exact ((hA _ hρ).analyticOrderAt_eq_zero.mp hh.symm) hy.2

theorem yields {a g : ℝ} (ha : 1 < a) {r : ℝ → ℝ} (hr : fast a r)
    {P : ℂ → ℂ} (hp : ∀ z : ℂ, |z.re| < 1/2 → lap r z = P z * packet g z)
    {y : ℝ} (hy : hit y) (hd : divAt P (atI y) (mu y)) : kill r y := by
  have hz : |(atI y).re| < a-1 := by simp [atI]; linarith
  have ha' := lap_analytic hr hz
  have hh : (mu y : ENat) ≤ analyticOrderAt (lap r) (atI y) := by
    obtain ⟨u,hu,h⟩ := hd
    have hpa : AnalyticAt ℂ (packet g) (atI y) := by unfold packet; fun_prop
    refine (natCast_le_analyticOrderAt ha').mpr ⟨_,hu.mul hpa,?_⟩
    have ht : |(atI y).re| < 1/2 := by norm_num [atI]
    filter_upwards [h,(isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds ht] with w hw hw'
    rw [hp _ hw',hw,mul_assoc,smul_eq_mul,Pi.mul_apply]
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha'] at hh
  refine ⟨mu_pos hy, fun j hj => ?_⟩
  have he := hh j hj
  rw [lap_deriv hr hz] at he
  simpa only [J,row,atI,Complex.ofReal_mul,mul_assoc] using he

theorem packet_bound (g : ℝ) {r : ℝ → ℝ} {P : ℂ → ℂ}
    (hp : ∀ z : ℂ, |z.re| < 1/2 → lap r z = P z * packet g z) :
    ‖P (atI g)‖ ≤ ‖J r g 0‖ := by
  have e : J r g 0 = lap r (atI g) := by
    simp [J,lap,atI,mul_assoc]
  rw [e, hp _ (by norm_num [atI]),norm_mul]
  apply le_mul_of_one_le_right (norm_nonneg _)
  have ht : (atI g + atI g)^2 = ((-(4*g^2) : ℝ) : ℂ) := by
    simp only [atI, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [← two_mul, mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [packet,ht,sub_self,zero_pow (by decide : 2 ≠ 0),Complex.exp_zero,
    ← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  linarith [Real.exp_pos (-(4*g^2))]
end ZC
