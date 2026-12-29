import Conjectures.TriangleLogSaving.Zk04.Defs
import Conjectures.TriangleLogSaving.Zk04.LowerCount

/- Half-plane version of allezgavin's ZE01.Lap, following the dominated
differentiation in Za01.Laplace.Result by xiao-qiu-qiu. -/
noncomputable section
open MeasureTheory Filter ZE Metric MeromorphicOn
open scoped Real Topology
namespace Causal.LowerAux

private def row (f : ℝ → ℝ) (j : ℕ) (z : ℂ) (x : ℝ) :=
  (x:ℂ)^j * Complex.exp (z*x) * f x

private lemma etInt : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]
  norm_num

private lemma dom {a C : ℝ} {f : ℝ → ℝ} (hs : posSupp f) (hc : 0 < C)
    (hb : ∀ x : ℝ, |f x| ≤ C * Real.exp (-(a*|x|)))
    {z : ℂ} (hz : z.re < a-1) (j : ℕ) (x : ℝ) :
    ‖row f j z x‖ ≤ (2^j * (j.factorial : ℝ) * C) * Real.exp (-|x/2|) := by
  by_cases hx : x < 0
  · simp only [row,hs _ hx,Complex.ofReal_zero,mul_zero,norm_zero]
    positivity
  have hre : (z*(x:ℂ)).re ≤ (a-1)*|x| := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      abs_of_nonneg (not_lt.mp hx)]
    exact mul_le_mul_of_nonneg_right hz.le (not_lt.mp hx)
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

private lemma row_int {a : ℝ} {f : ℝ → ℝ} (hf : fast a f) (hs : posSupp f)
    {z : ℂ} (hz : z.re < a-1) (j : ℕ) : Integrable (row f j z) := by
  obtain ⟨h,C,hc,hb⟩ := hf
  refine ((etInt.comp_div (R := 2) (by norm_num)).const_mul (2^j*(j.factorial:ℝ)*C)).mono'
    ?_ (ae_of_all _ (dom hs hc hb hz j))
  apply Continuous.aestronglyMeasurable
  unfold row
  fun_prop

private lemma diff {a : ℝ} {f : ℝ → ℝ} (hf : fast a f) (hs : posSupp f)
    {z : ℂ} (hz : z.re < a-1) (j : ℕ) :
    HasDerivAt (fun w => ∫ x, row f j w x) (∫ x, row f (j+1) z x) z := by
  have hn : {w : ℂ | w.re < a-1} ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz
  obtain ⟨C,hc,hb⟩ := hf.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := row f j) (F' := row f (j+1))
    hn (eventually_of_mem hn fun _ hw => (row_int hf hs hw j).aestronglyMeasurable)
    (row_int hf hs hz j) (row_int hf hs hz (j+1)).aestronglyMeasurable ?_
    ((etInt.comp_div (R := 2) (by norm_num)).const_mul (2^(j+1)*((j+1).factorial:ℝ)*C)) ?_).2
  · exact ae_of_all _ fun x _ hw => dom hs hc hb hw (j+1) x
  · refine ae_of_all _ fun x w _ => ?_
    have h := ((hasDerivAt_id' w).mul_const (x : ℂ)).cexp
    unfold row
    convert (h.const_mul ((x:ℂ)^j)).mul_const (f x : ℂ) using 1
    ring

private lemma lap_analytic {a : ℝ} {f : ℝ → ℝ} (hf : fast a f) (hs : posSupp f)
    {z : ℂ} (hz : z.re < a-1) : AnalyticAt ℂ (lap f) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(isOpen_lt Complex.continuous_re
    (continuous_const (y := a-1))).mem_nhds hz] with w hw
  unfold lap
  simpa [row] using (diff hf hs hw 0).differentiableAt

private lemma lap_deriv {a : ℝ} {f : ℝ → ℝ} (hf : fast a f) (hs : posSupp f)
    {z : ℂ} (hz : z.re < a-1) (j : ℕ) : iteratedDeriv j (lap f) z = ∫ x, row f j z x := by
  induction j generalizing z with
  | zero => simp [lap,row]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (lap f) =ᶠ[𝓝 z] fun w => ∫ x, row f j w x := by
      filter_upwards [(isOpen_lt Complex.continuous_re
        (continuous_const (y := a-1))).mem_nhds hz] with w hw
      exact ih hw
    rw [he.deriv_eq, (diff hf hs hz j).deriv]

private lemma lap_order {f : ℝ → ℝ} (hf : fast 2 f) (hs : posSupp f)
    {s : ℂ} (hz : zero s) (hk : kills f s) :
    (ord s : ℕ∞) ≤ analyticOrderAt (lap f) (s-1/2) := by
  have h : (s-1/2).re < 2-1 := by norm_num; linarith [hz.2.1]
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (lap_analytic hf hs h)]
  intro j hj
  rw [lap_deriv hf hs h]
  exact hk.2 j hj

private lemma lap_one {f : ℝ → ℝ} (hp : prob f) : lap f 0 = 1 := by
  simp [lap, integral_complex_ofReal, hp.2.2]

private lemma lap_bound {f : ℝ → ℝ} (hf : fast 2 f) (hs : posSupp f) (hp : prob f)
    {z : ℂ} (hz : z.re < 1/2) :
    ‖lap f z‖ ≤ ∫ x : ℝ, Real.exp (x/2) * f x := by
  have iden (a : ℂ) (x : ℝ) : ‖Complex.exp (a*x) * (f x:ℂ)‖ = Real.exp (a.re*x) * f x := by
    simp [Complex.norm_exp,abs_of_nonneg (hp.1 x)]
  have hI := (ZE.lap_int hf (z := (1/2 : ℂ)) (by norm_num)).norm
  simp_rw [iden] at hI
  have eq : ∀ x : ℝ, ((1/2 : ℂ).re * x) = x/2 := by intro x; norm_num; ring
  simp_rw [eq] at hI
  have hJ := (row_int hf hs (show z.re < 2-1 by linarith) 0).norm
  simp only [row,pow_zero,one_mul,iden] at hJ
  unfold lap
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [iden]
  apply integral_mono hJ hI
  intro x
  by_cases hx : x < 0
  · simp [hs x hx]
  apply mul_le_mul_of_nonneg_right _ (hp.1 x)
  exact Real.exp_le_exp.mpr (by nlinarith)

private def phi (w : ℂ) := w / (1+w)
private def psi (s : ℂ) := (s-1/2)/(1-(s-1/2))

private lemma chart {w : ℂ} (h : ‖w‖ < 1) :
    (phi w).re < 1/2 ∧ AnalyticAt ℂ phi w ∧ deriv phi w ≠ 0 := by
  have hn : 1+w ≠ 0 := by
    intro hw
    have he : w = -1 := by linear_combination hw
    simp [he] at h
  refine ⟨?_, ?_, ?_⟩
  · have hp : 0 < Complex.normSq (1+w) := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hn) _
    have hw : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    rw [phi, Complex.div_re, ← add_div,div_lt_iff₀ hp]
    simp only [Complex.normSq_apply, Complex.add_re,Complex.one_re,Complex.add_im,
      Complex.one_im] at hw ⊢
    linarith
  · unfold phi
    fun_prop (disch := exact hn)
  · have hd : HasDerivAt phi ((1*(1+w)-w*1)/(1+w)^2) w := by
      exact (hasDerivAt_id' w).div ((hasDerivAt_id' w).const_add 1) hn
    rw [hd.deriv]
    exact div_ne_zero (by ring_nf; norm_num) (pow_ne_zero _ hn)

private lemma chart_inv {s : ℂ} (h : s.re ≤ 1/2) : phi (psi s) = s-1/2 := by
  have hn : 1-(s-1/2) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
    linarith
  unfold phi psi
  generalize s - 1/2 = a at hn ⊢
  have h1 : 1 + a/(1-a) = 1/(1-a) := by field_simp; ring
  rw [h1]
  field_simp

private lemma psi_bound {T : ℝ} (ht : 1 ≤ T) {s : ℂ} (hz : zero s)
    (hr : s.re ≤ 1/2) (hi : |s.im| ≤ 2*T) :
    ‖psi s‖ ≤ 1 - 1/(16*T^2) := by
  let a := s - 1/2
  have hA : a.re = s.re-1/2 := by norm_num [a]
  have hI : a.im = s.im := by norm_num [a]
  have h1 : ‖a‖^2 + 1 ≤ ‖1-a‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    linarith
  have h2 : ‖1-a‖^2 ≤ 8*T^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    have h3 : a.im^2 ≤ (2*T)^2 := by rw [hI, ← sq_abs]; gcongr
    nlinarith [hz.1,show 0 ≤ a.re + 1/2 by linarith [hz.1],show a.re ≤ 0 by linarith]
  have hn : 0 < ‖1-a‖ := by nlinarith [norm_nonneg (1-a),sq_nonneg ‖a‖]
  have h4 : 1 ≤ 2*(1-‖a‖/‖1-a‖)*‖1-a‖^2 := by
    field_simp
    nlinarith [sq_nonneg (‖1-a‖ - ‖a‖)]
  change ‖a / (1-a)‖ ≤ _
  rw [norm_div,le_sub_comm,div_le_iff₀ (by positivity)]
  have h5 : 0 ≤ 1-‖a‖/‖1-a‖ := sub_nonneg.mpr ((div_le_one hn).mpr
    (by nlinarith [norm_nonneg a]))
  nlinarith [mul_le_mul_of_nonneg_left h2 h5]

private lemma disk_sum {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ F (closedBall 0 r)) (h0 : F 0 = 1)
    (S : Finset ℂ) (hS : ∀ s ∈ S, s.re ≤ 1/2 ∧ ‖psi s‖ ≤ r ∧
      (ord s : ℕ∞) ≤ analyticOrderAt F (psi s)) :
    ∑ s ∈ S, (ord s : ℝ) ≤ ((∑ᶠ u, divisor F (closedBall 0 r) u : ℤ) : ℝ) := by
  classical
  let D := divisor F (closedBall 0 r)
  have hh := D.finiteSupport (isCompact_closedBall 0 r)
  have inj : Set.InjOn psi (S : Set ℂ) := by
    intro x hx y hy he
    have e := congrArg phi he
    rw [chart_inv (hS x hx).1, chart_inv (hS y hy).1] at e
    exact sub_left_injective e
  have hsum : (∑ s ∈ S, (ord s : ℤ)) ≤ ∑ᶠ u, D u := by
    apply le_trans (b := ∑ u ∈ S.image psi, D u)
    · rw [Finset.sum_image inj]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨_,hb,ho⟩ := hS s hs
      have hm : psi s ∈ closedBall (0:ℂ) r := by simpa using hb
      have hz : (0:ℂ) ∈ closedBall (0:ℂ) r := by simpa using hr.le
      have ht := ha.analyticOrderAt_ne_top_of_isPreconnected
        (convex_closedBall (0:ℂ) r).isPreconnected hz hm (by
          rw [(ha 0 hz).analyticOrderAt_eq_zero.mpr (by simp [h0])]
          simp)
      obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
      unfold D
      rw [ha.divisor_apply hm, ← hn]
      rw [← hn] at ho
      have hh' : ord s ≤ n := by exact_mod_cast ho
      simpa using (Int.ofNat_le.mpr hh')
    · rw [finsum_eq_sum_of_support_subset (s := hh.toFinset ∪ S.image psi) D
        (by intro i hi; exact Finset.mem_union_left _ (hh.mem_toFinset.mpr hi))]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun u _ _ => ha.divisor_nonneg u
  exact_mod_cast hsum

private lemma disk_est {T : ℝ} (ht : 1 ≤ T)
    {f : ℝ → ℝ} (hf : fast 2 f) (hp : prob f) (hs : posSupp f)
    (hk : ∀ s, zero s → T < |s.im| → kills f s)
    (S : Finset ℂ) (hS : ∀ s ∈ S, zero s ∧ T < |s.im| ∧ |s.im| ≤ 2*T ∧ s.re ≤ 1/2) :
    (∑ s ∈ S, (ord s : ℝ)) * (1/(32*T^2)) ≤ (∫ x : ℝ, Real.exp (x/2) * f x) - 1 := by
  let r := 1 - 1/(16*T^2)
  let R := 1 - 1/(32*T^2)
  have hr : 0 < r := by
    unfold r
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith
  have hR : R < 1 := sub_lt_self _ (by positivity)
  have he : R-r = 1/(32*T^2) := by
    unfold R r
    field_simp
    ring
  have hl : r < R := sub_pos.mp (he.symm ▸ (by positivity : 0 < 1/(32*T^2)))
  have hR0 := hr.trans hl
  have hlog : 1/(32*T^2) ≤ Real.log (R/r) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr hR0)
    rw [Real.log_div hr.ne' hR0.ne'] at h
    have h1 : r/R ≤ 1-(R-r) := by
      rw [div_le_iff₀ hR0]
      nlinarith
    rw [Real.log_div hR0.ne' hr.ne']
    linarith
  let F := lap f ∘ phi
  let M := ∫ x : ℝ, Real.exp (x/2) * f x
  have h0 : F 0 = 1 := by simp [F,phi,lap_one hp]
  have hM : 1 ≤ M := by
    have h := lap_bound hf hs hp (z := 0) (by norm_num)
    simpa [lap_one hp] using h
  have ha : AnalyticOnNhd ℂ F (closedBall 0 |R|) := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa [abs_of_pos hR0] using hw
    have hc := chart (hw'.trans_lt hR)
    exact (lap_analytic hf hs (z := phi w) (by linarith [hc.1])).comp hc.2.1
  have hb : ∀ w ∈ sphere (0:ℂ) |R|, ‖F w‖ ≤ M := by
    intro w hw
    have hw' : ‖w‖ = R := by simpa [abs_of_pos hR0] using hw
    exact lap_bound hf hs hp (chart (hw'.trans_lt hR)).1
  have hm : |r| < |R| := by simpa [abs_of_pos hr,abs_of_pos hR0] using hl
  have hJ := AnalyticOnNhd.sum_divisor_le (by simpa [abs_of_pos hr] using hr : 0 < |r|)
    hm hM ha (by simp [h0]) hb
  rw [h0,norm_one,div_one,abs_of_pos hr] at hJ
  have ha' : AnalyticOnNhd ℂ F (closedBall 0 r) :=
    ha.mono (closedBall_subset_closedBall (by rw [abs_of_pos hR0]; exact hl.le))
  have hD := disk_sum hr ha' h0 S (by
    intro s h
    obtain ⟨hz,hi,hu,hre⟩ := hS s h
    have hψ := psi_bound ht hz hre hu
    refine ⟨hre,hψ,?_⟩
    have hc := chart (hψ.trans_lt (hl.trans hR))
    unfold F
    rw [analyticOrderAt_comp_of_deriv_ne_zero hc.2.1 hc.2.2,chart_inv hre]
    exact lap_order hf hs hz (hk s hz hi))
  refine (mul_le_mul_of_nonneg_left hlog (by positivity :
    0 ≤ ∑ s ∈ S, (ord s : ℝ))).trans ?_
  have hL : 0 < Real.log (R/r) := lt_of_lt_of_le (by positivity) hlog
  exact ((le_div_iff₀ hL).mp (hD.trans hJ)).trans (Real.log_le_sub_one_of_pos (by linarith : 0 < M))

end Causal.LowerAux

namespace Causal
open LowerAux

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ v ∈ values T, c*Real.log T ≤ T*v := by
  obtain ⟨c,hc,h⟩ := lowerCount
  refine ⟨c/32, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with T hT ht
  obtain ⟨S,hS,hcS⟩ := hT
  rintro v ⟨f,hf,hp,hs,hk,rfl⟩
  have h1 := (mul_le_mul_of_nonneg_right hcS (by positivity : 0 ≤ 1/(32*T^2))).trans
    (disk_est ht hf hp hs hk S hS)
  refine le_trans (b := T*(c*T*Real.log T*(1/(32*T^2)))) ?_
    (mul_le_mul_of_nonneg_left h1 (by linarith))
  apply le_of_eq
  field_simp

end Causal
