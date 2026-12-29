import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Defs

namespace Long173.Peak
open MeasureTheory Real Filter Topology Set Metric
open scoped ComplexConjugate NNReal
noncomputable section

def rev (a σ : ℝ) := conj ∘ θ a σ ∘ conj

def slope (a σ : ℝ) (z w : ℂ) : ℂ := deriv (L a σ z) w

def step (a σ : ℝ) (z w : ℂ) : ℂ := (a / (2 * π) : ℝ) * slope a σ z w

def value (a σ : ℝ) (z w : ℂ) : ℂ := L a σ z w - (π : ℂ)*w^2/a

theorem prod (a σ : ℝ) (z w : ℂ) :
    V a σ z w = θ a σ (z + Complex.I*w) * rev a σ (z - Complex.I*w) := by
  simp only [rev, V, Function.comp_apply, map_sub, map_mul, Complex.conj_I, neg_mul,
    sub_neg_eq_add]

theorem theta_hol (a σ : ℝ) (ha : 0 < a) : Differentiable ℂ (θ a σ) :=
  fun z => differentiableAt_jacobiTheta₂_fst z (τ := ⟨σ,a⟩) ha

theorem rev_hol (a σ : ℝ) (ha : 0 < a) : Differentiable ℂ (rev a σ) :=
  fun z => differentiableAt_conj_conj_iff.mpr (theta_hol a σ ha (conj z))

theorem slit {v : ℂ} (h : ‖v-1‖ ≤ 1/2) : v ∈ Complex.slitPlane := by
  have g := (neg_le_abs _).trans (Complex.abs_re_le_norm (v-1))
  rw [Complex.sub_re, Complex.one_re] at g
  exact Complex.mem_slitPlane_iff.mpr (.inl (by linarith))

theorem small {a σ : ℝ} {z w : ℂ} (h : ‖V a σ z w - 1‖ ≤ 1/2) :
    ‖L a σ z w‖ ≤ ‖V a σ z w - 1‖ := by
  have hh := Complex.norm_log_one_add_half_le_self h
  rw [add_sub_cancel] at hh
  rw [L, norm_div]
  norm_num
  linarith [norm_nonneg (V a σ z w - 1)]

theorem v_hol (a σ : ℝ) (ha : 0 < a) (z : ℂ) :
    Differentiable ℂ (V a σ z) := by
  simp_rw [show V a σ z = fun w => θ a σ (z + Complex.I*w) * rev a σ (z - Complex.I*w)
    from funext (prod a σ z)]
  have h := theta_hol a σ ha
  have j := rev_hol a σ ha
  fun_prop

theorem l_hol {a σ : ℝ} {z w : ℂ} (ha : 0 < a) (h : ‖V a σ z w - 1‖ ≤ 1/2) :
    DifferentiableAt ℂ (L a σ z) w :=
  ((v_hol a σ ha z w).clog (slit h)).div_const _

theorem l_comp {a σ : ℝ} {z : ℂ} (ha : 0 < a) {w : ℂ → ℂ} (hw : DifferentiableAt ℂ w z)
    (h : ‖V a σ z (w z) - 1‖ ≤ 1/2) :
    DifferentiableAt ℂ (fun x => L a σ x (w x)) z := by
  have hh : DifferentiableAt ℂ (fun x => V a σ x (w x)) z := by
    simp_rw [prod]
    have ht := theta_hol a σ ha
    have hr := rev_hol a σ ha
    fun_prop
  exact (hh.clog (slit h)).div_const _

theorem dprodGen (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (z w : ℂ) :
    deriv (fun y => F (z + Complex.I*y) * G (z - Complex.I*y)) w =
      deriv F (z + Complex.I*w) * Complex.I * G (z - Complex.I*w)
      + F (z + Complex.I*w) * (deriv G (z - Complex.I*w) * (-Complex.I)) := by
  have hi : HasDerivAt (fun x : ℂ => Complex.I*x) Complex.I w := hasDerivAt_const_mul _
  have h1 := (hF (z + Complex.I*w)).hasDerivAt.comp w (h := fun y => z + Complex.I*y) (hi.const_add z)
  have h2 := (hG (z - Complex.I*w)).hasDerivAt.comp w (h := fun y => z - Complex.I*y) (hi.const_sub z)
  exact (h1.mul h2).deriv

theorem slope_eq {a σ : ℝ} {z w : ℂ} (ha : 0 < a) (h : ‖V a σ z w - 1‖ ≤ 1/2) :
    slope a σ z w = (deriv (V a σ z) w / V a σ z w) / 2 :=
  (((v_hol a σ ha z w).hasDerivAt.clog (slit h)).div_const 2).deriv

theorem dv_comp {a σ : ℝ} {z : ℂ} (ha : 0 < a) {w : ℂ → ℂ} (hw : DifferentiableAt ℂ w z) :
    DifferentiableAt ℂ (fun x => deriv (V a σ x) (w x)) z := by
  have ht := theta_hol a σ ha
  have hr := rev_hol a σ ha
  have hd := ht.deriv
  have he := hr.deriv
  have hv (x : ℂ) : V a σ x = fun y =>
      θ a σ (x + Complex.I*y) * rev a σ (x - Complex.I*y) := funext (prod a σ x)
  simp_rw [hv, dprodGen _ _ ht hr]
  fun_prop

theorem step_comp {a σ : ℝ} {z : ℂ} (ha : 0 < a) {w : ℂ → ℂ} (hw : DifferentiableAt ℂ w z)
    (h : ‖V a σ z (w z) - 1‖ ≤ 1/2) :
    DifferentiableAt ℂ (fun x => step a σ x (w x)) z := by
  have hv : DifferentiableAt ℂ (fun x => V a σ x (w x)) z := by
    have ht := theta_hol a σ ha
    have hr := rev_hol a σ ha
    simp_rw [prod]
    fun_prop
  have hdiv := ((dv_comp (σ := σ) ha hw).div hv
    (Complex.slitPlane_ne_zero (slit h))).div_const 2
  unfold step
  apply DifferentiableAt.const_mul
  apply hdiv.congr_of_eventuallyEq
  have hp : ∀ᶠ x in 𝓝 z, V a σ x (w x) ∈ Complex.slitPlane :=
    hv.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (slit h))
  filter_upwards [hp] with x hx
  exact (((v_hol a σ ha x (w x)).hasDerivAt.clog hx).div_const 2).deriv

theorem cauchy {R B : ℝ} {f : ℂ → ℂ}
    (hh : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ f w ∧ ‖f w‖ ≤ B) (x : ℂ)
    (hx : ‖x‖ + 1 ≤ R) : DifferentiableAt ℂ (deriv f) x ∧ ‖deriv f x‖ ≤ B := by
  have h (w : ℂ) (hw : w ∈ closedBall x 1) : DifferentiableAt ℂ f w ∧ ‖f w‖ ≤ B := by
    rw [mem_closedBall, dist_eq_norm] at hw
    apply hh
    linarith [norm_le_norm_sub_add w x]
  have hd : DifferentiableOn ℂ f (closedBall x 1) :=
    fun w hw => (h w hw).1.differentiableWithinAt
  refine ⟨(hd.analyticAt (closedBall_mem_nhds _ one_pos)).deriv.differentiableAt, ?_⟩
  have ht : DiffContOnCl ℂ f (ball x 1) :=
    (hd.mono closure_ball_subset_closedBall).diffContOnCl
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos ht
    (fun w hw => (h w (sphere_subset_closedBall hw)).2)

theorem local_stats {a σ R B : ℝ} {z : ℂ} (ha : 0 < a) (hb : B ≤ 1/2)
    (h : ∀ w : ℂ, ‖w‖ ≤ R → ‖V a σ z w - 1‖ ≤ B) :
    (∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ (L a σ z) w ∧ ‖L a σ z w‖ ≤ B) ∧
    (∀ w : ℂ, ‖w‖ ≤ R-1 → DifferentiableAt ℂ (slope a σ z) w ∧ ‖slope a σ z w‖ ≤ B) ∧
    (∀ w : ℂ, ‖w‖ ≤ R-2 → ‖deriv (slope a σ z) w‖ ≤ B) := by
  have h1 w hw := And.intro (l_hol ha ((h w hw).trans hb))
    ((small ((h w hw).trans hb)).trans (h w hw))
  have h2 (w : ℂ) (hw : ‖w‖ ≤ R-1) := cauchy h1 w (by linarith)
  exact ⟨h1, h2, fun w hw => (cauchy h2 w (by linarith)).2⟩

theorem mean_bound {f : ℂ → ℂ} {R B : ℝ}
    (hd : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ f w)
    (hb : ∀ w : ℂ, ‖w‖ ≤ R → ‖deriv f w‖ ≤ B) {z w : ℂ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : ‖f z - f w‖ ≤ B * ‖z-w‖ :=
  (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd x (by simpa using hx)) (fun x hx => hb x (by simpa using hx))
    (by simpa using hw) (by simpa using hz)

theorem contraction {a σ K : ℝ} (ha : 0 < a) (hg : good a σ K)
    (hb : K*q a ≤ 1/2) (hs : a*(K*q a) ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ 16) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → ‖step a σ z w‖ ≤ a*(K*q a)) ∧
    ∀ v w : ℂ, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖step a σ z v - step a σ z w‖ ≤ 1/2 * ‖v-w‖ := by
  have hh := local_stats (z := z) (σ := σ) (R := 4) ha hb (fun w hw => hg.1 z w hz hw)
  have hp : ‖((a/(2*π) : ℝ) : ℂ)‖ ≤ a := by
    rw [Complex.norm_of_nonneg (by positivity)]
    apply div_le_self ha.le
    linarith [Real.pi_gt_three]
  constructor
  · intro w hw
    rw [step, norm_mul]
    exact mul_le_mul hp (hh.2.1 w (by linarith)).2 (norm_nonneg _) ha.le
  · intro v w hv hw
    have hm : ‖slope a σ z v - slope a σ z w‖ ≤ K*q a * ‖v-w‖ :=
      mean_bound (R := 1) (fun x hx => (hh.2.1 x (by linarith)).1)
        (fun x hx => hh.2.2 x (by linarith)) hv hw
    rw [step, step, ← mul_sub, norm_mul]
    apply (mul_le_mul hp hm (norm_nonneg _) ha.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem fixed_disk {f : ℂ → ℂ}
    (hm : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w‖ ≤ 1)
    (hc : ∀ v w : ℂ, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ‖f v-f w‖ ≤ 1/2 * ‖v-w‖) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧ f v = v ∧
      ∀ n : ℕ, ‖v - f^[n] 0‖ ≤ (1/2:ℝ)^n := by
  let S := closedBall (0:ℂ) 1
  have hS (w : ℂ) : w ∈ S ↔ ‖w‖ ≤ 1 := by simp [S]
  have hm' : MapsTo f S S := fun w hw => (hS _).mpr (hm _ ((hS _).mp hw))
  have h0 : (0:ℂ) ∈ S := by simp [S]
  have hcon : ContractingWith (1/2:ℝ≥0) (hm'.restrict f S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    change dist (f v) (f w) ≤ ((1/2:ℝ≥0):ℝ) * dist (v:ℂ) (w:ℂ)
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hc _ _ ((hS _).mp v.property) ((hS _).mp w.property)
  obtain ⟨v,hv,hfix,_,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm' hcon h0 (edist_ne_top _ _)
  have hv' := (hS _).mp hv
  refine ⟨v,hv',hfix,?_⟩
  intro n
  induction n with
  | zero => simpa using hv'
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ = ‖f v - f (f^[n] 0)‖ := by rw [hfix.eq]
      _ ≤ _ := hc _ _ hv' ((hS _).mp (hm'.iterate n h0))
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (by norm_num)

theorem graph {a σ K : ℝ} (ha : 0 < a) (hg : good a σ K)
    (hb : K*q a ≤ 1/2) (hs : a*(K*q a) ≤ 1/2) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 13) ∧
      ∀ z : ℂ, ‖z‖ ≤ 12 → ‖f z‖ ≤ 1 ∧ step a σ z (f z) = f z := by
  classical
  let T := step a σ
  let P := ball (0:ℂ) 13
  have h16 {z : ℂ} (hz : z ∈ P) : ‖z‖ ≤ 16 := by
    have ht : ‖z‖ < 13 := by simpa [P] using hz
    linarith
  have hm (z : ℂ) (hz : z ∈ P) (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖T z w‖ ≤ 1 :=
    ((contraction ha hg hb hs (h16 hz)).1 w hw).trans (by linarith)
  have hx (z : ℂ) (hz : z ∈ P) := fixed_disk (hm z hz) (contraction ha hg hb hs (h16 hz)).2
  choose! f hf hf' hconv using hx
  let S := fun (n : ℕ) (z : ℂ) => (T z)^[n] 0
  have hi (n : ℕ) : ∀ z ∈ P, ‖S n z‖ ≤ 1 ∧ DifferentiableAt ℂ (S n) z := by
    induction n with
    | zero => exact fun z _ => ⟨by simp [S], differentiableAt_const _⟩
    | succ n ih =>
      intro z hz
      have he : S (n+1) = fun x => T x (S n x) := by
        funext x
        exact Function.iterate_succ_apply' _ _ _
      rw [he]
      obtain ⟨hw,hd⟩ := ih z hz
      exact ⟨hm z hz _ hw, step_comp ha hd ((hg.1 _ _ (h16 hz) (by linarith)).trans hb)⟩
  have hu : TendstoUniformlyOn S f atTop P := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    rw [dist_eq_norm]
    exact (hconv z hz n).trans_lt hn
  have hd : DifferentiableOn ℂ f P :=
    hu.tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun n z hz => (hi n z hz).2.differentiableWithinAt) isOpen_ball
  refine ⟨f,hd,?_⟩
  intro z hz
  have hz' : z ∈ P := by unfold P; rw [mem_ball, dist_zero_right]; linarith
  exact ⟨hf z hz', hf' z hz'⟩

theorem real_step {a σ K : ℝ} (ha : 0 < a) (hg : good a σ K) (hb : K*q a ≤ 1/2)
    (x : ℝ) (hx : ‖(x:ℂ)‖ ≤ 16) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    conj (step a σ x w) = step a σ x (conj w) := by
  have hv : conj ∘ V a σ x ∘ conj = V a σ x := by
    funext y
    simp only [V, Function.comp_apply, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [mul_comm]
  have hd := congrFun (deriv_conj_conj (f := V a σ x)) (conj w)
  rw [hv] at hd
  simp only [Function.comp_apply, Complex.conj_conj] at hd
  have hv' := congrFun hv (conj w)
  simp only [Function.comp_apply, Complex.conj_conj] at hv'
  have hh (v : ℂ) (h : ‖v‖ ≤ 1) := slope_eq ha ((hg.1 _ v hx (by linarith)).trans hb)
  rw [step, step, hh w hw, hh _ (by rwa [Complex.norm_conj]), map_mul,
    Complex.conj_ofReal, map_div₀, map_div₀, map_ofNat, ← hd, hv']

theorem real_fixed {a σ K : ℝ} (ha : 0 < a) (hg : good a σ K)
    (hb : K*q a ≤ 1/2) (hs : a*(K*q a) ≤ 1/2)
    (x : ℝ) (hx : ‖(x:ℂ)‖ ≤ 16) (w : ℂ) (hw : ‖w‖ ≤ 1)
    (he : step a σ x w = w) : (w.re:ℂ) = w := by
  have hh := (contraction ha hg hb hs hx).2 (conj w) w (by rwa [Complex.norm_conj]) hw
  rw [← real_step ha hg hb x hx w hw, he] at hh
  apply Complex.conj_eq_iff_re.mp
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith [norm_nonneg (conj w - w)]

theorem real_V (a σ x w : ℝ) :
    V a σ x w = ((‖θ a σ ((x:ℂ) + Complex.I * (w:ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [V, Complex.conj_ofReal, Complex.conj_ofReal, Complex.mul_conj',
    Complex.ofReal_pow]

theorem real_L (a σ x w : ℝ) :
    L a σ x w = ((Real.log ‖θ a σ ((x:ℂ) + Complex.I * (w:ℂ))‖ : ℝ) : ℂ) := by
  rw [L, real_V, ← Complex.ofReal_log (sq_nonneg _), Real.log_pow]
  push_cast
  ring

theorem real_value (a σ x w : ℝ) :
    value a σ x w = ((Real.log ‖θ a σ ((x:ℂ) + Complex.I * (w:ℂ))‖ - π*w^2/a : ℝ) : ℂ) := by
  rw [value, real_L]
  push_cast
  rfl

theorem u_eq {a σ x w : ℝ} (h : ‖V a σ x w - 1‖ ≤ 1/2) :
    U a σ x w = Real.exp ((value a σ x w).re) := by
  have hn := Complex.slitPlane_ne_zero (slit h)
  rw [real_V] at hn
  have hp : 0 < ‖θ a σ ((x:ℂ) + Complex.I * (w:ℂ))‖ := by
    apply lt_of_le_of_ne (norm_nonneg _) ?_
    intro hz
    rw [← hz, zero_pow (by norm_num : (2:ℕ) ≠ 0), Complex.ofReal_zero] at hn
    exact hn rfl
  rw [real_value, Complex.ofReal_re, sub_eq_add_neg, Real.exp_add, Real.exp_log hp, U,
    neg_mul, neg_div]

theorem quad_norm (a : ℝ) (w : ℂ) (ha : 0 < a) :
    ‖(π : ℂ) * w^2 / a‖ = π * ‖w‖^2 / a := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg pi_pos.le,
    Complex.norm_of_nonneg ha.le]

theorem value_bound {a σ K : ℝ} (ha : 0 < a) (hk : 0 < K) (hg : good a σ K)
    (hb : K*q a ≤ 1/2) {z w : ℂ} (hz : ‖z‖ ≤ 16) (hw : ‖w‖ ≤ 1)
    (he : step a σ z w = w) :
    ‖value a σ z w‖ ≤ (K + K^2 + π*K^2) * mass a σ := by
  have hh := local_stats (z := z) (σ := σ) (R := 4) ha hb (fun w hw => hg.1 z w hz hw)
  have hq : 0 < q a := Real.exp_pos _
  have him : a * q a^2 ≤ mass a σ := le_add_of_nonneg_left <| by positivity
  have hp : ‖w‖ ≤ a*(K*q a) := by
    have he' := congrArg norm he
    unfold step at he'
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)] at he'
    have hm : a / (2*π) ≤ a := div_le_self ha.le (by linarith [Real.pi_gt_three])
    exact he'.symm.le.trans (mul_le_mul hm (hh.2.1 w (by linarith)).2 (norm_nonneg _) ha.le)
  have hl : ‖L a σ z w - L a σ z 0‖ ≤ K^2 * mass a σ := by
    have h0 : ‖L a σ z w - L a σ z 0‖ ≤ K*q a * ‖w-0‖ :=
      mean_bound (R := 1) (fun x hx => (hh.1 x (by linarith)).1)
        (fun x hx => (hh.2.1 x (by linarith)).2) hw (by simp)
    rw [sub_zero] at h0
    apply (h0.trans (mul_le_mul_of_nonneg_left hp (by positivity))).trans
    rw [show K*q a*(a*(K*q a)) = K^2 * (a*q a^2) by ring]
    exact mul_le_mul_of_nonneg_left him (sq_nonneg _)
  have hc : ‖L a σ z 0‖ ≤ K * mass a σ :=
    (small ((hg.1 z 0 hz (by simp)).trans hb)).trans (hg.2.1 z hz)
  have hquad : ‖(π:ℂ)*w^2/a‖ ≤ π*K^2 * mass a σ := by
    rw [quad_norm _ _ ha]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) pi_pos.le) ha.le).trans
    rw [show π*(a*(K*q a))^2/a = π*K^2*(a*q a^2) by field_simp]
    exact mul_le_mul_of_nonneg_left him (by positivity)
  rw [value]
  apply (norm_sub_le _ _).trans
  linarith only [norm_le_norm_sub_add (L a σ z w) (L a σ z 0), hc, hl, hquad]

theorem value_coarse {a σ K : ℝ} (ha : 16 ≤ a) (hg : good a σ K)
    (hb : K*q a ≤ 1/2) {z w : ℂ} (hz : ‖z‖ ≤ 16) (hw : ‖w‖ ≤ 1) :
    -1 ≤ (value a σ z w).re := by
  have ha' : 0 < a := by linarith
  have h : ‖value a σ z w‖ ≤ 1 := by
    rw [value]
    apply (norm_sub_le _ _).trans
    have hv := (hg.1 z w hz (by linarith)).trans hb
    have hc := (small hv).trans hv
    rw [quad_norm a w ha']
    have hq : π*‖w‖^2/a ≤ 1/2 := by
      rw [div_le_iff₀ ha']
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) pi_pos.le
      linarith [Real.pi_lt_four]
    linarith
  linarith [(Complex.abs_re_le_norm (value a σ z w)).trans h, neg_le_abs (value a σ z w).re]

theorem remainder {f : ℂ → ℂ} {R B : ℝ}
    (hd : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ f w)
    (hd' : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ (deriv f) w)
    (hb : ∀ w : ℂ, ‖w‖ ≤ R → ‖deriv (deriv f) w‖ ≤ B) (hB : 0 ≤ B)
    {v w : ℂ} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖f w - f v - deriv f v * (w-v)‖ ≤ B * ‖w-v‖^2 := by
  let S := closedBall (0:ℂ) R ∩ closedBall v ‖w-v‖
  have hs : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hv' : v ∈ S := ⟨by simpa using hv, mem_closedBall_self (norm_nonneg _)⟩
  have hw' : w ∈ S := ⟨by simpa using hw, by rw [mem_closedBall, dist_eq_norm]⟩
  have hder (x : ℂ) (hx : x ∈ S) :
      HasDerivWithinAt (fun y => f y - deriv f v * y) (deriv f x - deriv f v) S x :=
    ((hd x (by simpa using hx.1)).hasDerivAt.sub (hasDerivAt_const_mul _)).hasDerivWithinAt
  have hle (x : ℂ) (hx : x ∈ S) : ‖deriv f x - deriv f v‖ ≤ B * ‖w-v‖ := by
    apply (mean_bound hd' hb (by simpa using hx.1) hv).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_eq_norm] using hx.2) hB
  have hh := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hder hle hv' hw'
  rw [show f w - f v - deriv f v * (w-v) = f w - deriv f v*w - (f v - deriv f v*v) by ring,
    sq, ← mul_assoc]
  exact hh

theorem stationary {a σ : ℝ} (ha : 0 < a) {z v : ℂ} (hf : step a σ z v = v) (w : ℂ) :
    value a σ z w - value a σ z v + (π:ℂ)*(w-v)^2/a =
      L a σ z w - L a σ z v - slope a σ z v * (w-v) := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  unfold step at hf
  push_cast at hf
  field_simp at hf
  unfold value
  field_simp
  linear_combination (w-v) * hf

theorem peak_error {a σ K ε : ℝ} (ha : 16 ≤ a) (hk : 0 < K) (hg : good a σ K)
    (_hε : 0 < ε) (he : ε < 1) (hs : a*(K*Real.exp (-π*a/4)) ≤ ε)
    {x v w : ℝ} (hx : ‖(x:ℂ)‖ ≤ 16) (hv : |v| ≤ 1) (hf : step a σ x v = v)
    (hw : |w| ≤ a/8) :
    Real.exp ((value a σ x v).re - (π+ε)*(w-v)^2/a) ≤ U a σ x w ∧
    U a σ x w ≤ Real.exp ((value a σ x v).re - (π-ε)*(w-v)^2/a) := by
  have ha' : 0 < a := by linarith
  let C := K * Real.exp (-π*a/4)
  have hc : 0 < C := by unfold C; positivity
  have hb : C ≤ ε/a := (le_div_iff₀ ha').mpr (by rw [mul_comm]; exact hs)
  have hC : C ≤ 1/2 := hb.trans (by rw [div_le_iff₀ ha']; linarith)
  have hh := local_stats (z := (x:ℂ)) (σ := σ) (R := a/4) ha' hC (fun w hw => hg.2.2.1 _ _ hx hw)
  have hv' : ‖(v:ℂ)‖ ≤ a/8 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hw' : ‖(w:ℂ)‖ ≤ a/8 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have ht : ‖L a σ x w - L a σ x v - slope a σ x v * ((w:ℂ)-v)‖ ≤ C * ‖(w:ℂ)-v‖^2 :=
    remainder (f := L a σ x) (R := a/8) (fun y hy => (hh.1 y (by linarith)).1)
      (fun y hy => (hh.2.1 y (by linarith)).1)
      (fun y hy => hh.2.2 y (by linarith)) hc.le hv' hw'
  rw [← stationary ha' hf, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div] at ht
  have ht' := (Complex.abs_re_le_norm _).trans
    (ht.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))
  rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, abs_le] at ht'
  rw [u_eq ((hg.2.2.1 _ _ hx (by linarith : ‖(w:ℂ)‖ ≤ a/4)).trans hC),
    Real.exp_le_exp, Real.exp_le_exp]
  constructor
  · linear_combination ht'.1
  · linear_combination ht'.2

theorem outside {a ε K w v h : ℝ} (ha : 16 ≤ a) (hε : 0 < ε) (he : ε < 1)
    (hk : 0 < K) (ht : (Real.log K + 9)*64 ≤ ε*a)
    (hw : w ∈ cell a) (hb : a/8 ≤ |w|) (hv : |v| ≤ 1) (hh : -1 ≤ h) :
    K * Real.exp (-π*w^2/a) ≤ Real.exp (h-(π-ε)*(w-v)^2/a) := by
  have ha' : 0 < a := by linarith
  have h1 : |w| ≤ a/2 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
  have h2 : (w-v)^2 ≤ w^2 + (a+1) := by
    have h0 := neg_le_abs (w*v)
    rw [abs_mul] at h0
    have h3 := mul_le_mul h1 hv (abs_nonneg _) (by positivity)
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at h4
    linarith
  have h3 : ε*a^2/64 ≤ ε*w^2 := by
    have h0 := pow_le_pow_left₀ (by positivity : 0 ≤ a/8) hb 2
    rw [sq_abs] at h0
    linarith only [mul_le_mul_of_nonneg_left h0 hε.le]
  have h4 : (π-ε)*(a+1) ≤ 8*a := by
    have hp : π-ε ≤ 4 := by linarith [pi_lt_four]
    linarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ a+1)]
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ π-ε by linarith [pi_gt_three])
  nth_rw 1 [← Real.exp_log hk]
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  linarith only [h3, h4, h5, mul_le_mul_of_nonneg_right hh ha'.le,
    mul_le_mul_of_nonneg_right ht ha'.le]

theorem ends {a σ K ε : ℝ} (ha : 16 ≤ a) (hk : 0 < K) (hg : good a σ K)
    (hε : 0 < ε) (he : ε < 1) (hs : a*(K*Real.exp (-π*a/4)) ≤ ε)
    {x v : ℝ} (hx : ‖(x:ℂ)‖ ≤ 16) (hv : |v| ≤ 1) (hf : step a σ x v = v)
    (hx' : x = 0 ∨ x = 1/2) : v = 0 := by
  have hp := peak_error ha hk hg hε he hs hx hv hf
    (show |v| ≤ a/8 by linarith)
  have hm := peak_error ha hk hg hε he hs hx hv hf
    (show |-v| ≤ a/8 by rw [abs_neg]; linarith)
  rw [sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, zero_div, sub_zero] at hp
  rw [hg.2.2.2.2 x v hx'] at hp
  have h := Real.exp_le_exp.mp (hp.1.trans hm.2)
  by_contra hn
  have hv' : 0 < (π-ε)*(-v-v)^2/a := by
    have hh : 0 < π-ε := by linarith [pi_gt_three]
    have hne : -v-v ≠ 0 := by intro h0; apply hn; linarith
    have ha' : 0 < a := by linarith
    positivity
  linarith

theorem real_vertical {a σ K ε : ℝ} (ha : 16 ≤ a) (hk : 0 < K) (hg : good a σ K)
    (hε : 0 < ε) (he : ε < 1) (hs : a*(K*Real.exp (-π*a/4)) ≤ ε)
    (ht : (Real.log K + 9)*64 ≤ ε*a) (hb : K*q a ≤ 1/2)
    {x v : ℝ} (hx : ‖(x:ℂ)‖ ≤ 16) (hv : |v| ≤ 1) (hf : step a σ x v = v) :
    (∀ w ∈ cell a, U a σ x w ≤ Real.exp ((value a σ x v).re - (π-ε)*(w-v)^2/a)) ∧
    (∀ w : ℝ, |w-v| ≤ a/16 →
      Real.exp ((value a σ x v).re - (π+ε)*(w-v)^2/a) ≤ U a σ x w) := by
  constructor
  · intro w hw
    rcases le_total |w| (a/8) with hw'|hw'
    · exact (peak_error ha hk hg hε he hs hx hv hf hw').2
    have hl := value_coarse ha hg hb hx (w := (v:ℂ))
      (by rwa [Complex.norm_real, Real.norm_eq_abs])
    exact (hg.2.2.2.1 x w hw).trans (outside ha hε he hk ht hw hw' hv hl)
  · intro w hw
    have h1 : |w| ≤ a/8 := by
      have h := abs_add_le (w-v) v
      rw [sub_add_cancel] at h
      linarith
    exact (peak_error ha hk hg hε he hs hx hv hf h1).1

theorem core {a σ K ε : ℝ} (ha : 16 ≤ a) (hk : 0 < K) (hg : good a σ K)
    (hε : 0 < ε) (he : ε < 1) (hs : a*(K*Real.exp (-π*a/4)) ≤ min ε (1/2))
    (ht : (Real.log K + 9)*64 ≤ ε*a) :
    ∃ H : ℂ → ℂ, ∃ W : ℝ → ℝ, profile a σ (K+K^2+π*K^2) ε H W := by
  have ha' : 0 < a := by linarith
  have hq : 0 < q a := Real.exp_pos _
  have hs' : a*(K*q a) ≤ 1/2 := by
    apply le_trans _ (hs.trans (min_le_right _ _))
    apply mul_le_mul_of_nonneg_left _ ha'.le
    apply mul_le_mul_of_nonneg_left _ hk.le
    rw [q, Real.exp_le_exp]
    linarith [mul_pos pi_pos ha']
  have hb : K*q a ≤ 1/2 := by
    exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ a)).trans hs'
  obtain ⟨f,hf,hg'⟩ := graph ha' hg hb hs'
  let H := fun z => value a σ z (f z)
  let W := fun x : ℝ => (f (x:ℂ)).re
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      ‖(x:ℂ)‖ ≤ 16 ∧ |W x| ≤ 1 ∧ step a σ x (W x) = W x ∧
        H x = value a σ x (W x) := by
    have h1 : ‖(x:ℂ)‖ ≤ 12 := by rw [Complex.norm_of_nonneg hx.1]; linarith [hx.2]
    obtain ⟨hw,he'⟩ := hg' _ h1
    have h2 : ‖(x:ℂ)‖ ≤ 16 := by linarith
    have h3 : ((W x):ℂ) = f x := real_fixed ha' hg hb hs' x h2 _ hw he'
    exact ⟨h2, (Complex.abs_re_le_norm _).trans hw, by rw [h3, he'], by rw [h3]⟩
  have h4 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (he' : x = 0 ∨ x = 1/2) : W x = 0 := by
    obtain ⟨h1,h2,h3,_⟩ := hp x hx
    exact ends ha hk hg hε he (hs.trans (min_le_left _ _)) h1 h2 h3 he'
  refine ⟨H,W,?_,?_,?_,h4 0 (by simp) (.inl rfl),h4 (1/2) (by norm_num) (.inr rfl),?_⟩
  · intro z hz
    have h1 : ‖z‖ ≤ 12 := by simpa using hz
    have h2 : ‖z‖ < 13 := by linarith
    have hd := hf.differentiableAt (isOpen_ball.mem_nhds (by simpa using h2))
    have hl := l_comp (σ := σ) ha' hd
      ((hg.1 z (f z) (by linarith) (by linarith [(hg' z h1).1])).trans hb)
    exact (hl.sub (((hd.pow 2).const_mul (π:ℂ)).div_const a)).differentiableWithinAt
  · intro z hz
    obtain ⟨hw,he'⟩ := hg' z hz
    exact value_bound ha' hk hg hb (by linarith) hw he'
  · intro x hx
    rw [(hp x hx).2.2.2, real_value, Complex.ofReal_im]
  · intro x hx
    obtain ⟨h1,h2,h3,h4⟩ := hp x hx
    rw [h4]
    exact ⟨h2, real_vertical ha hk hg hε he (hs.trans (min_le_left _ _)) ht hb h1 h2 h3⟩

theorem build (K : ℝ) (hK : 0 < K) : ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ a : ℝ in atTop, ∀ σ : ℝ, good a σ K → ∃ H : ℂ → ℂ, ∃ W : ℝ → ℝ,
      profile a σ D ε H W := by
  refine ⟨K + K^2 + π*K^2, by positivity, ?_⟩
  intro ε hε he
  have hu : Tendsto (fun a : ℝ => (π/4)*a) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hv : Tendsto (fun a : ℝ => a*(K*Real.exp (-π*a/4))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul (4*K/π)
    rw [mul_zero] at h
    apply h.congr
    intro a
    rw [Function.comp_apply, pow_one, show -π*a/4 = -(π/4*a) by ring]
    field_simp
  have hw : Tendsto (fun a : ℝ => ε*a) atTop atTop := tendsto_id.const_mul_atTop hε
  filter_upwards [eventually_ge_atTop 16,
    hv.eventually (gt_mem_nhds (show 0 < min ε (1/2) by positivity)),
    hw.eventually_ge_atTop ((Real.log K+9)*64)] with a ha hs ht
  exact fun σ hg => core ha hK hg hε he hs.le ht

end
end Long173.Peak
