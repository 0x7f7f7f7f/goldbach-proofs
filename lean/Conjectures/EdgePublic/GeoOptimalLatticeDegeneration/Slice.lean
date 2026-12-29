import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Defs

namespace Long173.Slice
open MeasureTheory Filter Topology Real
noncomputable section

theorem contU (a σ p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    Continuous (Function.uncurry (fun x w => U a σ x w ^ p)) := by
  have hθ : Continuous (θ a σ) := continuous_iff_continuousAt.mpr fun z =>
    (differentiableAt_jacobiTheta₂_fst (τ := (⟨σ,a⟩:ℂ)) z ha).continuousAt
  have hv : Continuous (fun r : ℝ × ℝ => U a σ r.1 r.2) := by
    unfold U
    exact (hθ.comp (by fun_prop : Continuous (fun r : ℝ × ℝ =>
      (r.1:ℂ) + Complex.I * (r.2:ℂ)))).norm.mul (by fun_prop)
  exact hv.rpow_const (fun _ => Or.inr hp.le)

theorem contH (H : ℂ → ℂ) (p : ℝ) (hH : DifferentiableOn ℂ H (Metric.closedBall 0 12)) :
    ContinuousOn (fun x : ℝ => Real.exp (p * (H (x:ℂ)).re)) (Set.Icc 0 1) := by
  have hmaps : Set.MapsTo (fun x : ℝ => (x:ℂ)) (Set.Icc (0:ℝ) 1) (Metric.closedBall 0 12) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2]
  have hc := hH.continuousOn.comp' Complex.continuous_ofReal.continuousOn hmaps
  exact Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc))

theorem Jpos (H : ℂ → ℂ) (p : ℝ) (hH : DifferentiableOn ℂ H (Metric.closedBall 0 12)) :
    0 < J H p :=
  intervalIntegral.integral_pos zero_lt_one (contH H p hH) (fun _ _ => (Real.exp_pos _).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

theorem gauss (a p c v w l r : ℝ) (ha : 0 < a) (hp : 0 < p) :
    (∫ x in l..r, Real.exp (v-c*(x-w)^2/a) ^ p) =
      Real.exp (p*v) * Real.sqrt (a/p) *
        ∫ t in (l-w)/Real.sqrt (a/p)..(r-w)/Real.sqrt (a/p), Real.exp (-c*t^2) := by
  let s := Real.sqrt (a/p)
  have hs : 0 < s := by unfold s; positivity
  let f := fun t : ℝ => Real.exp (-c*t^2)
  have he : (fun x => Real.exp (v-c*(x-w)^2/a) ^ p) =
      (fun x => Real.exp (p*v) * f ((x-w)/s)) := by
    funext x
    dsimp only [f, s]
    rw [← Real.exp_mul, ← Real.exp_add, div_pow, Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
    ring
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => f (x/s)) w,
    intervalIntegral.integral_comp_div f hs.ne', smul_eq_mul, ← mul_assoc]

theorem hi (a p c v w : ℝ) (ha : 0 < a) (hp : 0 < p) (hc : 0 < c)
    (f : ℝ → ℝ) (hf : Continuous (fun x => f x ^ p)) (hn : ∀ x, 0 ≤ f x)
    (he : ∀ x ∈ cell a, f x ≤ Real.exp (v-c*(x-w)^2/a)) :
    (∫ x in -a/2..a/2, f x ^ p) ≤
      (Real.sqrt (a/p) * Real.sqrt (Real.pi/c)) * Real.exp (p*v) := by
  have hle : -a/2 ≤ a/2 := by linarith
  have hg : Continuous (fun x => Real.exp (v-c*(x-w)^2/a) ^ p) :=
    (show Continuous (fun x => Real.exp (v-c*(x-w)^2/a)) by fun_prop).rpow_const
      (fun _ => Or.inr hp.le)
  refine (intervalIntegral.integral_mono_on hle (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) (fun x hx => Real.rpow_le_rpow (hn x) (he x hx) hp.le)).trans ?_
  rw [gauss _ _ _ _ _ _ _ ha hp]
  have hlim : (-a/2-w)/Real.sqrt (a/p) ≤ (a/2-w)/Real.sqrt (a/p) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hle w) (Real.sqrt_nonneg _)
  rw [intervalIntegral.integral_of_le hlim]
  have hbound := setIntegral_le_integral
    (s := Set.Ioc ((-a/2-w)/Real.sqrt (a/p)) ((a/2-w)/Real.sqrt (a/p)))
    (integrable_exp_neg_mul_sq hc) (ae_of_all _ (fun _ => (Real.exp_pos _).le))
  rw [integral_gaussian] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ Real.exp (p*v) * Real.sqrt (a/p))).trans_eq ?_
  ring

theorem lo (a p c v w k : ℝ) (ha : 4 ≤ a) (hp : 0 < p) (hw : |w| ≤ 1)
    (f : ℝ → ℝ) (hf : Continuous (fun x => f x ^ p)) (hn : ∀ x, 0 ≤ f x)
    (he : ∀ x, |x-w| ≤ a/16 → Real.exp (v-c*(x-w)^2/a) ≤ f x)
    (hb : k ≤ ∫ t in -(a/16/Real.sqrt (a/p))..(a/16/Real.sqrt (a/p)), Real.exp (-c*t^2)) :
    (Real.sqrt (a/p) * k) * Real.exp (p*v) ≤ (∫ x in -a/2..a/2, f x ^ p) := by
  have hapos : 0 < a := by linarith
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  have hle : w-a/16 ≤ w+a/16 := by linarith
  have hg : Continuous (fun x => Real.exp (v-c*(x-w)^2/a) ^ p) :=
    (show Continuous (fun x => Real.exp (v-c*(x-w)^2/a)) by fun_prop).rpow_const
      (fun _ => Or.inr hp.le)
  have hmid : ∀ x ∈ Set.Icc (w-a/16) (w+a/16),
      Real.exp (v-c*(x-w)^2/a) ^ p ≤ f x ^ p := by
    intro x hx
    apply Real.rpow_le_rpow (Real.exp_pos _).le _ hp.le
    apply he
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (by linarith) hle (by linarith)
    (ae_of_all _ (fun x => Real.rpow_nonneg (hn x) p)) (hf.intervalIntegrable _ _))
  refine le_trans ?_ (intervalIntegral.integral_mono_on hle (hg.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) hmid)
  rw [gauss _ _ _ _ _ _ _ hapos hp, show w-a/16-w = -(a/16) by ring,
    show w+a/16-w = a/16 by ring, neg_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ Real.exp (p*v) * Real.sqrt (a/p)))
  exact le_of_eq (by ring)

theorem collapse (a p k : ℝ) (ha : 0 < a) (hp : 0 < p) (H : ℂ → ℂ) :
    (∫ x in (0:ℝ)..1, (Real.sqrt (a/p) * k) * Real.exp (p * (H (x:ℂ)).re)) / a =
      k / Real.sqrt (p*a) * J H p := by
  rw [intervalIntegral.integral_const_mul, J, Real.sqrt_div ha.le, Real.sqrt_mul hp.le]
  have hs : 0 < Real.sqrt a := by positivity
  have ht : 0 < Real.sqrt p := by positivity
  field_simp
  rw [Real.sq_sqrt ha.le]
  ring

theorem outer (a σ p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    IntervalIntegrable (fun x => ∫ w in -a/2..a/2, U a σ x w ^ p) volume 0 1 :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun x w => U a σ x w ^ p) (contU a σ p ha hp) (-a/2) (a/2)).intervalIntegrable _ _

theorem prof (a p t : ℝ) (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H (Metric.closedBall 0 12)) :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt (a/p) * t) *
      Real.exp (p * (H (x:ℂ)).re)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact continuousOn_const.mul (contH H p hH)

theorem row (a σ p x : ℝ) (ha : 0 < a) (hp : 0 < p) : Continuous (fun w => U a σ x w ^ p) :=
  by
    have h := (contU a σ p ha hp).comp (show Continuous (fun w : ℝ => (x,w)) by fun_prop)
    simpa only [Function.comp_def, Function.uncurry] using h

theorem nonneg (a σ p : ℝ) (ha : 0 < a) : 0 ≤ I a σ p := by
  apply div_nonneg _ ha.le
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x _
  apply intervalIntegral.integral_nonneg (by linarith : -a/2 ≤ a/2)
  intro w _
  unfold U
  positivity

theorem upperI (a σ p ε : ℝ) (ha : 4 ≤ a) (hp : 0 < p) (hε : ε < 1)
    (H : ℂ → ℂ) (W : ℝ → ℝ)
    (hH : DifferentiableOn ℂ H (Metric.closedBall 0 12)) (hv : vertical a σ ε H W) :
    I a σ p ≤ Real.sqrt (Real.pi/(Real.pi-ε)) / Real.sqrt (p*a) * J H p := by
  have hapos : 0 < a := by linarith
  have hc : 0 < Real.pi-ε := by linarith [Real.pi_gt_three]
  let t := Real.sqrt (Real.pi/(Real.pi-ε))
  refine le_trans ?_ (collapse a p t hapos hp H).le
  apply div_le_div_of_nonneg_right _ hapos.le
  refine intervalIntegral.integral_mono_on zero_le_one (outer a σ p hapos hp) (prof a p t H hH) ?_
  intro x hx
  exact hi a p (Real.pi-ε) (H (x:ℂ)).re (W x) hapos hp hc (U a σ x)
    (row a σ p x hapos hp) (by intro w; unfold U; positivity) (hv x hx).2.1

theorem lowerI (a σ p ε k : ℝ) (ha : 4 ≤ a) (hp : 0 < p)
    (H : ℂ → ℂ) (W : ℝ → ℝ)
    (hH : DifferentiableOn ℂ H (Metric.closedBall 0 12)) (hv : vertical a σ ε H W)
    (hb : k ≤ ∫ t in -(a/16/Real.sqrt (a/p))..(a/16/Real.sqrt (a/p)),
      Real.exp (-(Real.pi+ε)*t^2)) :
    k / Real.sqrt (p*a) * J H p ≤ I a σ p := by
  have hapos : 0 < a := by linarith
  refine (collapse a p k hapos hp H).ge.trans ?_
  apply div_le_div_of_nonneg_right _ hapos.le
  refine intervalIntegral.integral_mono_on zero_le_one (prof a p k H hH) (outer a σ p hapos hp) ?_
  intro x hx
  exact lo a p (Real.pi+ε) (H (x:ℂ)).re (W x) k ha hp (hv x hx).1 (U a σ x)
    (row a σ p x hapos hp) (by intro w; unfold U; positivity) (hv x hx).2.2 hb

theorem coefficient (b : ℝ) (hb : 1 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ Real.sqrt (Real.pi / (Real.pi - ε))^2 / b <
      Real.sqrt (Real.pi / (Real.pi + ε)) := by
  have hb0 : 0 < b := by linarith
  have h1 : Tendsto (fun ε : ℝ => Real.sqrt (Real.pi / (Real.pi - ε))^2 / b)
      (𝓝[>] (0:ℝ)) (𝓝 (1/b)) := by
    have hd : ContinuousAt (fun ε : ℝ => Real.sqrt (Real.pi / (Real.pi - ε))^2 / b) 0 := by
      have : Real.pi - 0 ≠ 0 := by linarith [Real.pi_pos]
      fun_prop (disch := assumption)
    simpa only [ContinuousWithinAt, sub_zero, div_self Real.pi_ne_zero, Real.sqrt_one, one_pow] using
      hd.continuousWithinAt (s := Set.Ioi 0)
  have h2 : Tendsto (fun ε : ℝ => Real.sqrt (Real.pi / (Real.pi + ε)))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hd : ContinuousAt (fun ε : ℝ => Real.sqrt (Real.pi / (Real.pi + ε))) 0 := by
      have : Real.pi + 0 ≠ 0 := by linarith [Real.pi_pos]
      fun_prop (disch := assumption)
    simpa only [ContinuousWithinAt, add_zero, div_self Real.pi_ne_zero, Real.sqrt_one] using
      hd.continuousWithinAt (s := Set.Ioi 0)
  have he : 1/b < 1 := (div_lt_one hb0).mpr hb
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ht' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε', he'⟩ := (ht.and (ht'.and (h1.eventually_lt h2 he))).exists
  exact ⟨ε, hε, hε', he'⟩

theorem fullMass (c k : ℝ) (hc : 0 < c) (hk : k < Real.sqrt (Real.pi/c)) :
    ∃ R : ℝ, 4 ≤ R ∧ ∀ a p : ℝ, R ≤ a → R ≤ p →
      k ≤ ∫ t in -(a/16/Real.sqrt (a/p))..(a/16/Real.sqrt (a/p)), Real.exp (-c*t^2) := by
  have hl : Tendsto (fun t : ℝ => ∫ x in -t..t, Real.exp (-c*x^2)) atTop
      (𝓝 (Real.sqrt (Real.pi/c))) := by
    rw [← integral_gaussian]
    exact intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hc)
      tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds hk))
  let R := max 4 (16*T)
  have hr : 4 ≤ R := le_max_left _ _
  refine ⟨R, hr, ?_⟩
  intro a p ha hp
  have hR : 0 < R := by linarith
  have hapos := hR.trans_le ha
  have hppos := hR.trans_le hp
  have he : a/16/Real.sqrt (a/p) = Real.sqrt (a*p)/16 := by
    rw [Real.sqrt_div hapos.le, Real.sqrt_mul hapos.le]
    field_simp
    rw [Real.sq_sqrt hapos.le]
  apply le_of_lt
  apply hT
  rw [he]
  have hs : R ≤ Real.sqrt (a*p) := by
    calc
      _ = Real.sqrt (R*R) := (Real.sqrt_mul_self hR.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul ha hp hR.le hapos.le)
  linarith [show 16*T ≤ R from le_max_right _ _]

theorem divide (a p x y t b : ℝ) (ha : 0 < a) (hp : 0 < p) (hy : 0 < y)
    (ht : 0 < t) (hb : 0 < b) :
    (t / Real.sqrt (p*a) * x)^2 / (t^2/b / Real.sqrt (2*p*a) * y) =
      b * Real.sqrt (2/(p*a)) * (x^2 / y) := by
  rw [mul_assoc 2 p a, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem upper (b : ℝ) (hb : 1 < b) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∃ R : ℝ, 4 ≤ R ∧ ∀ a σ p : ℝ, R ≤ a → R ≤ p → ∀ H : ℂ → ℂ, ∀ W : ℝ → ℝ,
    DifferentiableOn ℂ H (Metric.closedBall 0 12) → vertical a σ ε H W →
      G a σ p ≤ b * Real.sqrt (2/(p*a)) * (J H p ^ 2 / J H (2*p)) := by
  obtain ⟨ε, hε, hε', hco⟩ := coefficient b hb
  let t := Real.sqrt (Real.pi / (Real.pi - ε))
  have hb0 : 0 < b := by linarith
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos Real.pi_pos (by linarith [Real.pi_gt_three]))
  obtain ⟨R, hR, hfull⟩ := fullMass (Real.pi+ε) (t^2/b) (by positivity) hco
  refine ⟨ε, hε, hε', R, hR, ?_⟩
  intro a σ p ha hp H W hH hv
  have hapos : 0 < a := by linarith
  have hppos : 0 < p := by linarith
  have h2 : 0 < 2*p := by positivity
  have hj := Jpos H (2*p) hH
  have hlo := lowerI a σ (2*p) ε (t^2/b) (hR.trans ha) h2 H W hH hv
    (hfull a (2*p) ha (by linarith))
  have hhi := upperI a σ p ε (hR.trans ha) hppos hε' H W hH hv
  have hlow : 0 < t^2/b / Real.sqrt (2*p*a) * J H (2*p) := by positivity
  refine le_trans ?_ (divide a p (J H p) (J H (2*p)) t b hapos hppos hj ht hb0).le
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (nonneg a σ p hapos) hhi 2)
    (hlow.trans_le hlo).le).trans (div_le_div_of_nonneg_left (sq_nonneg _) hlow hlo)

end
end Long173.Slice
