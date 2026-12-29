import Mathlib

namespace Half116

open MeasureTheory Real Set

theorem identity (a : ℝ) (ha : 0 < a) :
    (∫ t in Set.Ioi (0:ℝ), Real.cosh (t/2) * Real.exp (-a * Real.cosh t)) =
      Real.exp (-a) * Real.sqrt (Real.pi/2) / Real.sqrt a := by
  let u (t : ℝ) := 2*sinh (t/2)
  have hu : u '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mul_pos two_pos (sinh_pos_iff.mpr (div_pos ht two_pos))
    · intro hx
      refine ⟨2*arsinh (x/2), mul_pos two_pos (arsinh_pos_iff.mpr (div_pos hx two_pos)), ?_⟩
      unfold u
      rw [mul_div_cancel_left₀ _ two_ne_zero, sinh_arsinh, mul_div_cancel₀ _ two_ne_zero]
  have hd (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt u (cosh (t/2)) (Ioi 0) t := by
    have h := (((hasDerivAt_id' t).div_const 2).sinh.const_mul 2)
    convert h.hasDerivWithinAt using 1
    ring
  have hm : MonotoneOn u (Ioi 0) := by
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left
      (sinh_le_sinh.mpr (div_le_div_of_nonneg_right hxy two_pos.le)) two_pos.le
  have hc (t : ℝ) : cosh t = 1 + (u t)^2 / 2 := by
    have h := Real.cosh_two_mul (t/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    unfold u
    nlinarith [Real.cosh_sq_sub_sinh_sq (t/2)]
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm
    (fun x : ℝ => exp (-a) * exp (-(a/2)*x^2))
  rw [hu] at hsub
  calc
    _ = ∫ t in Ioi 0, cosh (t/2) • (exp (-a) * exp (-(a/2)*(u t)^2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [smul_eq_mul, hc t, ← exp_add]
      ring_nf
    _ = ∫ x in Ioi (0:ℝ), exp (-a) * exp (-(a/2)*x^2) := hsub.symm
    _ = _ := by
      rw [integral_const_mul, integral_gaussian_Ioi,
        show π / (a/2) = 2^2 * (π/2 / a) by field_simp,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
        Real.sqrt_div (by positivity : 0 ≤ π/2)]
      ring

end Half116

namespace Kernel116

open MeasureTheory Set Filter Topology

noncomputable def K (a : ℝ) := ∫ t in Ioi (0:ℝ), Real.exp (-a * Real.cosh t)

noncomputable def J (a : ℝ) := ∫ t in Ioi (0:ℝ), Real.cosh t * Real.exp (-a * Real.cosh t)

theorem majorant (a x t : ℝ) (ha : 0 < a) (hx : a/2 ≤ x) :
    Real.cosh t * (Real.cosh t * Real.exp (-x * Real.cosh t)) ≤
      (8/a)^2 * Real.exp ((-a/8)*t) := by
  let c := Real.cosh t
  have hc : 0 < c := Real.cosh_pos _
  have ht : t ≤ 2*c := by
    dsimp only [c]
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
  have he : c ≤ (8/a)*Real.exp (a/8*c) := by
    calc
      c = (8/a)*(a/8*c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a/8*c)])
        (by positivity)
  calc
    _ = c^2 * Real.exp (-x*c) := by rw [sq, mul_assoc]
    _ ≤ ((8/a)*Real.exp (a/8*c))^2 * Real.exp (-x*c) := by gcongr
    _ = (8/a)^2 * (Real.exp (a/8*c) * Real.exp (a/8*c) * Real.exp (-x*c)) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left ht ha.le, mul_le_mul_of_nonneg_right hx hc.le]

theorem rule (a : ℝ) (ha : 0 < a) (v : ℝ → ℝ) (hc : Continuous v)
    (hv : ∀ t, 0 ≤ v t ∧ v t ≤ Real.cosh t) :
    IntegrableOn (fun t => v t * Real.exp (-a * Real.cosh t)) (Ioi (0:ℝ)) ∧
    HasDerivAt (fun x => ∫ t in Ioi (0:ℝ), v t * Real.exp (-x * Real.cosh t))
      (-(∫ t in Ioi (0:ℝ), v t * (Real.cosh t * Real.exp (-a * Real.cosh t)))) a := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let D := fun t : ℝ => (8/a)^2 * Real.exp ((-a/8)*t)
  let F := fun (x t : ℝ) => v t * Real.exp (-x * Real.cosh t)
  let G := fun (x t : ℝ) => -(v t * (Real.cosh t * Real.exp (-x * Real.cosh t)))
  have hF (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
  have hG : Continuous (G a) := by unfold G; fun_prop
  have hD : Integrable D μ := by
    have hi : Integrable (fun t => Real.exp ((-a/8)*t)) μ :=
      integrableOn_exp_mul_Ioi (by linarith : -a/8 < 0) 0
    exact hi.const_mul _
  have hgb (t x : ℝ) (hx : a/2 ≤ x) : ‖G x t‖ ≤ D t := by
    have hvt := (hv t).1
    have hct := Real.cosh_pos t
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hv t).2 (by positivity)).trans (majorant a x t ha hx)
  have hfi : Integrable (F a) μ := by
    apply hD.mono' (hF a).aestronglyMeasurable
    filter_upwards with t
    have hvt := (hv t).1
    have hct := Real.cosh_pos t
    apply le_trans _ (hgb t a (by linarith))
    dsimp only [F, G]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_cosh _)) hvt
  have hder (t x : ℝ) : HasDerivAt (fun y => F y t) (G x t) x := by
    have hh := (((hasDerivAt_id' x).neg.mul_const (Real.cosh t)).exp).const_mul (v t)
    apply hh.congr_deriv
    dsimp only [G, Pi.neg_apply]
    ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := μ) (Ioi_mem_nhds (by linarith : a/2 < a))
    (Eventually.of_forall (fun x => (hF x).aestronglyMeasurable)) hfi
    hG.aestronglyMeasurable
    (Eventually.of_forall (fun t x hx => hgb t x (le_of_lt hx))) hD
    (Eventually.of_forall (fun t x _ => hder t x))
  refine ⟨hfi, ?_⟩
  simpa only [F, G, μ, integral_neg] using hres.2

theorem first (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t => Real.exp (-a * Real.cosh t)) (Ioi (0:ℝ)) ∧
      HasDerivAt K (-J a) a := by
  unfold K J
  simpa only [one_mul] using
    rule a ha (fun _ => 1) continuous_const (fun t => ⟨zero_le_one, Real.one_le_cosh t⟩)

theorem kernel (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t => Real.exp (-a * Real.cosh t)) (Ioi (0:ℝ)) ∧
    IntegrableOn (fun t => Real.cosh t * Real.exp (-a * Real.cosh t)) (Ioi (0:ℝ)) ∧
    HasDerivAt K (-J a) a ∧ DifferentiableAt ℝ (deriv K) a ∧ 0 ≤ deriv (deriv K) a := by
  obtain ⟨hk, hk'⟩ := first a ha
  obtain ⟨hj, hj'⟩ := rule a ha Real.cosh Real.continuous_cosh
    (fun t => ⟨(Real.cosh_pos t).le, le_rfl⟩)
  have he : deriv K =ᶠ[𝓝 a] -J := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact (first x hx).2.deriv
  have hh := hj'.neg.congr_of_eventuallyEq he
  refine ⟨hk, hj, hk', hh.differentiableAt, ?_⟩
  rw [hh.deriv, neg_neg]
  apply integral_nonneg
  intro t
  change 0 ≤ Real.cosh t * (Real.cosh t * Real.exp (-a * Real.cosh t))
  have hct := Real.cosh_pos t
  positivity

end Kernel116

namespace Exp116

theorem compare (A C δ : ℝ) (hA : 0 < A) (hC : 0 < C) (hd : 0 < δ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ a ∈ Set.Icc r (r+Real.log r),
      (1+a)*(C*Real.exp (-(1+δ)*r)) ≤ A*(Real.exp (-a)*Real.sqrt (Real.pi/2)/Real.sqrt a) := by
  have ht : Filter.Tendsto (fun r : ℝ => δ*r) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hd
  have ht' : Filter.Tendsto (fun r : ℝ => 6*C*((δ*r)^3 * Real.exp (-(δ*r))))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp ht).const_mul (6*C))
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (ht'.eventually_le_const
    (show 0 < δ^3 * (A*Real.sqrt (Real.pi/2)) by positivity))
  refine ⟨max 2 R, le_max_left _ _, ?_⟩
  intro r hr a ha
  obtain ⟨hr2,hrR⟩ := max_le_iff.mp hr
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := hr0.trans_le ha.1
  have h₁ : 1+a ≤ 3*r := by linarith [ha.2, Real.log_le_sub_one_of_pos hr0]
  have h₂ : Real.sqrt a ≤ 2*r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [ha.2, Real.log_le_sub_one_of_pos hr0]⟩
  have he : Real.exp (-(1+δ)*r+a) ≤ Real.exp (-(δ*r))*r := by
    calc
      _ ≤ Real.exp (-(δ*r)+Real.log r) := Real.exp_le_exp.mpr (by linarith [ha.2])
      _ = _ := by rw [Real.exp_add, Real.exp_log hr0]
  rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos_of_pos ha0)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos a)
  calc
    _ = (1+a)*C*Real.sqrt a*Real.exp (-(1+δ)*r+a) := by rw [Real.exp_add]; ring
    _ ≤ (3*r)*C*(2*r)*(Real.exp (-(δ*r))*r) := by gcongr
    _ = 6*C*(r^3*Real.exp (-(δ*r))) := by ring
    _ ≤ A * Real.sqrt (Real.pi/2) := by
      apply le_of_mul_le_mul_left _ (pow_pos hd 3)
      calc
        _ = 6*C*((δ*r)^3 * Real.exp (-(δ*r))) := by ring
        _ ≤ _ := hR r hrR
    _ = A*(Real.exp (-a)*Real.sqrt (Real.pi/2))*Real.exp a := by
      rw [Real.exp_neg]
      field_simp

end Exp116

namespace Root116

theorem controls {x y ε : ℝ} (hy : 0 < y) (he : ε ≤ 1/2) (h : |x-y| ≤ ε*y) :
    y ≤ 2*x ∧ x ≤ 2*y := by
  have hb := mul_le_mul_of_nonneg_right he hy.le
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem logRatio {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he0 : 0 ≤ ε) (he : ε ≤ 1/2) (h : |x-y| ≤ ε*y) :
    |Real.log x - Real.log y| ≤ 2*ε := by
  rw [abs_sub_le_iff]
  constructor
  · rw [← Real.log_div hx.ne' hy.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one hy.ne', div_le_iff₀ hy]
    exact (abs_le.mp h).2.trans (mul_le_mul_of_nonneg_right (by linarith) hy.le)
  · rw [← Real.log_div hy.ne' hx.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one hx.ne', div_le_iff₀ hx]
    calc
      y-x ≤ ε*y := (abs_sub_le_iff.mp h).2
      _ ≤ ε*(2*x) := mul_le_mul_of_nonneg_left (controls hy he h).1 he0
      _ = _ := by ring

theorem logLocation {k B r a : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hr : 0 < r) (hl : 1 ≤ Real.log r) (hb : B/r ≤ 1/2)
    (ha : a ∈ Set.Icc r (r+Real.log r))
    (herr : |Real.exp (-r) - k * Real.sqrt a * Real.exp (-a)| ≤
      (B/r) * (k * Real.sqrt a * Real.exp (-a))) :
    |a-r-Real.log r/2-Real.log k| ≤ (2*B+1)*Real.log r/r := by
  have ha0 : 0 < a := hr.trans_le ha.1
  have h := logRatio (Real.exp_pos _) (by positivity) (by positivity) hb herr
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hk.ne' (by positivity), Real.log_sqrt ha0.le, Real.log_exp] at h
  have hinc := Real.log_le_log hr ha.1
  have hdiff : Real.log a - Real.log r ≤ Real.log r/r := by
    rw [← Real.log_div ha0.ne' hr.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one hr.ne', div_le_div_iff_of_pos_right hr]
    linarith [ha.2]
  have hB' : 2*(B/r) ≤ 2*B*Real.log r/r := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) hr.le
  rw [add_mul, one_mul, add_div]
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem locate (k B : ℝ) (hk : 0 < k) (hB : 0 < B) :
    ∃ R M : ℝ, 1 < R ∧ 0 < M ∧ ∀ r : ℝ, R ≤ r → ∀ G : ℝ → ℝ,
    ContinuousOn G (Set.Icc r (r+Real.log r)) →
    StrictAntiOn G (Set.Icc r (r+Real.log r)) →
    (∀ a ∈ Set.Icc r (r+Real.log r), |G a - k * Real.sqrt a * Real.exp (-a)| ≤
      (B/r) * (k * Real.sqrt a * Real.exp (-a))) →
    ∃ a, (a ∈ Set.Icc r (r+Real.log r) ∧ G a = Real.exp (-r)) ∧
      (∀ x, (x ∈ Set.Icc r (r+Real.log r) ∧ G x = Real.exp (-r)) → x = a) ∧
      |a-r-Real.log r/2-Real.log k| ≤ M*Real.log r/r := by
  refine ⟨max 3 (max (2*B) (max ((2/k)^2) (8*k^2))), 2*B+1,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_max_left _ _), by positivity, ?_⟩
  intro r hr G hcont hanti herr
  simp only [max_le_iff] at hr
  obtain ⟨hr3,hbr,hkr,hkr'⟩ := hr
  have hr0 : 0 < r := by linarith
  have hl : 1 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).mpr
    (Real.exp_one_lt_three.le.trans hr3)
  have hb : B/r ≤ 1/2 := (div_le_iff₀ hr0).mpr (by linarith)
  have hle : r ≤ r+Real.log r := by linarith
  have hleft : Real.exp (-r) ≤ G r := by
    have h1 : 2 ≤ k * Real.sqrt r :=
      (div_le_iff₀' hk).mp ((Real.le_sqrt (by positivity) hr0.le).mpr hkr)
    have h2 := (controls (by positivity) hb (herr r ⟨le_rfl, hle⟩)).1
    linarith only [h2, mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-r)).le]
  have hright : G (r+Real.log r) ≤ Real.exp (-r) := by
    have h1 : 2 * (k * Real.sqrt (r+Real.log r)) ≤ r := by
      rw [← mul_assoc, ← le_div_iff₀' (by positivity), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h2 : r+Real.log r ≤ 2*r := by linarith [Real.log_le_sub_one_of_pos hr0]
      calc
        _ ≤ 2*r*(2*k)^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = 8*k^2*r := by ring
        _ ≤ r*r := mul_le_mul_of_nonneg_right hkr' hr0.le
        _ = r^2 := by ring
    have hr' : 0 < r+Real.log r := hr0.trans_le hle
    refine (controls (by positivity) hb (herr _ ⟨hle,le_rfl⟩)).2.trans ?_
    rw [show -(r+Real.log r) = -r-Real.log r by ring, Real.exp_sub, Real.exp_log hr0,
      ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hr0]
    calc
      _ = (2 * (k * Real.sqrt (r+Real.log r))) * Real.exp (-r) := by ring
      _ ≤ r * Real.exp (-r) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨a,ha,hga⟩ := intermediate_value_Icc' hle hcont
    (show Real.exp (-r) ∈ Set.Icc _ _ from ⟨hright,hleft⟩)
  refine ⟨a, ⟨ha,hga⟩, ?_, ?_⟩
  · intro x hx
    exact hanti.injOn hx.1 ha (hx.2.trans hga.symm)
  · apply logLocation hk hB hr0 hl hb ha
    rw [← hga]
    exact herr a ha

end Root116

namespace Press116

open MeasureTheory Set Filter Topology Kernel116

noncomputable def base (a : ℝ) := Real.exp (-a) * Real.sqrt (Real.pi/2) / Real.sqrt a

theorem positive {a : ℝ} (ha : 0 < a) : 0 < base a := by
  unfold base
  positivity
theorem sandwich (a : ℝ) (ha : 0 < a) :
    0 ≤ K a ∧ K a ≤ base a ∧ base a ≤ J a := by
  obtain ⟨hi, hj, -⟩ := kernel a ha
  let F := fun t => Real.cosh (t/2) * Real.exp (-a * Real.cosh t)
  have hle (t : ℝ) : F t ≤ Real.cosh t * Real.exp (-a * Real.cosh t) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [Real.cosh_le_cosh, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg t]
  have hF : IntegrableOn F (Ioi (0:ℝ)) := by
    refine Integrable.mono' hj (Continuous.aestronglyMeasurable (by unfold F; fun_prop)) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.cosh_pos (t/2)) (Real.exp_pos _))]
    exact hle t
  have hh : base a = ∫ t in Ioi (0:ℝ), F t := (Half116.identity a ha).symm
  rw [hh]
  refine ⟨integral_nonneg fun t => (Real.exp_pos _).le, integral_mono hi hF ?_, integral_mono hF hj hle⟩
  intro t
  exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_cosh _)

theorem point (a t : ℝ) (ha : 0 < a) :
    Real.cosh t * Real.exp (-a * Real.cosh t) - Real.exp (-a * Real.cosh t) ≤
      (2/a * Real.exp (-(a/2))) * Real.exp (-(a/2) * Real.cosh t) := by
  let y := a / 2 * (Real.cosh t - 1)
  have h : Real.cosh t - 1 ≤ 2/a * Real.exp y := by
    have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    unfold y at h1
    linarith
  calc
    _ = (Real.cosh t - 1) * Real.exp (-a * Real.cosh t) := by ring
    _ ≤ (2/a * Real.exp y) * Real.exp (-a * Real.cosh t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      unfold y
      ring

theorem scale (a : ℝ) (ha : 0 < a) :
    2/a * Real.exp (-(a/2)) * base (a/2) ≤ 4/a * base a := by
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  calc
    _ = (2/a * base a) * Real.sqrt 2 := by
      unfold base
      rw [Real.sqrt_div ha.le 2, div_div_eq_mul_div,
        show Real.exp (-a) = Real.exp (-(a/2)) * Real.exp (-(a/2)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    _ ≤ (2/a * base a) * 2 :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity) (positive ha).le)
    _ = _ := by ring

theorem gap (a : ℝ) (ha : 0 < a) :
    J a - base a ≤ 4/a * base a := by
  obtain ⟨hi, hj, -⟩ := kernel a ha
  have hi2 := (kernel (a/2) (by positivity)).1
  let c := 2/a * Real.exp (-(a/2))
  calc
    _ ≤ J a - K a := sub_le_sub_left (sandwich a ha).2.1 _
    _ ≤ c * K (a/2) := by
      unfold K J
      rw [← integral_sub hj hi, ← integral_const_mul]
      exact integral_mono (hj.sub hi) (hi2.const_mul c) (fun t => point a t ha)
    _ ≤ c * base (a/2) := mul_le_mul_of_nonneg_left
      (sandwich _ (by positivity : 0 < a/2)).2.1 (by unfold c; positivity)
    _ ≤ _ := scale _ ha

theorem algebra {a A S F f g u v z : ℝ} (ha : 0 < a) (hA : 0 < A) (hS : 0 < S)
    (hF0 : 0 ≤ F) (hF : F ≤ S) (hf : S ≤ f) (hf' : f - S ≤ 4/a * S)
    (hg : 0 ≤ g)
    (he : (1+a) * (|u - 3*A*F| + |v - 3*A*(-f)| + |z - 3*A*g|) ≤ A*S) :
    v - a * z < 0 ∧ |u - a*v/2 - 3*A*a/2 * S| ≤ 10*A*S := by
  let E := |u - 3*A*F| + |v - 3*A*(-f)| + |z - 3*A*g|
  have he1 : |u - 3*A*F| + a * |v - 3*A*(-f)| ≤ A*S := by
    have h1 : |u - 3*A*F| ≤ E := by unfold E; linarith [abs_nonneg (v - 3*A*(-f)),abs_nonneg (z - 3*A*g)]
    have h2 : |v - 3*A*(-f)| ≤ E := by unfold E; linarith [abs_nonneg (u - 3*A*F),abs_nonneg (z - 3*A*g)]
    exact (add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha.le)).trans
      ((show E+a*E = (1+a)*E by ring).le.trans he)
  have he2 : |v - 3*A*(-f)| + a * |z - 3*A*g| ≤ A*S := by
    have h1 : |v - 3*A*(-f)| ≤ E := by unfold E; linarith [abs_nonneg (u - 3*A*F),abs_nonneg (z - 3*A*g)]
    have h2 : |z - 3*A*g| ≤ E := by unfold E; linarith [abs_nonneg (u - 3*A*F),abs_nonneg (v - 3*A*(-f))]
    exact (add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha.le)).trans
      ((show E+a*E = (1+a)*E by ring).le.trans he)
  have hf1 : a * (f-S) ≤ 4*S := by
    rw [div_mul_eq_mul_div] at hf'
    exact (le_div_iff₀' ha).mp hf'
  have hAS := mul_pos hA hS
  constructor
  · linarith only [he2, hAS, mul_le_mul_of_nonneg_left hf hA.le,
      mul_nonneg (mul_pos ha hA).le hg,
      le_abs_self (v - 3*A*(-f)),
      mul_le_mul_of_nonneg_left (neg_le_abs (z - 3*A*g)) ha.le]
  · have ha1 := mul_nonneg ha.le (abs_nonneg (v - 3*A*(-f)))
    apply abs_le.mpr
    constructor
    · linarith only [he1, ha1, hAS, mul_nonneg hA.le hF0, neg_le_abs (u - 3*A*F),
        mul_le_mul_of_nonneg_left (le_abs_self (v - 3*A*(-f))) ha.le,
        mul_le_mul_of_nonneg_left hf (mul_pos hA ha).le]
    · linarith only [he1, ha1, mul_le_mul_of_nonneg_left hF hA.le, le_abs_self (u - 3*A*F),
        mul_le_mul_of_nonneg_left (neg_le_abs (v - 3*A*(-f))) ha.le,
        mul_le_mul_of_nonneg_left hf1 hA.le]

theorem pressure (a A : ℝ) (ha : 0 < a) (hA : 0 < A) (Φ : ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) :
    let j := fun t => Φ t - 3*A*K t
    (1+a)*(|j a| + |deriv j a| + |deriv (deriv j) a|) ≤ A*base a →
    deriv (fun t => Φ t - t * deriv Φ t/2) a < 0 ∧
      |Φ a - a*deriv Φ a/2 - 3*A*a/2 * base a| ≤ 10*A*base a := by
  intro j he
  obtain ⟨_, _, hk, hdk, hg⟩ := kernel a ha
  have hφ := hΦ.differentiable (by norm_num)
  have hφ' := hΦ.differentiable_deriv_two
  have h1 : deriv j =ᶠ[𝓝 a] fun x => deriv Φ x - 3*A*deriv K x := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    have hx' := (first x hx).2.differentiableAt.hasDerivAt
    exact ((hφ x).hasDerivAt.sub (hx'.const_mul (3*A))).deriv
  have h2 : deriv (deriv j) a = deriv (deriv Φ) a - 3*A*deriv (deriv K) a :=
    h1.deriv_eq.trans ((hφ' a).hasDerivAt.sub (hdk.hasDerivAt.const_mul (3*A))).deriv
  rw [h2, h1.eq_of_nhds, hk.deriv] at he
  obtain ⟨hF, hF', hf⟩ := sandwich a ha
  have z := algebra ha hA (positive ha) hF hF' hf (gap a ha) hg
    (u := Φ a) (v := deriv Φ a) (z := deriv (deriv Φ) a) he
  refine ⟨?_, z.2⟩
  have d := ((hφ a).hasDerivAt.sub
    (((hasDerivAt_id' a).mul (hφ' a).hasDerivAt).div_const 2)).deriv
  exact lt_of_eq_of_lt d (by linarith only [z.1])

theorem scaled {a r A : ℝ} (hr : 0 < r) (hra : r ≤ a) (hA : 0 < A) :
    let z := 3*A/2*Real.sqrt (Real.pi/2) * Real.sqrt a * Real.exp (-a)
    z = 3*A*a/2 * base a ∧ 10*A*base a ≤ (8/r)*z := by
  intro z
  have ha := hr.trans_le hra
  have he : z = 3*A*a/2 * base a := by
    unfold z base
    have hs := Real.sqrt_pos.mpr ha
    field_simp
    nlinarith [Real.sq_sqrt ha.le]
  refine ⟨he, ?_⟩
  rw [he, div_mul_eq_mul_div, le_div_iff₀ hr]
  have hp := positive ha
  have h0 : 10*r ≤ 12*a := by linarith
  linarith only [mul_le_mul_of_nonneg_right h0 (mul_pos hA hp).le]

end Press116

theorem Conjectures.EdgePublic.GeoPressureSpacingEquation : (by
  classical
  exact (let K := fun a : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-a*Real.cosh t)
let b := Real.sqrt 3/2
let ω := (1:ℂ)/2+Complex.I*(b:ℂ)
let L := fun z : ℤ × ℤ => (z.1:ℂ)+(z.2:ℂ)*ω

∀ A C δ : ℝ, 0 < A → 0 < C → 0 < δ → ∃ R M : ℝ, 1 < R ∧ 0 < M ∧
∀ r : ℝ, R ≤ r → ∀ Φ : ℝ → ℝ, ContDiff ℝ 2 Φ →
let T := Set.Icc r (r+Real.log r)
let j := fun a => Φ a-3*A*K a
(∀ a ∈ T, |j a|+|deriv j a|+|deriv (deriv j) a| ≤ C*Real.exp (-(1+δ)*r)) →
let root := fun a => a ∈ T ∧ Φ a-a*deriv Φ a/2 = Real.exp (-r)
∃ a, root a ∧ (∀ x, root x → x = a) ∧
 |a-r-Real.log r/2-Real.log (3*A/2*Real.sqrt (Real.pi/2))| ≤ M*Real.log r/r)) := by
  classical
  intro K b ω _L A C δ hA hC hd
  let k := 3*A/2 * Real.sqrt (Real.pi/2)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨R₀,hR₀,hdec⟩ := Exp116.compare A C δ hA hC hd
  obtain ⟨R₁,M,hR₁,hM,hroot⟩ := Root116.locate k 8 hk (by norm_num)
  refine ⟨max R₀ R₁, M, hR₁.trans_le (le_max_right _ _), hM, ?_⟩
  intro r hr Φ hΦ T j hj root
  obtain ⟨hr₀,hr₁⟩ := max_le_iff.mp hr
  have hrp : 0 < r := by linarith
  let G := fun a => Φ a - a * deriv Φ a / 2
  have hgc : ContinuousOn G T := by
    have h1 := hΦ.continuous
    have h2 := hΦ.continuous_deriv (by norm_num)
    exact (h1.sub ((continuous_id.mul h2).div_const 2)).continuousOn
  have aux (a : ℝ) (ha : a ∈ T) :
      deriv G a < 0 ∧ |G a - k * Real.sqrt a * Real.exp (-a)| ≤
        (8/r) * (k * Real.sqrt a * Real.exp (-a)) := by
    have hap := hrp.trans_le ha.1
    have herr := (mul_le_mul_of_nonneg_left (hj a ha) (by positivity : 0 ≤ 1+a)).trans (hdec r hr₀ a ha)
    obtain ⟨h1,h2⟩ := Press116.pressure a A hap hA Φ hΦ herr
    obtain ⟨h3,h4⟩ := Press116.scaled hrp ha.1 hA
    refine ⟨h1, ?_⟩
    apply le_trans _ h4
    rw [h3]
    exact h2
  apply hroot r hr₁ G hgc
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hgc
    intro a ha
    exact (aux a (interior_subset ha)).1
  · exact fun a ha => (aux a ha).2
