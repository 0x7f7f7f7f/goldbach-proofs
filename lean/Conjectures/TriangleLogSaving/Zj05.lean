import Mathlib

import Conjectures.TriangleLogSaving.Zi03.Phase
import Conjectures.TriangleLogSaving.Zi03.Product

/- Isotropic projections of circle sums.
The real-axis estimate below uses AntiThree.damping and AntiThree.factor
from the published Zi03 solution. All the estimates after normalization
are independent of the number of circles and of the nonzero singular values. -/

noncomputable section
namespace SmoothProjection
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace Topology ContDiff

abbrev Box (N : ℕ) := Set.Icc (0 : Fin N → ℝ) 1
abbrev law (N : ℕ) := volume.restrict (Box N)
abbrev seg := Set.Icc (0:ℝ) 1
def wave (A φ u : ℝ) := A * Real.cos (2*Real.pi*u+φ)

variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Model (Y : (Fin N → ℝ) → E) : Prop where
  cont : Continuous Y
  projections : ∀ t : E, ∃ A φ : Fin N → ℝ,
    (∀ x, ⟪t, Y x⟫ = ∑ p, wave (A p) (φ p) (x p)) ∧
    (∑ p, (A p)^2) = ‖t‖^2 ∧ ∀ p, (A p)^2 ≤ ‖t‖^2/60

lemma circle_moment {A : ℝ} (hA : A^2 ≤ 1) (φ : ℝ) :
    (∫ u in seg, Real.exp (wave A φ u)) ≤ Real.exp (A^2) := by
  have hc : Continuous (wave A φ) := by unfold wave; fun_prop
  have hw : IntegrableOn (wave A φ) seg := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hz : (∫ u in seg, wave A φ u) = 0 := by
    unfold seg wave
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => Real.cos (x+φ)) (by positivity),
      intervalIntegral.integral_comp_add_right, integral_cos]
    simp [add_comm (2 * Real.pi) φ, Real.sin_add_two_pi]
  have hu : (∫ u in seg, (1+A^2) + wave A φ u) = 1+A^2 := by
    have h : IsFiniteMeasure (volume.restrict seg) := isFiniteMeasure_restrict.mpr
      isCompact_Icc.measure_lt_top.ne
    rw [integral_add (integrable_const _) hw, hz]
    simp [seg, Measure.real, Real.volume_Icc]
  refine le_trans ?_ (by rw [add_comm]; exact Real.add_one_le_exp (A^2) : 1+A^2 ≤ Real.exp (A^2))
  rw [← hu]
  apply integral_mono (hc.rexp.continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.add hc).continuousOn.integrableOn_compact isCompact_Icc)
  intro u
  have h : |wave A φ u| ≤ |A| := by
    rw [wave, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hb : |A| ≤ 1 := by nlinarith [sq_abs A]
  have h' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans hb))).2
  have hsq : wave A φ u ^ 2 ≤ A^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  change Real.exp (wave A φ u) ≤ 1+A^2 + wave A φ u
  linarith only [h',hsq]

lemma moment {Y : (Fin N → ℝ) → E} (h : Model Y) {t : E} (ht : ‖t‖ ≤ 1) :
    (∫ x in Box N, Real.exp ⟪t,Y x⟫) ≤ Real.exp 1 := by
  obtain ⟨A,φ,e,hs,hp⟩ := h.projections t
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hu : ‖t‖^2 ≤ 1 := by simpa using h₁
  simp_rw [e, Real.exp_sum]
  change (∫ x, ∏ p, Real.exp (wave (A p) (φ p) (x p)) ∂Mesh12.cubeMeasure (Fin N)) ≤ _
  rw [Mesh12.cube_measure_eq,
    integral_fintype_prod_eq_prod (E := fun _ : Fin N => ℝ) (fun p u => Real.exp (wave (A p) (φ p) u))]
  calc
    _ ≤ ∏ p, Real.exp ((A p)^2) :=
      Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
        (fun p _ => circle_moment (by linarith [hp p]) _)
    _ ≤ _ := by rw [← Real.exp_sum, hs]; exact Real.exp_le_exp.mpr hu

/-- A diffuse sum of squares provides many factors of decay, even if the
amplitudes have no common scale. -/
lemma spread {A : Fin N → ℝ} {T c : ℝ} (hc : 0 < c)
    (hs : (∑ p, (A p)^2) = T^2) (hp : ∀ p, (A p)^2 ≤ T^2/60) :
    (1+c*(T^2/60))^60 ≤ ∏ p, (1+c*(A p)^2) := by
  by_cases hT : T = 0
  · simp only [hT, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, add_zero, one_pow]
    exact Finset.one_le_prod₀ (fun i _ => le_add_of_nonneg_right (by positivity))
  let b := T^2/60
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero hT) (by norm_num)
  let f := fun i => (A i)^2/b
  have he : ∑ i, f i = (60:ℝ) := by
    unfold f
    rw [← sum_div, hs, div_eq_iff hb.ne']
    unfold b
    ring
  calc
    _ = (1+c*b) ^ (∑ i, f i) := by rw [he]; norm_cast
    _ = ∏ i, (1+c*b) ^ f i := Real.rpow_sum_of_pos (by positivity) _ _
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro i _
      have hh := rpow_one_add_le_one_add_mul_self
        (show -1 ≤ c*b by linarith [mul_pos hc hb]) (show 0 ≤ f i by unfold f; positivity)
        ((div_le_one hb).mpr (hp i))
      exact hh.trans_eq (by unfold f; field_simp)

lemma damp {A g : Fin N → ℝ} {T c : ℝ} (hc : 0 < c)
    (hs : (∑ p, (A p)^2) = T^2) (hp : ∀ p, (A p)^2 ≤ T^2/60)
    (h : ∀ p, (1+c*(A p)^2) * (g p)^6 ≤ 1) :
    (1+c*(T^2/60))^10 * ∏ p, g p ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num)
  rw [one_pow, mul_pow, ← pow_mul]
  calc
    _ ≤ (∏ p, (1+c*(A p)^2)) * (∏ p, g p)^6 :=
      mul_le_mul_of_nonneg_right (spread hc hs hp) (by positivity)
    _ ≤ _ := by
      rw [← Finset.prod_pow, ← prod_mul_distrib]
      exact Finset.prod_le_one₀ (fun p _ => by positivity) (fun p _ => h p)

def factor (t w x : E) (z : ℂ) :=
  Complex.exp (z * (↑(2*⟪w,x⟫) : ℂ) + Complex.I * (↑(2*Real.pi*⟪t,x⟫) : ℂ))

def transform (Y : (Fin N → ℝ) → E) (t w : E) (z : ℂ) :=
  ∫ x in Box N, factor t w (Y x) z

variable {Y : (Fin N → ℝ) → E}

lemma norm_factor (t w x : E) (z : ℂ) :
    ‖factor t w x z‖ = Real.exp (z.re * (2*⟪w,x⟫)) := by
  simp [factor, Complex.norm_exp]

lemma analytic_parameter (hc : Continuous Y) (t w : E) :
    Differentiable ℂ (transform Y t w) := by
  intro z
  let G := fun (s : ℂ) x => factor t w (Y x) s * (↑(2*⟪w,Y x⟫) : ℂ)
  have hd (x) (s : ℂ) : HasDerivAt (factor t w (Y x)) (G s x) s := by
    have h := (((hasDerivAt_id' s).mul_const (↑(2*⟪w,Y x⟫) : ℂ)).add_const
      (Complex.I * (↑(2*Real.pi*⟪t,Y x⟫) : ℂ))).cexp
    unfold factor G
    simp only [factor, one_mul] at *
    exact h
  have cg : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G factor
    fun_prop
  obtain ⟨b,hb⟩ := ((isCompact_closedBall z 1).prod
    (show IsCompact (Box N) from isCompact_Icc)).exists_bound_of_continuousOn cg.continuousOn
  have cf (s : ℂ) : Continuous (fun x => factor t w (Y x) s) := by unfold factor; fun_prop
  have : IsFiniteMeasure (law N) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => factor t w (Y x) s) (F' := G) (μ := law N)
    (Metric.closedBall_mem_nhds z one_pos)
    (Eventually.of_forall fun s => (cf s).aestronglyMeasurable)
    ((cf z).continuousOn.integrableOn_compact isCompact_Icc)
    (show Continuous (G z) by unfold G factor; fun_prop).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (show MeasurableSet (Box N) from measurableSet_Icc)] with x hx
      exact fun s hs => hb (s,x) ⟨hs,hx⟩)
    (integrable_const b)
    (Eventually.of_forall fun x s _ => hd x s)).2.differentiableAt

lemma top_bound (h : Model Y) (t w : E) (hw : ‖w‖ ≤ 1/2) (z : ℂ)
    (hz : z.re ∈ Set.Icc (0:ℝ) 1) :
    ‖transform Y t w z‖ ≤ Real.exp 1 := by
  have hn : ‖(z.re*2) • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1 zero_le_two)]
    nlinarith only [hw, hz.2, mul_le_mul_of_nonneg_right hz.2 (norm_nonneg w)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hu := moment h hn
  simpa only [norm_factor, real_inner_smul_left, mul_assoc] using hu

lemma shifted (Y : (Fin N → ℝ) → E) (t w : E) {z : ℂ} (hz : z.re = 0) :
    transform Y t w z =
      ∫ x in Box N, Complex.exp (Complex.I *
        (↑⟪(2*Real.pi : ℝ) • t + (z.im * 2) • w, Y x⟫ : ℂ)) := by
  apply integral_congr_ae
  filter_upwards with x
  unfold factor
  congr 1
  have e : z = (z.im : ℂ) * Complex.I := by
    simpa only [hz, Complex.ofReal_zero, zero_add] using (Complex.re_add_im z).symm
  conv_lhs => lhs; lhs; rw [e]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  push_cast
  ring

def base (Y : (Fin N → ℝ) → E) (t : E) :=
  ∫ x in Box N, Complex.exp (Complex.I * (↑⟪t,Y x⟫ : ℂ))

lemma polynomial_decay : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Y : (Fin N → ℝ) → E},
    Model Y → ∀ t : E, (1+‖t‖)^20 * ‖base Y t‖ ≤ C := by
  obtain ⟨c,hc,damping⟩ := AntiThree.damping
  let L := (2 + 120/c)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L^10,by positivity,?_⟩
  intro N Y h t
  obtain ⟨A,φ,e,hs,hp⟩ := h.projections t
  have h₀ : (1+c*(‖t‖^2/60))^10 * ‖base Y t‖ ≤ 1 := by
    let g := fun p => ‖∫ u in seg, Complex.exp (Complex.I * (wave (A p) (φ p) u : ℂ))‖
    have he : ‖base Y t‖ = ∏ p, g p := by
      unfold base
      simp_rw [e]
      simpa only [g, wave, zero_add, one_mul] using AntiThree.factor univ A φ 0 1
    rw [he]
    exact damp hc hs hp (fun p => damping (A p) (φ p))
  have hb : (1 + ‖t‖)^2 ≤ L * (1+c*(‖t‖^2/60)) := by
    have eq : L * (1+c*(‖t‖^2/60)) = 2 + 120/c + 2*‖t‖^2 + c*‖t‖^2/30 := by
      unfold L
      field_simp
      ring
    rw [eq]
    nlinarith [sq_nonneg (1-‖t‖), show 0 ≤ 120/c by positivity,
      show 0 ≤ c*‖t‖^2/30 by positivity]
  calc
    _ = ((1 + ‖t‖)^2)^10 * ‖base Y t‖ := by rw [← pow_mul]
    _ ≤ (L * (1+c*(‖t‖^2/60)))^10 * ‖base Y t‖ := by gcongr
    _ ≤ _ := by rw [mul_pow, mul_assoc]; exact mul_le_of_le_one_right (by positivity) h₀

def strip (Y : (Fin N → ℝ) → E) (t w : E) (z : ℂ) :=
  transform Y t w z / (1+z)^20

lemma denom {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1+z‖ :=
  (show 1 ≤ (1+z).re by simp [hz]).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

lemma left_bound {C : ℝ} (hb : ∀ u, (1+‖u‖)^20 * ‖base Y u‖ ≤ C)
    (t w : E) (hw : ‖w‖ ≤ 1/2) {z : ℂ} (hz : z.re = 0) :
    ‖strip Y t w z‖ ≤ 2^20 * C / (1+‖t‖)^20 := by
  let u := (2 * Real.pi) • t + (z.im*2) • w
  have hz₁ := denom (le_of_eq hz.symm)
  have hi : |z.im| ≤ ‖1+z‖ := by simpa using Complex.abs_im_le_norm (1+z)
  have ht : ‖t‖ ≤ ‖u‖ + ‖1+z‖ := by
    have hu : ‖(2*Real.pi) • t‖ ≤ ‖u‖ + ‖(z.im*2) • w‖ := by
      simpa only [u, add_sub_cancel_right] using norm_sub_le u ((z.im*2) • w)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2*Real.pi), abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
    nlinarith only [hi,hu,mul_le_mul_of_nonneg_left hw (abs_nonneg z.im),
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi) (norm_nonneg t)]
  have he : 1+‖t‖ ≤ ‖1+z‖ * (2 * (1+‖u‖)) := by
    nlinarith only [ht,hz₁,norm_nonneg u,mul_le_mul_of_nonneg_right hz₁ (norm_nonneg u)]
  have hx : transform Y t w z = base Y u := shifted Y t w hz
  rw [strip, hx, norm_div, norm_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ‖base Y u‖ * (‖1+z‖ * (2 * (1+‖u‖)))^20 := by gcongr
    _ = 2^20 * ((1+‖u‖)^20 * ‖base Y u‖) * ‖1+z‖^20 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr; exact hb u

open Complex.HadamardThreeLines

lemma regular_strip (h : Model Y) (t w : E) :
    DiffContOnCl ℂ (strip Y t w) (verticalStrip 0 1) := by
  have ha := analytic_parameter h.cont t w
  have he (z : ℂ) (hz : 0 ≤ z.re) : (1+z)^20 ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le one_pos (denom hz)))
  have hsub : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hc : Differentiable ℂ (fun z : ℂ => (1+z)^20) := by fun_prop
  exact ⟨ha.differentiableOn.div hc.differentiableOn (fun z hz => he z hz.1.le),
    ha.continuous.continuousOn.div hc.continuous.continuousOn (fun z hz => he z (hsub hz).1)⟩

def K (t w x : E) : ℂ :=
  Complex.exp ((↑⟪w,x⟫ : ℂ) + Complex.I * (↑(2*Real.pi*⟪t,x⟫) : ℂ))

/-- Halfway through a Laplace shift we retain ten powers of Fourier decay. -/
theorem tilted_decay : ∃ L : ℝ, 0 < L ∧ ∀ {N : ℕ} {Y : (Fin N → ℝ) → E}, Model Y →
    ∀ t w : E, ‖w‖ ≤ 1/2 →
      ‖∫ x in Box N, K t w (Y x)‖ ≤ L / (1+‖t‖)^10 := by
  obtain ⟨C,hC,hb⟩ := polynomial_decay (E := E)
  let D := ‖1+(1/2:ℂ)‖^20
  have hd : 0 < D := by
    unfold D
    exact pow_pos (lt_of_lt_of_le one_pos (denom (by norm_num))) _
  refine ⟨Real.sqrt (2^20*C) * Real.sqrt (Real.exp 1) * D, by positivity, ?_⟩
  intro N Y h t w hw
  have ht (z) (hz : z ∈ verticalClosedStrip 0 1) : ‖strip Y t w z‖ ≤ Real.exp 1 := by
    rw [strip, norm_div, norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (denom hz.1))).trans
      (top_bound h t w hw z hz)
  have hbd : BddAbove ((norm ∘ strip Y t w) '' verticalClosedStrip 0 1) := by
    refine ⟨Real.exp 1, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ht z hz
  have hh := norm_le_interp_of_mem_verticalClosedStrip₀₁' (strip Y t w)
    (z := (1/2:ℂ)) (by change (1/2:ℂ).re ∈ Set.Icc (0:ℝ) 1; norm_num)
    (regular_strip h t w) hbd (fun _ hz => left_bound (hb h) t w hw hz)
    (fun z hz => ht z (by change z.re ∈ Set.Icc (0:ℝ) 1; rw [show z.re = 1 from hz]; simp))
  have he : transform Y t w (1/2) = ∫ x in Box N, K t w (Y x) := by
    apply integral_congr_ae
    filter_upwards with x
    unfold factor K
    push_cast
    ring_nf
  have hs : Real.sqrt ((1+‖t‖)^20) = (1+‖t‖)^10 := by
    rw [show (20:ℕ) = 10*2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
  rw [show (1/2:ℂ).re = (1/2:ℝ) by norm_num, show (1:ℝ)-1/2=1/2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), hs,
    strip, he, norm_div, norm_pow] at hh
  exact ((div_le_iff₀ hd).mp hh).trans_eq (by ring)

def mult (J : Finset (Fin 4)) (v : Fin 4 → E) (t w : E) :=
  ∏ j ∈ J, (1 - K t w (v j))

lemma K_add (t w x y : E) : K t w (x+y) = K t w x * K t w y := by
  unfold K
  rw [← Complex.exp_add, inner_add_right, inner_add_right]
  congr 1
  push_cast
  ring

lemma K_sum (J : Finset (Fin 4)) (v : Fin 4 → E) (t w : E) :
    K t w (∑ j ∈ J, v j) = ∏ j ∈ J, K t w (v j) := by
  induction J using Finset.induction_on with
  | empty => simp [K]
  | @insert j J hj ih => rw [sum_insert hj, prod_insert hj, K_add, ih]

lemma mult_eq (J : Finset (Fin 4)) (v : Fin 4 → E) (t w : E) :
    mult J v t w = ∑ I ∈ J.powerset, (-1:ℂ)^I.card * K t w (∑ i ∈ I, v i) := by
  rw [mult, Finset.prod_sub (fun _ => 1) (fun i => K t w (v i))]
  simp only [prod_const_one, mul_one, K_sum]

lemma norm_K (t w x : E) : ‖K t w x‖ = Real.exp ⟪w,x⟫ := by
  simp [K, Complex.norm_exp]

def gain := 2 * Real.exp 1 * (1+2*Real.pi)

lemma gain_one : 1 ≤ gain := by
  have h := Real.add_one_le_exp 1
  unfold gain
  nlinarith [Real.pi_pos, Real.exp_pos 1]

lemma increment (t : E) {w x : E} (hw : ‖w‖ ≤ 1/2) (hx : ‖x‖ ≤ 1) :
    ‖1-K t w x‖ ≤ gain * (1+‖t‖) * ‖x‖ := by
  let z := (↑⟪w,x⟫ : ℂ) + Complex.I * (↑(2*Real.pi*⟪t,x⟫) : ℂ)
  have e : ‖z‖ ≤ (1+2*Real.pi)*(1+‖t‖)*‖x‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    refine (add_le_add (norm_inner_le_norm _ _) (mul_le_mul_of_nonneg_left
      (norm_inner_le_norm _ _) (by positivity))).trans ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos,norm_nonneg t]) (norm_nonneg _)
  have hb := Real.add_one_le_exp 1
  have hz : ‖1-Complex.exp z‖ ≤ 2 * Real.exp 1 * ‖z‖ := by
    rcases le_total ‖z‖ 1 with h|h
    · rw [norm_sub_rev]
      exact (Complex.norm_exp_sub_one_le h).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h₁ : ⟪w,x⟫ ≤ 1 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hw hx (norm_nonneg _) (by norm_num)).trans
        (by norm_num))
    have h₂ : ‖Complex.exp z‖ ≤ Real.exp 1 := (norm_K t w x).trans_le (Real.exp_le_exp.mpr h₁)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    nlinarith [Real.exp_pos 1]
  exact hz.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by unfold gain; ring))

lemma mult_bound (J : Finset (Fin 4)) {v : Fin 4 → E} (hv : ∀ i ∈ J, ‖v i‖ ≤ 1)
    (t : E) {w : E} (hw : ‖w‖ ≤ 1/2) :
    ‖mult J v t w‖ ≤ gain^4 * (1+‖t‖)^4 * ∏ i ∈ J, ‖v i‖ := by
  have hJ : J.card ≤ 4 := (card_le_univ J).trans (by simp)
  rw [mult, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => increment t hw (hv i hi))).trans ?_
  rw [prod_mul_distrib, prod_const, ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => norm_nonneg _)
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le gain_one (by simp)) hJ

open scoped FourierTransform

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def hat (g : E → ℝ) := 𝓕 (fun x => (g x : ℂ))

def test (w : E) (g : E → ℝ) (x : E) := Real.exp ⟪w,x⟫ * g x

def charge (J : Finset (Fin 4)) (v : Fin 4 → E) (Y : (Fin N → ℝ) → E) (f : E → ℝ) : ℝ :=
  ∑ S ∈ J.powerset, (-1:ℝ)^S.card * ∫ x in Box N, f (Y x + ∑ i ∈ S, v i)

def symbol (Y : (Fin N → ℝ) → E) (w t : E) := ∫ x in Box N, K t w (Y x)

lemma hat_data {g : E → ℝ} (hs : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) :
    Integrable (hat g) ∧ Continuous (hat g) ∧
    ∀ w y : E, (test w g y : ℂ) = ∫ t, K t w y * hat g t := by
  let f := fun y => (g y : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
  have hc : HasCompactSupport f := hs.comp_left (show Complex.ofReal 0 = 0 by simp)
  let F := hc.toSchwartzMap hf
  have eq : hat g = (𝓕 F : SchwartzMap E ℂ) := (SchwartzMap.fourier_coe F).symm
  have hi : Integrable (hat g) := by rw [eq]; exact (𝓕 F).integrable
  refine ⟨hi, by rw [eq]; exact (𝓕 F).continuous, ?_⟩
  intro w y
  have he : f y = ∫ t, Real.fourierChar ⟪t,y⟫ • hat g t := by
    rw [← show 𝓕⁻ (hat g) y = _ from Real.fourierInv_eq (hat g) y]
    exact (congrFun (hf.continuous.fourierInv_fourier_eq F.integrable hi) y).symm
  change (↑(Real.exp ⟪w,y⟫ * g y) : ℂ) = _
  rw [Complex.ofReal_mul]
  change _ * f y = _
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_exp,
    K, Complex.exp_add, mul_assoc, mul_comm Complex.I]
  ring

lemma single {g : E → ℝ} (hs : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (h : Model Y) (w v : E) :
    let G := fun t => K t w v * symbol Y w t * hat g t
    Integrable G ∧ ((∫ x in Box N, test w g (Y x + v) : ℝ) : ℂ) = ∫ t, G t := by
  intro G
  obtain ⟨hi,hc,he⟩ := hat_data hs hg
  let H := fun x t => K t w (Y x + v) * hat g t
  have hy := h.cont
  have hi' : Integrable (Function.uncurry H) ((law N).prod volume) := by
    have hm : Continuous (Function.uncurry H) := by
      unfold Function.uncurry H K
      fun_prop
    have hx : Integrable (fun x => Real.exp ⟪w,Y x + v⟫) (law N) :=
      (show Continuous (fun x => Real.exp ⟪w,Y x + v⟫) by fun_prop).continuousOn.integrableOn_compact
        isCompact_Icc
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    simp only [H, Function.uncurry, norm_mul, norm_K]
    exact hx.mul_prod hi.norm
  have hG (t) : (∫ x in Box N, H x t) = G t := by
    unfold H G symbol
    simp_rw [K_add, integral_mul_const]
    ring
  constructor
  · simpa only [Function.uncurry, hG] using hi'.integral_prod_right
  · rw [← integral_complex_ofReal]
    simp_rw [he]
    change (∫ x in Box N, ∫ t, H x t) = _
    rw [integral_integral_swap hi']
    simp_rw [hG]

lemma pairing {g : E → ℝ} (hs : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (h : Model Y) (w : E) (J : Finset (Fin 4)) (v : Fin 4 → E) :
    (charge J v Y (test w g) : ℂ) =
      ∫ t, mult J v t w * symbol Y w t * hat g t := by
  rw [charge, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    fun a => (single hs hg h w a).2]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum J.powerset (fun S _ =>
    ((single hs hg h w (∑ i ∈ S, v i)).1.const_mul ((-1:ℂ)^S.card)))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [mult_eq, sum_mul, mul_assoc]

def tail (x : E) := 1 / (1 + ‖x‖)^6

lemma tail_int (hd : Module.finrank ℝ E ≤ 4) : Integrable (tail (E := E)) := by
  have hdim : (Module.finrank ℝ E : ℝ) < (6:ℕ) := by exact_mod_cast (show Module.finrank ℝ E < 6 by omega)
  unfold tail
  simpa only [show ∀ x : E, (1+‖x‖)^(-(↑(6:ℕ):ℝ)) = ((1+‖x‖)^((6:ℕ):ℝ))⁻¹ from
      fun x => Real.rpow_neg (by positivity) _, Real.rpow_natCast, one_div]
    using (integrable_one_add_norm (μ := volume) hdim)

lemma dual_bound (hd : Module.finrank ℝ E ≤ 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N : ℕ} {Y : (Fin N → ℝ) → E}, Model Y →
      ∀ (J : Finset (Fin 4)) (v : Fin 4 → E), (∀ i ∈ J, ‖v i‖ ≤ 1) →
      ∀ w : E, ‖w‖ ≤ 1/2 → ∀ g : E → ℝ, HasCompactSupport g → ContDiff ℝ ∞ g →
        |charge J v Y (test w g)| ≤ D * (∫ x, |g x|) * ∏ i ∈ J, ‖v i‖ := by
  obtain ⟨L,hL,dec⟩ := tilted_decay (E := E)
  have ht : 0 ≤ ∫ x : E, tail x := integral_nonneg fun x => by unfold tail; positivity
  have hg : 0 < gain := one_pos.trans_le gain_one
  refine ⟨gain^4 * L * (1 + ∫ x : E, tail x), by positivity, ?_⟩
  intro N Y h J v hv w hw g hs hc
  let M := ∫ x, |g x|
  have hm : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hg' (t : E) : ‖hat g t‖ ≤ M := by
    simpa only [M, hat, Complex.norm_real, Real.norm_eq_abs] using
      Real.norm_fourier_le_integral_norm (fun x => (g x : ℂ)) t
  let P := ∏ i ∈ J, ‖v i‖
  let A := gain^4 * L * M * P
  have hp : 0 ≤ P := prod_nonneg fun _ _ => norm_nonneg _
  have ha : 0 ≤ A := by unfold A; positivity
  have hb (t) : ‖mult J v t w * symbol Y w t * hat g t‖ ≤ A * tail t := by
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (mult_bound J hv t hw) (dec h t w hw)
      (norm_nonneg _) (by positivity)) (hg' t) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold A tail P
    field_simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, pairing hs hc h w J v]
  refine (norm_integral_le_of_norm_le ((tail_int hd).const_mul A) (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul]
  change A * _ ≤ _ * M * P
  have he : gain^4 * L * (1 + ∫ x : E, tail x) * M * P =
      A * (1 + ∫ x : E, tail x) := by unfold A; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (by linarith) ha

lemma directions (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ T : Finset E, (∀ w ∈ T, ‖w‖ ≤ 1/2) ∧ ∀ x : E, ∃ w ∈ T, ‖x‖/4 ≤ ⟪w,x⟫ := by
  obtain ⟨s,hs,hf,hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:E) (1/2)).totallyBounded (1/4) (by norm_num)
  refine ⟨hf.toFinset, fun w hw => ?_, ?_⟩
  · simpa using Metric.mem_closedBall.mp (hs (hf.mem_toFinset.mp hw))
  intro x
  let y := (2*‖x‖)⁻¹ • x
  have hy : y ∈ Metric.closedBall (0:E) (1/2) := by
    rw [Metric.mem_closedBall, dist_zero_right, show y = (2*‖x‖)⁻¹ • x from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    exact le_of_eq (by field_simp)
  obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp (hcover hy)
  refine ⟨w,hf.mem_toFinset.mpr hw,?_⟩
  have ht : ‖y-w‖ ≤ 1/4 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw').le
  have hh := (real_inner_le_norm (y-w) x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg x))
  have he : ⟪y,x⟫ = ‖x‖/2 := by
    unfold y
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    field_simp
  rw [inner_sub_left, he] at hh
  linarith only [hh]

def weight (T : Finset E) (x : E) := ∑ w ∈ T, Real.exp ⟪w,x⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma lower_weight {T : Finset E} (hT : ∀ x : E, ∃ w ∈ T, ‖x‖/4 ≤ ⟪w,x⟫) (x : E) :
    (1+‖x‖)^6 ≤ 24^6 * weight T x := by
  obtain ⟨w,hw,hle⟩ := hT x
  have h₁ : 1+‖x‖ ≤ 24 * Real.exp (‖x‖/24) := by linarith [Real.add_one_le_exp (‖x‖/24)]
  calc
    _ ≤ (24 * Real.exp (‖x‖/24))^6 := by gcongr
    _ = 24^6 * Real.exp (‖x‖/4) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    _ ≤ 24^6 * Real.exp ⟪w,x⟫ := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun v => Real.exp ⟪v,x⟫) (fun _ _ => (Real.exp_pos _).le) hw) (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma split_charge (h : Model Y) (J : Finset (Fin 4)) (v : Fin 4 → E) (T : Finset E)
    (g : E → ℝ) (hc : Continuous g) :
    charge J v Y (fun y => weight T y * g y) = ∑ w ∈ T, charge J v Y (test w g) := by
  have hy := h.cont
  unfold charge
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  congr 1
  have hi (w : E) (_ : w ∈ T) :
      Integrable (fun x => test w g (Y x + ∑ i ∈ S, v i)) (law N) :=
    (show Continuous (fun x => test w g (Y x + ∑ i ∈ S, v i)) by unfold test; fun_prop
      ).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_finsetSum _ hi]
  simp only [weight, test, sum_mul]

lemma smooth_bound (hd : Module.finrank ℝ E ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Y : (Fin N → ℝ) → E}, Model Y →
      ∀ (J : Finset (Fin 4)) (v : Fin 4 → E), (∀ i ∈ J, ‖v i‖ ≤ 1) →
      ∀ f : E → ℝ, HasCompactSupport f → ContDiff ℝ ∞ f → (∀ x, |f x| ≤ 1) →
        |charge J v Y f| ≤ C * ∏ i ∈ J, ‖v i‖ := by
  obtain ⟨D,hD,bound⟩ := dual_bound hd
  obtain ⟨T,hT,hcover⟩ := directions E
  let M := 24^6 * ∫ x : E, tail x
  have hp : 0 ≤ M := mul_nonneg (by norm_num) (integral_nonneg fun x => by unfold tail; positivity)
  refine ⟨1 + T.card*(D*M), by positivity, ?_⟩
  intro N Y h J v hv f hs hc hf
  have hpos (x) : 0 < weight T x := by
    have hh := lower_weight hcover x
    have ht : 0 < (1+‖x‖)^6 := by positivity
    linarith only [hh,ht]
  let g := f / weight T
  have cg : ContDiff ℝ ∞ g := by
    have hh : ContDiff ℝ ∞ (weight T) := by
      unfold weight
      refine ContDiff.sum fun w _ => ?_
      exact (ContDiff.inner ℝ contDiff_const contDiff_id).exp
    exact hc.div hh (fun x => (hpos x).ne')
  have sg : HasCompactSupport g := by
    unfold g
    rw [div_eq_mul_inv]
    exact hs.mul_right
  have hM : (∫ x, |g x|) ≤ M := by
    have he : Integrable (fun x : E => 24^6 * tail x) := (tail_int hd).const_mul _
    unfold M
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) he ?_
    filter_upwards with x
    change |f x / weight T x| ≤ _
    rw [abs_div, abs_of_pos (hpos x), tail, ← mul_div_assoc, mul_one]
    refine (div_le_div_of_nonneg_right (hf x) (hpos x).le).trans ?_
    rw [div_le_div_iff₀ (hpos x) (by positivity), one_mul]
    exact lower_weight hcover x
  have ef : f = (fun x => weight T x * g x) := by
    funext x
    exact (mul_div_cancel₀ _ (hpos x).ne').symm
  rw [ef, split_charge h J v T g cg.continuous]
  let P := ∏ i ∈ J, ‖v i‖
  have hP : 0 ≤ P := prod_nonneg fun _ _ => norm_nonneg _
  calc
    _ ≤ ∑ w ∈ T, |charge J v Y (test w g)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ T, D * M * P := sum_le_sum fun w hw =>
      (bound h J v hv w (hT w hw) g sg cg).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hD.le) hP)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP

/- Simultaneous approximation for finitely many, possibly singular, laws.
Taking the sine of an approximation to arcsine preserves the exact test bound. -/
lemma approximate {ι : Type} (s : Finset ι) (μ : ι → Measure E)
    [∀ i, IsFiniteMeasure (μ i)] {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (∀ x, |g x| ≤ 1) ∧
      ∀ i ∈ s, |(∫ x, f x ∂μ i) - ∫ x, g x ∂μ i| ≤ ε := by
  let ν := ∑ i ∈ s, μ i
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hu : MemLp (Real.arcsin ∘ f) 1 ν :=
    MemLp.of_bound (Real.continuous_arcsin.measurable.comp hf).aestronglyMeasurable
      (Real.pi/2) (Eventually.of_forall fun x => abs_le.mpr (Real.arcsin_mem_Icc _))
  obtain ⟨u,hs,hc,he⟩ := hu.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hε
  let g := Real.sin ∘ u
  have hg : Measurable g := hc.sin.continuous.measurable
  have hgb (x : E) : |g x| ≤ 1 := Real.abs_sin_le_one _
  refine ⟨g,hs.comp_left Real.sin_zero,hc.sin,hgb,fun i hi => ?_⟩
  have hiν : μ i ≤ ν := single_le_sum (f := μ) (fun _ _ => bot_le) hi
  have hfg : AEStronglyMeasurable (f - g) (μ i) := (hf.sub hg).aestronglyMeasurable
  have he' : eLpNorm (f-g) 1 (μ i) ≤ ENNReal.ofReal ε := by
    refine (eLpNorm_mono hfg ?_).trans ((eLpNorm_mono_measure _ hiν).trans he)
    intro x
    have hh := Real.abs_sin_sub_sin_le (Real.arcsin (f x)) (u x)
    rw [Real.sin_arcsin (abs_le.mp (hb x)).1 (abs_le.mp (hb x)).2] at hh
    exact hh
  have hif : Integrable f (μ i) := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall hb)
  have hig : Integrable g (μ i) := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall hgb)
  rw [← integral_sub hif hig, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (f-g)).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hfg, ← eLpNorm_one_eq_lintegral_eNorm hfg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he').trans (ENNReal.toReal_ofReal hε.le).le

lemma small_bound (hd : Module.finrank ℝ E ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Y : (Fin N → ℝ) → E}, Model Y →
      ∀ (J : Finset (Fin 4)) (v : Fin 4 → E), (∀ i ∈ J, ‖v i‖ ≤ 1) →
      ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |charge J v Y f| ≤ C * ∏ i ∈ J, ‖v i‖ := by
  obtain ⟨C,hC,sm⟩ := smooth_bound hd
  refine ⟨C,hC,?_⟩
  intro N Y h J v hv f hf hb
  have : IsFiniteMeasure (law N) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let F := fun (S : Finset (Fin 4)) (x : Fin N → ℝ) => Y x + ∑ i ∈ S, v i
  have hF (S) : Measurable (F S) := (h.cont.add continuous_const).measurable
  let μ (S) := Measure.map (F S) (law N)
  have : ∀ S, IsFiniteMeasure (μ S) := fun S => by unfold μ; infer_instance
  by_contra! hn
  let ε := (|charge J v Y f| - C * ∏ i ∈ J, ‖v i‖) / (J.powerset.card + 1 : ℝ)
  have hp : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  obtain ⟨g,hs,hc,hg,he⟩ := approximate J.powerset μ hf hb hp
  have hdif : |charge J v Y f - charge J v Y g| ≤ J.powerset.card * ε := by
    unfold charge
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun S hS => ?_
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hi := he S hS
    unfold μ at hi
    rw [integral_map (hF S).aemeasurable hf.aestronglyMeasurable,
        integral_map (hF S).aemeasurable hc.continuous.measurable.aestronglyMeasurable] at hi
    exact hi
  have ha := sm h J v hv g hs hc hg
  have heq : ε * (J.powerset.card + 1 : ℝ) =
      |charge J v Y f| - C * ∏ i ∈ J, ‖v i‖ := div_mul_cancel₀ _ (by positivity)
  linarith only [hdif, ha, heq, hp, abs_sub_abs_le_abs_sub (charge J v Y f) (charge J v Y g)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
lemma charge_insert {i : Fin 4} {J : Finset (Fin 4)} (hi : i ∉ J)
    (v : Fin 4 → E) (Y : (Fin N → ℝ) → E) (f : E → ℝ) :
    charge (insert i J) v Y f =
      charge J v Y f - charge J v Y (fun x => f (x+v i)) := by
  unfold charge
  rw [sum_powerset_insert hi, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hsi : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  rw [card_insert_of_notMem hsi, pow_succ, mul_neg_one, neg_mul]
  simp only [sum_insert hsi, add_comm (v i), add_assoc]

theorem all_bound (hd : Module.finrank ℝ E ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Y : (Fin N → ℝ) → E}, Model Y →
      ∀ (v : Fin 4 → E) (f : E → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
        |charge univ v Y f| ≤ C * ∏ i, ‖v i‖ := by
  obtain ⟨C,hC,sm⟩ := small_bound hd
  refine ⟨C * 2^4,by positivity,?_⟩
  intro N Y h v
  have main (J : Finset (Fin 4)) :
      ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |charge J v Y f| ≤ C * 2^J.card * ∏ i ∈ J, ‖v i‖ := by
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      intro f hf hb
      by_cases hv : ∀ i ∈ J, ‖v i‖ ≤ 1
      · exact (sm h J v hv f hf hb).trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hC.le (one_le_pow₀ (by norm_num))) (by positivity))
      push Not at hv
      obtain ⟨i,hi,hv⟩ := hv
      have step := ih _ (erase_ssubset hi)
      have ha := step f hf hb
      have hb' := step (fun x => f (x+v i))
        (hf.comp (measurable_id.add measurable_const)) (fun _ => hb _)
      have hs := charge_insert (J := J.erase i) (notMem_erase i J) v Y f
      rw [insert_erase hi] at hs
      rw [hs, ← card_erase_add_one hi, pow_succ, ← prod_erase_mul J (fun j => ‖v j‖) hi]
      refine (abs_sub _ _).trans ((add_le_add ha hb').trans ?_)
      rw [← two_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) hv.le) (by positivity))
      exact le_of_eq (by ring)
  simpa using main univ

abbrev Plane (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Four := Fin 4 → ℝ

def diff (v : Fin 4 → E) (Y : (Fin N → ℝ) → E) (f : E → ℝ) (x : Fin N → ℝ) :=
  ∑ S ∈ (univ : Finset (Fin 4)).powerset, (-1:ℝ)^S.card * f (Y x + ∑ j ∈ S, v j)

lemma uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Fin 5) {N : ℕ} {Y : (Fin N → ℝ) → Plane d}, Model Y →
      ∀ (v : Fin 4 → Plane d) (r : Fin 4 → ℝ), (∀ i, ‖v i‖ ≤ r i) →
      ∀ f : Plane d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        Integrable (diff v Y f) (law N) ∧
        |∫ x in Box N, diff v Y f x| ≤ C * ∏ i, r i := by
  have hd (d : Fin 5) : Module.finrank ℝ (Plane d) ≤ 4 := by
    simp only [Plane, finrank_euclideanSpace, Fintype.card_fin]
    omega
  choose C hC bound using fun d => all_bound (hd d)
  refine ⟨1 + ∑ d, C d, add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => (hC i).le), ?_⟩
  intro d N Y h v r hr f hf hb
  have : IsFiniteMeasure (law N) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hi (S : Finset (Fin 4)) (_ : S ∈ (univ : Finset (Fin 4)).powerset) :
      Integrable (fun x => (-1:ℝ)^S.card * f (Y x + ∑ j ∈ S, v j)) (law N) :=
    (Integrable.of_bound (hf.comp (h.cont.measurable.add measurable_const)).aestronglyMeasurable
      1 (Eventually.of_forall fun x => hb _)).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold diff
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul]
  refine (bound d h v f hf hb).trans (mul_le_mul ?_ ?_ (by positivity)
    (add_nonneg zero_le_one (sum_nonneg fun i _ => (hC i).le)))
  · exact (single_le_sum (f := C) (fun i _ => (hC i).le) (mem_univ d)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hr i)

/- Factor the coefficient map through its own range, including the zero range.
Neither nonsingularity nor a lower spectral bound is needed. -/
abbrev Ambient (N : ℕ) := EuclideanSpace ℝ (Fin N × Bool)

def pairing4 (c : Four) : Four →ₗ[ℝ] ℝ where
  toFun w := ∑ i, c i * w i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' t x := by simp [mul_sum, mul_left_comm]

lemma unit_pair (c : Four) (i : Fin 4) : pairing4 c (Pi.single i 1) = c i := by
  simp [pairing4, Pi.single_apply]

def assembly (a b : Fin N → Four) : Four →ₗ[ℝ] Ambient N where
  toFun w := WithLp.toLp 2 (fun h => pairing4 (if h.2 then a h.1 else b h.1) w)
  map_add' x y := by ext h; simp
  map_smul' t x := by ext h; simp

lemma assembly_norm (a b : Fin N → Four) (w : Four) :
    ‖assembly a b w‖^2 = ∑ p, (pairing4 (a p) w ^ 2 + pairing4 (b p) w ^ 2) := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, assembly,
    Real.norm_eq_abs]

lemma decompose (T : Four →ₗ[ℝ] Ambient N) :
    ∃ (d : Fin 5) (U : Four →ₗ[ℝ] Plane d) (V : Plane d →ₗᵢ[ℝ] Ambient N),
      Function.Surjective U ∧ ∀ w, V (U w) = T w := by
  have hk : Module.finrank ℝ (LinearMap.range T) ≤ 4 := by
    simpa [Four, Module.finrank_pi] using T.finrank_range_le
  let d : Fin 5 := ⟨_,Nat.lt_succ_of_le hk⟩
  let e : LinearMap.range T ≃ₗᵢ[ℝ] Plane d := (stdOrthonormalBasis ℝ _).repr
  refine ⟨d,e.toLinearEquiv.toLinearMap.comp T.rangeRestrict,
    (LinearMap.range T).subtypeₗᵢ.comp e.symm.toLinearIsometry,
    e.surjective.comp T.surjective_rangeRestrict,?_⟩
  intro w
  change (e.symm (e (T.rangeRestrict w)) : LinearMap.range T).val = T w
  rw [e.symm_apply_apply]
  rfl

def trig (x : Fin N → ℝ) : Ambient N := WithLp.toLp 2 fun h =>
  if h.2 then Real.cos (2*Real.pi*x h.1) else Real.sin (2*Real.pi*x h.1)

lemma trig_cont : Continuous (trig (N := N)) := by
  unfold trig
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun h => ?_)
  cases h with | mk i b => cases b <;> simp <;> fun_prop

lemma coordinates (a b : Fin N → Four) (w : Four) (x : Fin N → ℝ) :
    ⟪assembly a b w, trig x⟫ =
      ∑ p, (pairing4 (a p) w * Real.cos (2*Real.pi*x p) +
        pairing4 (b p) w * Real.sin (2*Real.pi*x p)) := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, assembly, trig,
    RCLike.inner_apply, mul_comm]

def polar (a b : ℝ) : ℂ := ⟨a,-b⟩

lemma polar_sq (a b : ℝ) : ‖polar a b‖^2 = a^2+b^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [polar, sq]

lemma polar_wave (a b u : ℝ) :
    a * Real.cos (2*Real.pi*u) + b * Real.sin (2*Real.pi*u) =
      wave ‖polar a b‖ (polar a b).arg u := by
  rw [wave, Real.cos_add, mul_sub, mul_left_comm, mul_left_comm ‖polar a b‖ (Real.sin _),
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  simp [polar, mul_comm]

variable {d : Fin 5}

def projected (V : Plane d →ₗᵢ[ℝ] Ambient N) (x : Fin N → ℝ) :=
  LinearMap.adjoint V.toLinearMap (trig x)

lemma projection_law (a b : Fin N → Four) {U : Four →ₗ[ℝ] Plane d}
    {V : Plane d →ₗᵢ[ℝ] Ambient N} (hs : Function.Surjective U)
    (he : ∀ w, V (U w) = assembly a b w)
    (hc : ∀ p w, pairing4 (a p) w ^ 2 + pairing4 (b p) w ^ 2 ≤
      (1/60:ℝ) * ‖assembly a b w‖^2) : Model (projected V) := by
  refine ⟨(LinearMap.adjoint V.toLinearMap).continuous_of_finiteDimensional.comp trig_cont, ?_⟩
  intro t
  obtain ⟨w,rfl⟩ := hs t
  let z := fun p => polar (pairing4 (a p) w) (pairing4 (b p) w)
  have hn : ‖assembly a b w‖ = ‖U w‖ := by rw [← he, V.norm_map]
  refine ⟨fun p => ‖z p‖,fun p => (z p).arg,?_,?_,?_⟩
  · intro x
    unfold projected
    rw [LinearMap.adjoint_inner_right]
    change ⟪V (U w),trig x⟫ = _
    rw [he, coordinates]
    exact sum_congr rfl fun p _ => polar_wave _ _ _
  · simp only [z, polar_sq, ← assembly_norm, hn]
  · intro p
    rw [← hn, ← one_div_mul_eq_div]
    simpa only [z, polar_sq] using hc p w

def decode (U : Four →ₗ[ℝ] Plane d) : Plane d →ₗ[ℝ] Four where
  toFun y i := ⟪U (Pi.single i 1), y⟫
  map_add' x y := by ext; simp [inner_add_right]
  map_smul' t x := by ext; simp [real_inner_smul_right]

lemma decode_law (a b : Fin N → Four) {U : Four →ₗ[ℝ] Plane d}
    {V : Plane d →ₗᵢ[ℝ] Ambient N} (he : ∀ w, V (U w) = assembly a b w)
    (x : Fin N → ℝ) (i : Fin 4) :
    decode U (projected V x) i =
      ∑ p, (a p i * Real.cos (2*Real.pi*x p) + b p i * Real.sin (2*Real.pi*x p)) := by
  change ⟪U (Pi.single i 1), LinearMap.adjoint V.toLinearMap (trig x)⟫ = _
  rw [LinearMap.adjoint_inner_right]
  change ⟪V (U (Pi.single i 1)), trig x⟫ = _
  simp only [he, coordinates, unit_pair]

lemma lift_shift {U : Four →ₗ[ℝ] Plane d} (hs : Function.Surjective U)
    {v : Four} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w, pairing4 v w ^ 2 ≤ r^2 * ‖U w‖^2) :
    ∃ y : Plane d, decode U y = v ∧ ‖y‖ ≤ r := by
  obtain ⟨R,hR⟩ := U.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let L := ((pairing4 v).comp R).toContinuousLinearMap
  let y := (InnerProductSpace.toDual ℝ (Plane d)).symm L
  have hy (w : Four) : ⟪y, U w⟫ = pairing4 v w := by
    have hh : U (R (U w) - w) = 0 := by
      rw [map_sub, show U (R (U w)) = U w from LinearMap.congr_fun hR (U w), sub_self]
    have hz := h (R (U w) - w)
    rw [hh, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, map_sub] at hz
    unfold y
    rw [InnerProductSpace.toDual_symm_apply]
    change pairing4 v (R (U w)) = pairing4 v w
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  refine ⟨y,?_,?_⟩
  · ext i
    change ⟪U (Pi.single i 1), y⟫ = _
    rw [real_inner_comm, hy, unit_pair]
  · obtain ⟨w,hw⟩ := hs y
    have hh := h w
    rw [← hy w, hw, real_inner_self_eq_norm_sq] at hh
    by_cases hn : ‖y‖ = 0
    · exact hn.le.trans hr
    rw [sq (‖y‖^2)] at hh
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp
      ((mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hn)).mp hh)

end SmoothProjection
end

open SmoothProjection in
theorem Conjectures.TriangleLogSaving.Zj05 : (let V := Fin 4 → ℝ
let dot := fun x y : V => ∑ i : Fin 4, x i * y i
∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
  ∀ (N : ℕ) (a b : Fin N → V) (v : Fin 4 → V) (r : Fin 4 → ℝ),
  (∀ i, 0 ≤ r i) →
  let L := fun (p : Fin N) (w : V) => (dot (a p) w)^2 + (dot (b p) w)^2
  let Q := fun w => ∑ p : Fin N, L p w
  (∀ p w, L p w ≤ δ * Q w) →
  (∀ i w, (dot (v i) w)^2 ≤ (r i)^2 * Q w) →
  ∀ f : V → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
    let B := Set.Icc (0:Fin N → ℝ) 1
    let Y := fun (x : Fin N → ℝ) (i : Fin 4) =>
      ∑ p : Fin N, (a p i * Real.cos (2*Real.pi*x p) + b p i * Real.sin (2*Real.pi*x p))
    let D := fun x => ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
      (-1:ℝ)^S.card*f (fun i => Y x i + ∑ j ∈ S, v j i)
    MeasureTheory.IntegrableOn D B ∧ |∫ x in B, D x| ≤ C * ∏ i, r i) := by
  intro A dot
  obtain ⟨C,hC,bound⟩ := SmoothProjection.uniform
  refine ⟨C,1/60,hC,by norm_num,?_⟩
  intro N a b v r hr L Q hL hv f hf hb B Y D
  obtain ⟨d,U,V,hs,he⟩ := decompose (assembly a b)
  have hQ (w : Four) : Q w = ‖assembly a b w‖^2 := (assembly_norm a b w).symm
  have hU (w : Four) : ‖U w‖^2 = Q w := by rw [hQ, ← he, V.norm_map]
  have hm : Model (projected V) := projection_law a b hs he (by
    intro p w
    rw [← hQ]
    exact hL p w)
  have lifts (i : Fin 4) : ∃ y : Plane d, decode U y = v i ∧ ‖y‖ ≤ r i := by
    apply lift_shift hs (hr i)
    intro w
    rw [hU]
    exact hv i w
  choose u hu hu' using lifts
  have hf' : Measurable (f ∘ decode U) :=
    hf.comp (decode U).continuous_of_finiteDimensional.measurable
  have hd : D = SmoothProjection.diff u (projected V) (f ∘ decode U) := by
    funext x
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Function.comp_apply, map_add, map_sum, hu]
    congr 2
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, decode_law a b he, Y]
  rw [hd]
  exact bound d hm u r hu' _ hf' (fun y => hb _)
