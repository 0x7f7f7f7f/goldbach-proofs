import Mathlib

namespace PairTail
open MeasureTheory Real Set Filter
open scoped Topology

noncomputable section

/- The integral kernel has a locally integrable singularity on the plane.
The factor a in the estimate is precisely the radial Jacobian. -/
def K (a : ℝ) := ∫ t in Ioi (0:ℝ), exp (-a*cosh t)

theorem K_nonneg (a : ℝ) : 0 ≤ K a := integral_nonneg fun _ => (exp_pos _).le

theorem K_meas : Measurable K := by
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.integral_prod_right (f := fun a t => exp (-a*cosh t))
    (by apply Continuous.stronglyMeasurable; unfold Function.uncurry; fun_prop)

private theorem t_le_cosh {t : ℝ} (h : 0 ≤ t) : t ≤ cosh t :=
  (self_le_sinh_iff.mpr h).trans (sinh_lt_cosh t).le

private theorem density_int {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => exp (-a*cosh t)) (Ioi (0:ℝ)) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
    (by apply Continuous.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
  exact mul_le_mul_of_nonpos_left (t_le_cosh (le_of_lt ht)) (neg_nonpos.mpr ha.le)

theorem K_decay {a : ℝ} (ha : 0 < a) : a*K a ≤ 4*exp (-(3/4)*a) := by
  have ha' : -a/4 < 0 := by linarith
  have h := (integrableOn_exp_mul_Ioi ha' 0).const_mul (exp (-(3/4)*a))
  have le : K a ≤ ∫ t in Ioi (0:ℝ), exp (-(3/4)*a)*exp ((-a/4)*t) := by
    refine integral_mono_ae (density_int ha) h ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (one_le_cosh t) ha.le,
      mul_le_mul_of_nonneg_left (t_le_cosh (le_of_lt ht)) ha.le]
  rw [integral_const_mul, integral_exp_mul_Ioi ha', mul_zero, exp_zero] at le
  refine (mul_le_mul_of_nonneg_left le ha.le).trans_eq ?_
  field_simp

theorem K_plane : Integrable (fun z : ℂ => K ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := K)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show -(3/4:ℝ) < 0 by norm_num) 0).const_mul 4)
    (measurable_id.mul K_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg ht'.le (K_nonneg t))]
  exact K_decay ht'

def E (z : ℂ) := exp (-(1/4)*‖z‖)

theorem E_int : Integrable E := by
  unfold E
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun a => exp (-(1/4)*a))]
  simpa [Complex.finrank_real_complex, smul_eq_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := 1/4)
      (by norm_num) (by norm_num) (by norm_num)

/- Two differential identities connect a rotation to a hyperbolic shift. -/
def A (x y t : ℝ) := exp (x*cosh t)*cos (y*sinh t)
def B (x y t : ℝ) := exp (x*cosh t)*sin (y*sinh t)
def U (x y t : ℝ) := exp (x*cosh t)*
  (x*sinh t*cos (y*sinh t) - y*cosh t*sin (y*sinh t))
def V (x y t : ℝ) := exp (x*cosh t)*
  (x*sinh t*sin (y*sinh t) + y*cosh t*cos (y*sinh t))

private theorem dA (x y t : ℝ) : HasDerivAt (A x y) (U x y t) t := by
  convert ((Real.hasDerivAt_cosh t).const_mul x).exp.mul
    ((Real.hasDerivAt_sinh t).const_mul y).cos using 1
  · rfl
  unfold U
  ring

private theorem dB (x y t : ℝ) : HasDerivAt (B x y) (V x y t) t := by
  convert ((Real.hasDerivAt_cosh t).const_mul x).exp.mul
    ((Real.hasDerivAt_sinh t).const_mul y).sin using 1
  · rfl
  unfold V
  ring

private theorem rotA {x y : ℝ → ℝ} {s : ℝ} (hx : HasDerivAt x (-y s) s)
    (hy : HasDerivAt y (x s) s) (t : ℝ) :
    HasDerivAt (fun b => A (x b) (y b) t) (-V (x s) (y s) t) s := by
  convert (hx.mul_const (cosh t)).exp.mul (hy.mul_const (sinh t)).cos using 1
  · rfl
  unfold V
  ring

private theorem rotB {x y : ℝ → ℝ} {s : ℝ} (hx : HasDerivAt x (-y s) s)
    (hy : HasDerivAt y (x s) s) (t : ℝ) :
    HasDerivAt (fun b => B (x b) (y b) t) (U (x s) (y s) t) s := by
  convert (hx.mul_const (cosh t)).exp.mul (hy.mul_const (sinh t)).sin using 1
  · rfl
  unfold U
  ring

private theorem A_bound (x y t : ℝ) : ‖A x y t‖ ≤ exp (x*cosh t) := by
  rw [A, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

private theorem B_limit {x : ℝ} (hx : x < 0) (y : ℝ) : Tendsto (B x y) atTop (𝓝 0) := by
  have hc : Tendsto cosh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using t_le_cosh ht
  have h : Tendsto (fun t => exp (x*cosh t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, neg_neg] using
      tendsto_exp_neg_atTop_nhds_zero.comp (hc.const_mul_atTop (neg_pos.mpr hx))
  have hn := h.neg
  rw [neg_zero] at hn
  have b (t : ℝ) : |B x y t| ≤ exp (x*cosh t) := by
    rw [B, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn h
    (fun t => (abs_le.mp (b t)).1) (fun t => (abs_le.mp (b t)).2)

private theorem V_bound {a c x y t : ℝ} (hc : 0 < c) (hx : x ≤ -c)
    (h₁ : |x| ≤ a) (h₂ : |y| ≤ a) (ht : 0 ≤ t) :
    ‖-V x y t‖ ≤ (4*a/c)*exp (-(c/2)*t) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans h₁
  have hp := (cosh_pos t).le
  have hs := sinh_nonneg_iff.mpr ht
  have b : |x*sinh t*sin (y*sinh t)+y*cosh t*cos (y*sinh t)| ≤ 2*a*cosh t := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg hs, abs_of_nonneg hp]
    have h₃ := (mul_le_of_le_one_right (mul_nonneg (abs_nonneg x) hs)
      (abs_sin_le_one (y*sinh t))).trans
      (mul_le_mul h₁ (sinh_lt_cosh t).le hs ha)
    have h₄ := (mul_le_of_le_one_right (mul_nonneg (abs_nonneg y) hp)
      (abs_cos_le_one (y*sinh t))).trans (mul_le_mul_of_nonneg_right h₂ hp)
    linarith only [h₃, h₄]
  have h₅ : c/2*cosh t ≤ exp (c/2*cosh t) := by
    linarith only [add_one_le_exp (c/2*cosh t)]
  rw [norm_neg, V, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp (x*cosh t)*(2*a*cosh t) := mul_le_mul_of_nonneg_left b (exp_pos _).le
    _ = (4*a/c)*(exp (x*cosh t)*(c/2*cosh t)) := by field_simp; ring
    _ ≤ (4*a/c)*(exp (x*cosh t)*exp (c/2*cosh t)) := by gcongr
    _ ≤ _ := by
      rw [← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hx hp,
        mul_le_mul_of_nonneg_left (t_le_cosh ht) hc.le]

private def sector (a s : ℝ) := ∫ t in Ioi (0:ℝ), A (-a*cos s) (-a*sin s) t

private theorem stationary {a s : ℝ} (ha : 0 < a) (hs : 0 < cos s) :
    HasDerivAt (sector a) 0 s := by
  let x := fun b => -a*cos b
  let y := fun b => -a*sin b
  let c := a*cos s/2
  have hc : 0 < c := by unfold c; positivity
  have hn : x s < -c := by
    dsimp only [x,c]
    linarith only [mul_pos ha hs]
  have hset : {b | x b < -c} ∈ 𝓝 s :=
    (show Continuous x by unfold x; fun_prop).continuousAt.eventually (gt_mem_nhds hn)
  have hx : x s < 0 := by linarith
  have hi : IntegrableOn (A (x s) (y s)) (Ioi 0) := by
    have h := density_int (neg_pos.mpr hx)
    rw [neg_neg] at h
    exact Integrable.mono' h (by apply Continuous.aestronglyMeasurable; unfold A; fun_prop)
      (.of_forall (A_bound _ _))
  have bound : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ b ∈ {b | x b < -c},
      ‖-V (x b) (y b) t‖ ≤ (4*a/c)*exp (-(c/2)*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro b hb
    apply V_bound hc (le_of_lt hb) _ _ (le_of_lt ht)
    · rw [show x b = -a*cos b from rfl, abs_mul, abs_neg, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)
    · rw [show y b = -a*sin b from rfl, abs_mul, abs_neg, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_sin_le_one _)
  have diff (b t : ℝ) : HasDerivAt (fun q => A (x q) (y q) t) (-V (x b) (y b) t) b := by
    have dx : HasDerivAt x (-y b) b := by
      convert (Real.hasDerivAt_cos b).const_mul (-a) using 1
      unfold y
      ring
    exact rotA dx ((Real.hasDerivAt_sin b).const_mul (-a)) t
  obtain ⟨h₁,h₂⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b => A (x b) (y b)) (F' := fun b t => -V (x b) (y b) t)
    (bound := fun t => (4*a/c)*exp (-(c/2)*t)) hset
    (.of_forall fun b => by apply Continuous.aestronglyMeasurable; unfold A; fun_prop)
    hi (by apply Continuous.aestronglyMeasurable; unfold V; fun_prop) bound
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).const_mul _)
    (.of_forall fun t b _ => diff b t)
  have h₃ : (∫ t in Ioi (0:ℝ), -V (x s) (y s) t) = 0 := by
    have int : IntegrableOn (V (x s) (y s)) (Ioi 0) := by
      change Integrable (-(V (x s) (y s))) _ at h₁
      simpa only [IntegrableOn, neg_neg] using h₁.neg
    rw [integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => dB (x s) (y s) t) int (B_limit hx _)]
    simp [B]
  rw [h₃] at h₂
  exact h₂

/-- The integral of the tilted kernel on the right half-plane depends only
on the radius. Its angular derivative is an exact derivative in t. -/
theorem tilted {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0:ℝ), A (-z.re) (-z.im) t) = K ‖z‖ := by
  have hne : z ≠ 0 := by rintro rfl; simp at hz
  have ha := norm_pos_iff.mpr hne
  have d (s : ℝ) (hs : s ∈ Ioo (-(π/2)) (π/2)) :=
    stationary ha (cos_pos_of_mem_Ioo hs)
  have harg : z.arg ∈ Ioo (-(π/2)) (π/2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz))
  have eq : sector ‖z‖ z.arg = sector ‖z‖ 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (d s hs).deriv) harg
      ⟨neg_lt_zero.mpr (half_pos pi_pos), half_pos pi_pos⟩
  have h₁ : -‖z‖*cos z.arg = -z.re := by rw [Complex.cos_arg hne]; field_simp
  have h₂ : -‖z‖*sin z.arg = -z.im := by rw [Complex.sin_arg]; field_simp
  unfold sector at eq
  rw [h₁,h₂,cos_zero,sin_zero,mul_one,mul_zero] at eq
  rw [eq]
  simp [A,K]

/- Rotate both arguments together. On a fixed compact core the derivative
in the tilt parameter is exactly the derivative in the angle, with A
replaced by B. The latter integrates to zero by rotation invariance. -/
abbrev Pair := ℂ × ℂ

def size (p : Pair) := ‖p.1‖ + ‖p.2‖
def core (r : ℝ) := {p : Pair | size p ≤ 7*r/8}
def X (p : Pair) := (p.2-p.1).re
def Y (p : Pair) := (p.2-p.1).im
def H (W : ℝ → ℝ) (p : Pair) := W ‖p.1‖ * W ‖p.2‖
def RX (p : Pair) (s : ℝ) := cos s*X p - sin s*Y p
def RY (p : Pair) (s : ℝ) := sin s*X p + cos s*Y p

theorem core_compact (r : ℝ) : IsCompact (core r) := by
  have hc : Continuous size := by unfold size; fun_prop
  refine (isCompact_closedBall (0:Pair) (7*r/8)).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg p.2))
    (le_add_of_nonneg_left (norm_nonneg p.1))).trans hp

private theorem compact_deriv {r : ℝ} {f g : ℝ → Pair → ℝ}
    (hf : ∀ s, Continuous (f s)) (hg : Continuous (fun q : ℝ × Pair => g q.1 q.2))
    (hd : ∀ p s, HasDerivAt (fun b => f b p) (g s p) s) (s : ℝ) :
    HasDerivAt (fun b => ∫ p in core r, f b p) (∫ p in core r, g s p) s := by
  have hc := core_compact r
  have h : IsCompact (Icc (s-1) (s+1) ×ˢ core r) := isCompact_Icc.prod hc
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn hg.continuousOn
  have bound : ∀ᵐ p ∂volume.restrict (core r), ∀ b ∈ Icc (s-1) (s+1), ‖g b p‖ ≤ C := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with p hp
    exact fun b hb => hC (b,p) ⟨hb,hp⟩
  have hgs : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C)
    (Icc_mem_nhds (show s-1 < s by linarith) (show s < s+1 by linarith))
    (.of_forall fun b => (hf b).aestronglyMeasurable)
    ((hf s).continuousOn.integrableOn_compact hc) hgs.aestronglyMeasurable bound
    (integrableOn_const hc.measure_ne_top) (.of_forall fun p b _ => hd p b)).2

private theorem dRX (p : Pair) (s : ℝ) : HasDerivAt (RX p) (-RY p s) s := by
  apply (((Real.hasDerivAt_cos s).mul_const (X p)).sub
    ((Real.hasDerivAt_sin s).mul_const (Y p))).congr_deriv
  unfold RY
  ring

private theorem dRY (p : Pair) (s : ℝ) : HasDerivAt (RY p) (RX p s) s := by
  apply (((Real.hasDerivAt_sin s).mul_const (X p)).add
    ((Real.hasDerivAt_cos s).mul_const (Y p))).congr_deriv
  unfold RX
  ring

private theorem rotation_integral (r s : ℝ) (W : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    (∫ p in core r, H W p * f (RX p s) (RY p s)) =
      ∫ p in core r, H W p * f (X p) (Y p) := by
  let R := rotation (Circle.exp s)
  let rot : Pair → Pair := Prod.map R R
  have h : MeasurePreserving rot volume volume :=
    R.measurePreserving.prod R.measurePreserving
  have e : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have me : MeasurableEmbedding rot := e.prodMap e
  have pre : rot ⁻¹' core r = core r := by
    ext p
    change ‖R p.1‖ + ‖R p.2‖ ≤ 7*r/8 ↔ ‖p.1‖ + ‖p.2‖ ≤ 7*r/8
    rw [R.norm_map, R.norm_map]
  have eq := h.setIntegral_preimage_emb me (fun p => H W p*f (X p) (Y p)) (core r)
  rw [pre] at eq
  refine Eq.trans ?_ eq
  refine setIntegral_congr_fun (core_compact r).measurableSet ?_
  intro p _
  have m : (rot p).2 - (rot p).1 = R (p.2-p.1) := (map_sub R _ _).symm
  have n : H W (rot p) = H W p := by
    change W ‖R p.1‖ * W ‖R p.2‖ = _
    rw [R.norm_map, R.norm_map]
    rfl
  dsimp only
  rw [n]
  unfold X Y
  rw [m, show R (p.2-p.1) = Complex.exp ((s:ℂ)*Complex.I)*(p.2-p.1) from rfl,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  unfold RX RY X Y
  rw [add_comm (sin s*_)]

theorem mean_core {W : ℝ → ℝ} (hw : Continuous W) (r t : ℝ) :
    (∫ p in core r, H W p * A (X p) (Y p) t) =
      ∫ p in core r, H W p * exp (X p) := by
  let F := fun s p => H W p * A (X p) (Y p) s
  let G := fun s p => H W p * U (X p) (Y p) s
  have d (u : ℝ) : HasDerivAt (fun s => ∫ p in core r, F s p) 0 u := by
    have h₁ := compact_deriv (r := r) (f := F) (g := G)
      (by intro; unfold F H X Y A; fun_prop)
      (by unfold G H X Y U; fun_prop)
      (fun p s => (dA _ _ s).const_mul (H W p)) u
    let P := fun s p => H W p * B (RX p s) (RY p s) u
    let Q := fun s p => H W p * U (RX p s) (RY p s) u
    have h₂ := compact_deriv (r := r) (f := P) (g := Q)
      (by intro; unfold P H RX RY X Y B; fun_prop)
      (by unfold Q H RX RY X Y U; fun_prop)
      (fun p s => (rotB (dRX p s) (dRY p s) u).const_mul (H W p)) 0
    have he : (fun s => ∫ p in core r, P s p) =
        fun _ : ℝ => ∫ p in core r, H W p * B (X p) (Y p) u :=
      funext fun s => rotation_integral r s W (fun x y => B x y u)
    have he' : Q 0 = G u := by
      funext p
      simp [Q,G,RX,RY]
    rw [he,he'] at h₂
    exact h₁.congr_deriv (h₂.unique (hasDerivAt_const _ _))
  have eq : (∫ p in core r, F t p) = ∫ p in core r, F 0 p :=
    is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simpa [F,A] using eq

/- On the compact core the distance to the singularity is at least r/8.
The tilted representation is therefore absolutely integrable there. -/
def interaction (W : ℝ → ℝ) (r : ℝ) (p : Pair) :=
  H W p * K ‖(r:ℂ)+p.1-p.2‖

def lead (W : ℝ → ℝ) (r : ℝ) (p : Pair) := H W p * exp (X p) * K r

def tilt (W : ℝ → ℝ) (r : ℝ) (p : Pair) (t : ℝ) :=
  H W p * A (X p) (Y p) t * exp (-r*cosh t)

private theorem X_le (p : Pair) : X p ≤ size p := by
  unfold X size
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans_eq (add_comm _ _))

private theorem tilt_eq {r : ℝ} (hr : 0 < r) {p : Pair} (hp : p ∈ core r)
    (W : ℝ → ℝ) : interaction W r p = ∫ t in Ioi (0:ℝ), tilt W r p t := by
  let z := (r:ℂ)+p.1-p.2
  have he : z.re = r-X p := by
    simp only [z,X,Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  have hi : -z.im = Y p := by
    simp only [z,Y,Complex.sub_im,Complex.add_im,Complex.ofReal_im]
    ring
  have hz : 0 < z.re := by
    rw [he]
    linarith only [hr, (X_le p).trans (show size p ≤ 7*r/8 from hp)]
  unfold interaction
  rw [← tilted hz, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  rw [he,hi]
  unfold tilt A
  dsimp only
  rw [show -(r-X p)*cosh t = X p*cosh t + -r*cosh t by ring, exp_add]
  ring

private theorem tilt_int {r : ℝ} (hr : 0 < r) {W : ℝ → ℝ} (hw : Continuous W) :
    Integrable (Function.uncurry (tilt W r))
      ((volume.restrict (core r)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hc := core_compact r
  have hH : IntegrableOn (fun p => ‖H W p‖) (core r) :=
    (show Continuous (fun p => ‖H W p‖) by unfold H; fun_prop).continuousOn.integrableOn_compact hc
  have h₁ := hH.mul_prod (density_int (show 0 < r/8 by positivity))
  refine Integrable.mono' h₁ (by
    apply Continuous.aestronglyMeasurable
    unfold Function.uncurry tilt A X Y H
    fun_prop) ?_
  have h₂ : ∀ᵐ q ∂(volume.restrict (core r)).prod (volume.restrict (Ioi (0:ℝ))),
      q.1 ∈ core r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hc.measurableSet)
  filter_upwards [h₂] with q hq
  obtain ⟨p,t⟩ := q
  have hp : size p ≤ 7*r/8 := hq
  change ‖tilt W r p t‖ ≤ ‖H W p‖ * exp (-(r/8)*cosh t)
  rw [tilt, norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (A_bound _ _ _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [X_le p,hp]) (cosh_pos _).le

theorem core_eq {r : ℝ} (hr : 0 < r) {W : ℝ → ℝ} (hw : Continuous W) :
    (∫ p in core r, interaction W r p) = ∫ p in core r, lead W r p := by
  calc
    _ = ∫ p in core r, ∫ t in Ioi (0:ℝ), tilt W r p t :=
      setIntegral_congr_fun (core_compact r).measurableSet (fun _ h => tilt_eq hr h W)
    _ = ∫ t in Ioi (0:ℝ), ∫ p in core r, tilt W r p t :=
      integral_integral_swap (tilt_int hr hw)
    _ = (∫ p in core r, H W p * exp (X p)) * K r := by
      rw [K, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      unfold tilt
      dsimp only
      rw [integral_mul_const,mean_core hw]
    _ = _ := by unfold lead; rw [integral_mul_const]

/- Two integrable comparison functions. Translation of the second variable
makes the mass of the first one independent of the separation. -/
def mask (r : ℝ) (p : Pair) := E p.1 * K ‖(r:ℂ)+p.1-p.2‖

def massE := ∫ z, E z
def massK := ∫ z : ℂ, K ‖z‖

private theorem mask_nonneg (r : ℝ) (p : Pair) : 0 ≤ mask r p :=
  mul_nonneg (exp_pos _).le (K_nonneg _)

private theorem mask_section (r : ℝ) (z : ℂ) :
    (∫ w : ℂ, mask r (z,w)) = E z * massK := by
  change (∫ w : ℂ, E z * K ‖(r:ℂ)+z-w‖) = _
  rw [integral_const_mul, integral_sub_left_eq_self (fun w : ℂ => K ‖w‖) volume ((r:ℂ)+z)]
  rfl

private theorem mask_int (r : ℝ) : Integrable (mask r) := by
  have hm : Measurable (mask r) :=
    (show Continuous (fun p : Pair => E p.1) by unfold E; fun_prop).measurable.mul
      (K_meas.comp (show Continuous (fun p : Pair => ‖(r:ℂ)+p.1-p.2‖) by fun_prop).measurable)
  refine (integrable_prod_iff (μ := volume) (ν := volume) hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun z => (K_plane.comp_sub_left ((r:ℂ)+z)).const_mul (E z), ?_⟩
  simp_rw [Real.norm_of_nonneg (mask_nonneg _ _), mask_section]
  exact E_int.mul_const _

private theorem mask_integral (r : ℝ) :
    (∫ p, mask r p) = massE * massK := by
  refine (integral_prod _ (mask_int r)).trans ?_
  simp_rw [mask_section]
  rw [integral_mul_const]
  rfl

def weight (W : ℝ → ℝ) (z : ℂ) := exp z.re * W ‖z‖

structure Profile (W : ℝ → ℝ) (D : ℝ) : Prop where
  cont : Continuous W
  pos : 0 < D
  dec : ∀ t : ℝ, 0 ≤ t → 0 < W t ∧ W t ≤ D*exp (-(197/100)*t)

variable {W : ℝ → ℝ} {D r : ℝ}

theorem Profile.weight_pos (h : Profile W D) (z : ℂ) : 0 < weight W z :=
  mul_pos (exp_pos _) (h.dec _ (norm_nonneg z)).1

theorem Profile.weight_int (h : Profile W D) : Integrable (weight W) := by
  have hw := h.cont
  refine Integrable.mono' (E_int.const_mul D)
    (show Continuous (weight W) by unfold weight; fun_prop).aestronglyMeasurable ?_
  refine .of_forall fun z => ?_
  rw [Real.norm_of_nonneg (h.weight_pos z).le]
  refine (mul_le_mul_of_nonneg_left (h.dec _ (norm_nonneg z)).2 (exp_pos z.re).le).trans ?_
  rw [mul_left_comm, ← exp_add, E]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  rw [exp_le_exp]
  linarith only [Complex.re_le_norm z,norm_nonneg z]

theorem Profile.mass_pos (h : Profile W D) (z : ℂ) : 0 < ∫ z, weight W z := by
  have hw := h.cont
  exact integral_pos_of_integrable_nonneg_ne_zero
    (by unfold weight; fun_prop) h.weight_int (fun w => (h.weight_pos w).le) (h.weight_pos z).ne'

private theorem lead_factor (W : ℝ → ℝ) (r : ℝ) :
    lead W r = fun p : Pair => weight W (-p.1)*weight W p.2*K r := by
  funext p
  rw [lead, H, X, Complex.sub_re, sub_eq_add_neg, exp_add, weight, weight,
    Complex.neg_re, norm_neg]
  ring

theorem Profile.lead_int (h : Profile W D) (r : ℝ) : Integrable (lead W r) := by
  rw [lead_factor]
  exact (h.weight_int.comp_neg.mul_prod h.weight_int).mul_const _

theorem lead_integral (W : ℝ → ℝ) (r : ℝ) :
    (∫ p, lead W r p) = (∫ z, weight W z)^2*K r := by
  rw [lead_factor, integral_mul_const]
  have eq := integral_prod_mul (μ := volume) (ν := volume) (fun z => weight W (-z)) (weight W)
  rw [integral_neg_eq_self, ← sq] at eq
  exact congrArg (· * K r) eq

theorem Profile.H_pos (h : Profile W D) (p : Pair) : 0 < H W p :=
  mul_pos (h.dec _ (norm_nonneg p.1)).1 (h.dec _ (norm_nonneg p.2)).1

theorem Profile.H_le (h : Profile W D) (p : Pair) :
    H W p ≤ D^2*exp (-(197/100)*size p) := by
  obtain ⟨h₁,h₂⟩ := h.dec _ (norm_nonneg p.1)
  obtain ⟨h₃,h₄⟩ := h.dec _ (norm_nonneg p.2)
  refine (mul_le_mul h₂ h₄ h₃.le (h₁.le.trans h₂)).trans_eq ?_
  unfold size
  rw [mul_add,exp_add]
  ring

def rate (r : ℝ) := exp (-(1+1/4)*r)

private theorem outside {p : Pair} (hp : p ∈ (core r)ᶜ) : 7*r/8 < size p :=
  lt_of_not_ge hp

theorem Profile.H_decay (h : Profile W D) (p : Pair) (hp : 7*r/8 ≤ size p) :
    H W p ≤ D^2*rate r*E p.1 := by
  refine (h.H_le p).trans ?_
  rw [mul_assoc, rate, E, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  unfold size at hp ⊢
  linarith only [hp, norm_nonneg p.1, norm_nonneg p.2]

theorem Profile.actual_pos (h : Profile W D) (r : ℝ) (p : Pair) :
    0 ≤ interaction W r p := mul_nonneg (h.H_pos p).le (K_nonneg _)

theorem Profile.actual_bound (h : Profile W D) (r : ℝ) (p : Pair) (hp : 7*r/8 ≤ size p) :
    interaction W r p ≤ D^2*rate r*mask r p := by
  unfold interaction mask
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.H_decay p hp) (K_nonneg _)

theorem Profile.actual_int (h : Profile W D) (r : ℝ) : Integrable (interaction W r) := by
  have hw := h.cont
  have hm : Measurable (interaction W r) :=
    (show Continuous (H W) by unfold H; fun_prop).measurable.mul
      (K_meas.comp (show Continuous (fun p : Pair => ‖(r:ℂ)+p.1-p.2‖) by fun_prop).measurable)
  refine Integrable.mono' ((mask_int r).const_mul (D^2*rate 0)) hm.aestronglyMeasurable ?_
  refine .of_forall fun p => ?_
  rw [Real.norm_of_nonneg (h.actual_pos r p), mask, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h.H_decay p ?_) (K_nonneg _)
  unfold size
  simp only [mul_zero,zero_div]
  positivity

theorem Profile.lead_pos (h : Profile W D) (r : ℝ) (p : Pair) :
    0 ≤ lead W r p :=
  mul_nonneg (mul_nonneg (h.H_pos p).le (exp_pos _).le) (K_nonneg _)

theorem Profile.lead_bound (h : Profile W D) (hr : 1 ≤ r)
    (p : Pair) (hp : 7*r/8 ≤ size p) :
    lead W r p ≤ 4*D^2*rate r*(E p.1*E p.2) := by
  have hr' := zero_lt_one.trans_le hr
  have hk : K r ≤ 4*exp (-(3/4)*r) :=
    (le_mul_of_one_le_left (K_nonneg r) hr).trans (K_decay hr')
  have hx : -(197/100)*size p + X p + -(3/4)*r ≤
      -(1+1/4)*r + (-(1/4)*‖p.1‖ + -(1/4)*‖p.2‖) := by
    have hx := X_le p
    unfold size at hx hp ⊢
    linarith only [hx,hp,hr']
  calc
    _ ≤ D^2*exp (-(197/100)*size p)*exp (X p)*(4*exp (-(3/4)*r)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (h.H_le p) (exp_pos _).le)
        hk (K_nonneg _) (by positivity)
    _ = 4*D^2 * exp (-(197/100)*size p + X p + -(3/4)*r) := by
      rw [exp_add,exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (4*D^2), rate, E, E, ← exp_add, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by positivity)

/- Bounding both complementary integrals separately avoids all estimates
of the kernel at the origin. -/
private theorem tail {f g : Pair → ℝ} {c : ℝ}
    (hf : Integrable f) (hg : Integrable g) (pf : ∀ p, 0 ≤ f p)
    (pg : ∀ p, 0 ≤ g p) (hc : 0 ≤ c)
    (le : ∀ p, 7*r/8 ≤ size p → f p ≤ c*g p) :
    |∫ p in (core r)ᶜ, f p| ≤ c*(∫ p, g p) := by
  rw [abs_of_nonneg (integral_nonneg pf), ← integral_const_mul]
  have hm := (core_compact r).measurableSet.compl
  have hi := hg.const_mul c
  exact (setIntegral_mono_on hf.integrableOn hi.integrableOn hm
    (fun p hp => le p (outside hp).le)).trans
    (setIntegral_le_integral hi (.of_forall fun p => mul_nonneg hc (pg p)))

def constC (D : ℝ) := D^2*(massE*massK + 4*massE*massE)+1

theorem constC_pos (D : ℝ) : 0 < constC D := by
  have ha : 0 ≤ massE := integral_nonneg fun _ => (exp_pos _).le
  have hb : 0 ≤ massK := integral_nonneg fun _ => K_nonneg _
  unfold constC
  positivity

theorem Profile.estimate (h : Profile W D) (hr : 1 ≤ r) :
    |(∫ p, interaction W r p) - (∫ z, weight W z)^2*K r| ≤ constC D * rate r := by
  have hs := (core_compact r).measurableSet
  have hz := zero_lt_one.trans_le hr
  have hr' : 0 < rate r := exp_pos _
  have h₁ := tail (r := r) (h.actual_int r) (mask_int r)
    (h.actual_pos r) (mask_nonneg r) (show 0 ≤ D^2*rate r by positivity) (h.actual_bound r)
  have h₂ := tail (r := r) (h.lead_int r) (E_int.mul_prod E_int)
    (h.lead_pos r) (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
    (show 0 ≤ 4*D^2*rate r by positivity) (h.lead_bound hr)
  rw [mask_integral] at h₁
  have em : (∫ p : Pair, E p.1*E p.2) = massE*massE :=
    integral_prod_mul (μ := volume) (ν := volume) E E
  rw [em] at h₂
  rw [← lead_integral, ← integral_add_compl hs (h.actual_int r),
    ← integral_add_compl hs (h.lead_int r), core_eq hz h.cont, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  unfold constC
  linarith only [hr']

/- The problem uses two iterated real integrals for plane measure. -/
def plane (f : ℂ → ℝ) :=
  ∫ x : ℝ, ∫ y : ℝ, f ((x:ℂ) + Complex.I*(y:ℂ))

theorem plane_eq {f : ℂ → ℝ} (hf : Integrable f) : plane f = ∫ z, f z := by
  have he := Complex.volume_preserving_equiv_real_prod.symm
  have hi := he.integrable_comp_of_integrable hf
  refine Eq.trans ?_ (he.integral_comp' f)
  refine Eq.trans ?_ (integral_prod _ hi).symm
  unfold plane
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply]
  exact congrArg f (by rw [Complex.ext_iff]; simp)

theorem plane_pair {f : Pair → ℝ} (hf : Integrable f) :
    plane (fun z => plane (fun w => f (z,w))) = ∫ p, f p := by
  have he : (fun z => plane (fun w => f (z,w))) =ᵐ[volume] fun z => ∫ w, f (z,w) :=
    hf.prod_right_ae.mono fun _ h => plane_eq h
  exact (plane_eq (hf.integral_prod_left.congr he.symm)).trans
    ((integral_congr_ae he).trans (integral_prod _ hf).symm)

theorem Profile.normalized (h : Profile W D) (hr : 1 ≤ r) :
    |plane (fun z => plane (fun w => interaction W r (z,w)))/(2*π) -
      2*π*(plane (weight W)/(2*π))^2*K r| ≤ constC D/(2*π)*rate r := by
  rw [plane_pair (h.actual_int r), plane_eq h.weight_int]
  have norm (a b c : ℝ) : a/(2*π) - 2*π*(b/(2*π))^2*c = (a-b^2*c)/(2*π) := by
    field_simp
  rw [norm, abs_div, abs_of_pos (show 0 < 2*π by positivity), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.estimate hr) (by positivity)

end
end PairTail

theorem Conjectures.EdgePublic.GeoScreenedPairTail : (by
  classical
  exact (let K := fun a : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-a*Real.cosh t)
let b := Real.sqrt 3/2
let ω := (1:ℂ)/2+Complex.I*(b:ℂ)
let L := fun z : ℤ × ℤ => (z.1:ℂ)+(z.2:ℂ)*ω

let int := fun (f : ℂ → ℝ) => ∫ x : ℝ, ∫ y : ℝ, f ((x:ℂ)+Complex.I*(y:ℂ))
∀ (W : ℝ → ℝ) (D : ℝ), Continuous W → 0 < D →
 (∀ t : ℝ, 0 ≤ t → 0 < W t ∧ W t ≤ D*Real.exp (-(197/100)*t)) →
let c := int (fun z => Real.exp z.re*W ‖z‖)/(2*Real.pi)
let J := fun r : ℝ => int (fun z => int (fun w =>
 W ‖z‖*W ‖w‖*K ‖(r:ℂ)+z-w‖))/(2*Real.pi)
0 < c ∧ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r : ℝ, 1 ≤ r →
 |J r-2*Real.pi*c^2*K r| ≤ C*Real.exp (-(1+δ)*r))) := by
  intro K b ω L int W D hw hd dec c J
  have h : PairTail.Profile W D := ⟨hw,hd,dec⟩
  have hc : 0 < PairTail.plane (PairTail.weight W) := by
    rw [PairTail.plane_eq h.weight_int]
    exact h.mass_pos (L (0,0))
  refine ⟨div_pos hc (by positivity), PairTail.constC D/(2*Real.pi), 1/4,
    div_pos (PairTail.constC_pos _) (by positivity), by norm_num, ?_⟩
  intro r hr
  exact h.normalized hr
