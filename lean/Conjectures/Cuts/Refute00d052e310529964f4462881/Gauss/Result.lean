import Conjectures.Cuts.Refute00d052e310529964f4462881.Gauss.Kernel

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

def Fast (g : ℝ → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖g x‖ * (1+|x|)^k ≤ C

variable {g f : ℝ → ℂ}

theorem Fast.integrable (hg : Fast g) (hc : Continuous g) : Integrable g := by
  obtain ⟨C, _, h⟩ := hg 2
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1+x^2)]
  exact (mul_le_mul_of_nonneg_left (show 1+x^2 ≤ (1+|x|)^2 by
    nlinarith [sq_abs x, abs_nonneg x]) (norm_nonneg (g x))).trans (h x)

theorem Fast.add (hf : Fast f) (hg : Fast g) : Fast (fun x => f x + g x) := by
  intro k
  obtain ⟨C, hC, hc⟩ := hf k
  obtain ⟨D, hD, hd⟩ := hg k
  refine ⟨C+D, by positivity, fun x => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ (1+|x|)^k)).trans ?_
  rw [add_mul]
  exact add_le_add (hc x) (hd x)

theorem Fast.scale (hf : Fast f) (c : ℂ) : Fast (fun x => c * f x) := by
  intro k
  obtain ⟨C, hC, hc⟩ := hf k
  refine ⟨‖c‖*C + 1, by positivity, fun x => ?_⟩
  rw [norm_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

theorem Fast.mul_var (hf : Fast f) : Fast (fun x : ℝ => (x:ℂ) * f x) := by
  intro k
  obtain ⟨C, hC, hc⟩ := hf (k+1)
  refine ⟨C, hC, fun x => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |x|, mul_assoc]
  refine le_trans ?_ (hc x)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
    (norm_nonneg _)

theorem Fast.star (hf : Fast f) : Fast (fun x => star (f x)) := by
  simpa only [Fast, norm_star] using hf

theorem Fast.poly (hf : Fast f) (k : ℕ) :
    Fast (fun x => ((1+|x|)^k : ℝ) * f x) := by
  intro l
  obtain ⟨C, hC, hc⟩ := hf (k+l)
  refine ⟨C, hC, fun x => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_comm _ ‖f x‖, mul_assoc, ← pow_add]
  exact hc x

theorem ground_fast : Fast ground := by
  intro k
  refine ⟨Real.exp ((k:ℝ)^2), Real.exp_pos _, fun x => ?_⟩
  rw [ground_norm]
  have h : 1 + |x| ≤ Real.exp |x| := by simpa only [add_comm] using Real.add_one_le_exp |x|
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_monotone
  nlinarith [sq_nonneg ((k:ℝ) - |x|), sq_nonneg (k:ℝ), sq_abs x, sq_nonneg x,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg x)]

theorem abs_split (x y : ℝ) : 1 + |x+y| ≤ (1+|x|)*(1+|y|) := by
  nlinarith [abs_add_le x y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem point_bound (w : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ, ‖point w t x‖ * (1+|x|)^k ≤ C * (1+|t|)^k := by
  obtain ⟨D, hD, hd⟩ := ground_fast k
  refine ⟨D*(1+|-(w/2)|)^k, by positivity, fun t x => ?_⟩
  let y := x - (t-w/2)
  have hx : 1+|x| ≤ (1+|y|) * ((1+|t|) * (1+|-(w/2)|)) := by
    calc
      _ = 1+|y+(t+ -(w/2))| := by rw [show y+(t+ -(w/2)) = x by unfold y; ring]
      _ ≤ _ := (abs_split _ _).trans
        (mul_le_mul_of_nonneg_left (abs_split _ _) (by positivity))
  rw [point_norm, ← ground_norm]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx k)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hd y) (by positivity)).trans_eq (by ring)

end Mesh.Gauss

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

def lift (A : ℝ → ℝ) (t : ℝ) : ℂ := A t

theorem lift_fast {A : ℝ → ℝ} (h : Envelope A) : Fast (lift A) := by
  simpa only [Fast, lift, Complex.norm_real, Real.norm_eq_abs] using h.decay

theorem lift_cont {A : ℝ → ℝ} (h : Envelope A) : Continuous (lift A) :=
  Complex.continuous_ofReal.comp h.cont

def packet (g : ℝ → ℂ) (w x : ℝ) : ℂ :=
  ∫ t : ℝ, point w t x * g t

theorem wave_eq (A : ℝ → ℝ) (w x : ℝ) :
    wave A w x = gain w * packet (lift A) w x := by
  rw [wave, blur, packet, ← integral_add_right_eq_self
    (fun t : ℝ => point w t x * lift A t) (x+w/2), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [point_eq, show u + (x+w/2) - x - w/2 = u by ring, add_comm u]
  unfold weight gain lift
  ring

variable {g : ℝ → ℂ}

theorem point_mul_integrable (hc : Continuous g) (hg : Fast g) (w x : ℝ) :
    Integrable fun t : ℝ => point w t x * g t := by
  apply (hg.integrable hc).norm.mono'
  · exact Continuous.aestronglyMeasurable (by unfold point cis ground; fun_prop)
  exact ae_of_all _ fun t => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (point_le_one _ _ _)

theorem packet_fast (hc : Continuous g) (hg : Fast g) (w : ℝ) : Fast (packet g w) := by
  intro k
  obtain ⟨C, hC, hb⟩ := point_bound w k
  let B (t : ℝ) := C * ((1+|t|)^k * ‖g t‖)
  have hi : Integrable B := by
    have hp := ((hg.poly k).integrable (by fun_prop)).norm.const_mul C
    have he (t : ℝ) : ‖((1+|t|)^k : ℝ) * g t‖ = (1+|t|)^k * ‖g t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp_rw [he] at hp
    exact hp
  refine ⟨|(∫ t : ℝ, B t)| + 1, by positivity, fun x => ?_⟩
  have hm : (∫ t : ℝ, B t) ≤ |(∫ t : ℝ, B t)| + 1 :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  unfold packet
  refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
    (by positivity : 0 ≤ (1+|x|)^k)).trans ?_
  rw [← integral_mul_const]
  refine (integral_mono_of_nonneg (ae_of_all _ fun t =>
    mul_nonneg (norm_nonneg _) (by positivity)) hi (ae_of_all _ fun t => ?_)).trans hm
  dsimp only [B]
  rw [norm_mul, mul_right_comm, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (hb t x) (norm_nonneg _)

end Mesh.Gauss

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

/- Differentiate the translated Gaussian, never the amplitude. -/
def alpha : ℂ := 2 * π * (1 + Complex.I)

def beta (w : ℝ) : ℂ := π * (Complex.I - 1) * w

def gamma : ℂ := -2 * π

theorem point_deriv (w t x : ℝ) :
    HasDerivAt (point w t)
      ((alpha * t + beta w + gamma * x) * point w t x) x := by
  have hl := ((((hasDerivAt_id' x).const_mul (2*(t+w/2))).sub_const
    ((t-w/2)^2)).const_mul π).ofReal_comp
  have hq := ((((hasDerivAt_id' x).sub_const (t-w/2)).pow 2).const_mul (-π)).exp
  have he := (hl.mul_const Complex.I).cexp.mul hq.ofReal_comp
  unfold point cis ground alpha beta gamma
  convert he using 1
  simp only [Pi.pow_apply]
  push_cast
  ring

def moving (w : ℝ) (g : ℝ → ℂ) (x t : ℝ) : ℂ := point w t x * g t

def variation (w : ℝ) (g : ℝ → ℂ) (x t : ℝ) : ℂ :=
  alpha * moving w (fun u => (u:ℂ)*g u) x t +
  (beta w + gamma*x) * moving w g x t

theorem moving_deriv (w : ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    HasDerivAt (fun y => moving w g y t) (variation w g x t) x := by
  have hd := (point_deriv w t x).mul_const (g t)
  have he : variation w g x t =
      (alpha * t + beta w + gamma * x) * point w t x * g t := by
    unfold variation moving
    ring
  rw [he]
  exact hd

variable {g : ℝ → ℂ}

theorem variation_bound (hc : Continuous g) (hg : Fast g) (w x : ℝ) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ t y : ℝ, y ∈ Metric.ball x 1 →
      ‖variation w g y t‖ ≤ B t := by
  let C := ‖beta w‖ + ‖gamma‖ * (‖x‖ + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨_, ((hg.mul_var.integrable (by fun_prop)).norm.const_mul ‖alpha‖).add
    ((hg.integrable hc).norm.const_mul C), fun t y hy => ?_⟩
  have hy' : ‖beta w + gamma * y‖ ≤ C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_lt_of_mem_ball hy).le
      (norm_nonneg _))
  have h (v : ℝ → ℂ) : ‖moving w v y t‖ ≤ ‖v t‖ := by
    rw [moving, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (point_le_one _ _ _)
  rw [variation]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul hy' (h _) (norm_nonneg _) hC

theorem packet_deriv (hc : Continuous g) (hg : Fast g) (w x : ℝ) :
    HasDerivAt (packet g w)
      (alpha * packet (fun t => (t:ℂ)*g t) w x +
        (beta w + gamma*x) * packet g w x) x := by
  obtain ⟨B, hi, hB⟩ := variation_bound hc hg w x
  have h₀ (y : ℝ) : Integrable (moving w g y) := point_mul_integrable hc hg w y
  have h₁ : Integrable (moving w (fun u => (u:ℂ)*g u) x) :=
    point_mul_integrable (by fun_prop) hg.mul_var w x
  have hv := (h₁.const_mul alpha).add ((h₀ x).const_mul (beta w + gamma*x))
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := moving w g) (F' := variation w g)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (h₀ y).aestronglyMeasurable) (h₀ x)
    hv.aestronglyMeasurable (ae_of_all _ hB) hi (ae_of_all _ fun t y _ =>
      moving_deriv w g t y)).2
  unfold variation at he
  rw [integral_add (h₁.const_mul alpha) ((h₀ x).const_mul (beta w + gamma*x)),
    integral_const_mul, integral_const_mul] at he
  exact he

end Mesh.Gauss

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

/- A class closed under differentiation, scalar combinations, and conjugation. -/
inductive Stable : (ℝ → ℂ) → Prop where
  | base : Stable ground
  | integral {g : ℝ → ℂ} (hc : Continuous g) (hg : Fast g) (w : ℝ) :
      Stable (packet g w)
  | add {f g : ℝ → ℂ} (hf : Stable f) (hg : Stable g) : Stable (fun x => f x + g x)
  | scale {f : ℝ → ℂ} (hf : Stable f) (c : ℂ) : Stable (fun x => c * f x)
  | times {f : ℝ → ℂ} (hf : Stable f) : Stable (fun x : ℝ => (x:ℂ)*f x)
  | reflect {f : ℝ → ℂ} (hf : Stable f) : Stable (fun x => star (f x))

variable {f : ℝ → ℂ}

theorem Stable.fast (h : Stable f) : Fast f := by
  induction h with
  | base => exact ground_fast
  | integral hc hg w => exact packet_fast hc hg w
  | add _ _ ih ik => exact ih.add ik
  | scale _ c ih => exact ih.scale c
  | times _ ih => exact ih.mul_var
  | reflect _ ih => exact ih.star

theorem Stable.step (h : Stable f) :
    ∃ g : ℝ → ℂ, Stable g ∧ ∀ x : ℝ, HasDerivAt f (g x) x := by
  induction h with
  | base =>
    refine ⟨_, Stable.base.times.scale gamma, fun x => ?_⟩
    simpa only [point_zero, beta, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
      mul_assoc] using point_deriv 0 0 x
  | @integral g hc hg w =>
    have h₀ := Stable.integral hc hg w
    have h₁ := Stable.integral (by fun_prop) hg.mul_var w
    refine ⟨_, (h₁.scale alpha).add ((h₀.scale (beta w)).add (h₀.times.scale gamma)),
      fun x => ?_⟩
    simpa only [add_mul, mul_assoc] using packet_deriv hc hg w x
  | add _ _ ih ik =>
    obtain ⟨_, hu, hdu⟩ := ih
    obtain ⟨_, hv, hdv⟩ := ik
    exact ⟨_, hu.add hv, fun x => (hdu x).add (hdv x)⟩
  | scale _ c ih =>
    obtain ⟨_, hu, hdu⟩ := ih
    exact ⟨_, hu.scale c, fun x => (hdu x).const_mul c⟩
  | times hf ih =>
    obtain ⟨_, hu, hdu⟩ := ih
    refine ⟨_, hf.add hu.times, fun x => ?_⟩
    simpa only [Complex.ofReal_one, one_mul] using! ((hasDerivAt_id' x).ofReal_comp.mul (hdu x))
  | reflect _ ih =>
    obtain ⟨_, hu, hdu⟩ := ih
    exact ⟨_, hu.reflect, fun x => (hdu x).star⟩

theorem Stable.diff (h : Stable f) : Differentiable ℝ f := by
  obtain ⟨_, _, hd⟩ := h.step
  exact fun x => (hd x).differentiableAt

theorem Stable.iterated (h : Stable f) (j : ℕ) : Stable (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨g, hg, hd⟩ := ih.step
    rw [iteratedDeriv_succ, show deriv (iteratedDeriv j f) = g from funext fun x => (hd x).deriv]
    exact hg

theorem Stable.integrable (h : Stable f) : Integrable f :=
  h.fast.integrable h.diff.continuous

theorem Stable.selfDual (h : Stable f) (he : ∀ x, f (-x) = f x)
    (hF : 𝓕 f = f) : SelfDual f := by
  refine ⟨contDiff_infty.mpr fun n => contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun j _ => (h.iterated j).diff.continuous, fun j _ => (h.iterated j).diff⟩, ?_, he, hF⟩
  intro j k
  obtain ⟨C, hC, hb⟩ := (h.iterated j).fast k
  refine ⟨C, hC, fun x => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x)
    (le_add_of_nonneg_left zero_le_one) k) (norm_nonneg _)).trans (hb x)

theorem wave_stable {A : ℝ → ℝ} (h : Envelope A) (w : ℝ) : Stable (wave A w) := by
  rw [funext (wave_eq A w)]
  exact (Stable.integral (lift_cont h) (lift_fast h) w).scale (gain w)

end Mesh.Gauss

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

variable {g : ℝ → ℂ}

def kernel (g : ℝ → ℂ) (w s x t : ℝ) : ℂ :=
  cis (-2*π*x*s) * (point w t x * g t)

theorem kernel_integrable (hc : Continuous g) (hi : Integrable g) (w s : ℝ) :
    Integrable (Function.uncurry (kernel g w s)) (volume.prod volume) := by
  have hm : Continuous (Function.uncurry (kernel g w s)) := by
    unfold Function.uncurry kernel point cis ground
    fun_prop
  have hn (x t : ℝ) : ‖kernel g w s x t‖ =
      Real.exp (-π*(x + -(t-w/2))^2) * ‖g t‖ := by
    rw [kernel, norm_mul, cis_norm, one_mul, norm_mul, point_norm, sub_eq_add_neg x]
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun t => ?_
    change Integrable (fun x => kernel g w s x t)
    have hc' : Continuous (fun x => kernel g w s x t) := by
      unfold kernel point cis ground
      fun_prop
    apply (((integrable_exp_neg_mul_sq Real.pi_pos).comp_add_right (-(t-w/2))).mul_const
      ‖g t‖).mono' hc'.aestronglyMeasurable
    exact ae_of_all _ fun x => (hn x t).le
  · have he (t : ℝ) : (∫ x : ℝ, ‖kernel g w s x t‖) =
        (∫ x : ℝ, Real.exp (-π*x^2)) * ‖g t‖ := by
      simp_rw [hn]
      rw [integral_mul_const, integral_add_right_eq_self (fun x : ℝ => Real.exp (-π*x^2))]
    simp only [Function.uncurry_apply_pair, he]
    exact hi.norm.const_mul _

theorem packet_fourier (hc : Continuous g) (hi : Integrable g) (w s : ℝ) :
    𝓕 (packet g w) s = ∫ t : ℝ, 𝓕 (point w t) s * g t := by
  rw [fourier_apply]
  calc
    _ = ∫ x : ℝ, ∫ t : ℝ, kernel g w s x t := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [packet, ← integral_const_mul]
      rfl
    _ = ∫ t : ℝ, ∫ x : ℝ, kernel g w s x t :=
      integral_integral_swap (kernel_integrable hc hi w s)
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [fourier_apply, ← integral_mul_const]
      simp only [kernel, mul_assoc]

theorem fourier_scale (v : ℝ → ℂ) (c : ℂ) (s : ℝ) :
    𝓕 (fun x => c*v x) s = c * 𝓕 v s := by
  rw [fourier_apply, fourier_apply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem wave_fourier {A : ℝ → ℝ} (h : Envelope A) (w s : ℝ) :
    𝓕 (wave A w) s = conj (wave A (-w) s) := by
  have hc := lift_cont h
  rw [funext (wave_eq A w), fourier_scale,
    packet_fourier hc ((lift_fast h).integrable hc), wave_eq, packet,
    ← integral_const_mul, ← integral_const_mul, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [point_fourier, point_eq, show t - s - -w/2 = t - s + w/2 by ring,
    ← mul_assoc, ← mul_assoc, gain_phase]
  simp only [map_mul, lift, Complex.conj_ofReal, mul_assoc]

theorem wave_flip (A : ℝ → ℝ) (w x : ℝ) :
    wave A w (-x) = wave (fun t => A (-t)) (-w) x := by
  rw [wave_eq, wave_eq, packet, packet,
    ← integral_neg_eq_self (fun t => point w t (-x) * lift A t) volume]
  simp only [point_flip, gain, angle, neg_sq, lift]

theorem wave_odd {A : ℝ → ℝ} (he : ∀ x, A (-x) = -A x) (w x : ℝ) :
    wave A w (-x) = -wave A (-w) x := by
  rw [wave_flip, wave_eq, wave_eq, packet, packet]
  simp only [lift, he, Complex.ofReal_neg, mul_neg, integral_neg]

theorem wave_even {A : ℝ → ℝ} (he : ∀ x, A (-x) = A x) (w x : ℝ) :
    wave A w (-x) = wave A (-w) x := by
  rw [wave_flip, show (fun t => A (-t)) = A from funext he]

end Mesh.Gauss

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

variable {f g : ℝ → ℂ}

theorem fourier_sum (hf : Integrable f) (hg : Integrable g) (s : ℝ) :
    𝓕 (fun x => f x + g x) s = 𝓕 f s + 𝓕 g s := by
  have hi (u : ℝ → ℂ) (hu : Integrable u) :
      Integrable (fun x : ℝ => cis (-2*π*x*s) * u x) := by
    refine hu.norm.mono' ((Continuous.aestronglyMeasurable
      (show Continuous (fun x : ℝ => cis (-2*π*x*s)) from cis_cont.comp (by fun_prop))).mul
        hu.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by rw [norm_mul, cis_norm, one_mul]
  rw [fourier_apply, fourier_apply, fourier_apply, ← integral_add (hi f hf) (hi g hg)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_add _ _ _)

theorem fourier_reflect (he : ∀ x, f (-x) = f x) (s : ℝ) :
    𝓕 (fun x => star (f x)) s = conj (𝓕 f s) := by
  rw [fourier_apply, fourier_apply, ← integral_conj,
    ← integral_neg_eq_self (fun x : ℝ => cis (-2*π*x*s) * star (f x)) volume]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [he, map_mul, cis_conj, show -2*π*(-x)*s = -(-2*π*x*s) by ring]
  rfl

theorem project_dual (hf : Stable f) (he : ∀ x, f (-x) = f x)
    (hF : ∀ s, 𝓕 f s = conj (f s)) :
    SelfDual (fun x => ((f x).re : ℂ)) := by
  have hr : (fun x => ((f x).re : ℂ)) =
      fun x => (1/2:ℂ) * (f x + star (f x)) := by
    funext x
    change (↑(f x).re : ℂ) = 1/2 * (f x + conj (f x))
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hr]
  apply ((hf.add hf.reflect).scale (1/2)).selfDual
  · exact fun x => by rw [he]
  funext s
  rw [fourier_scale, fourier_sum hf.integrable hf.reflect.integrable, fourier_reflect he,
    hF, starRingEnd_self_apply]
  rw [add_comm]
  rfl

def paired (A : ℝ → ℝ) (w : ℝ) (c : ℂ) (x : ℝ) : ℂ :=
  c * wave A w x + conj c * wave A (-w) x

theorem paired_stable {A : ℝ → ℝ} (h : Envelope A) (w : ℝ) (c : ℂ) :
    Stable (paired A w c) :=
  ((wave_stable h w).scale c).add ((wave_stable h (-w)).scale (conj c))

theorem paired_fourier {A : ℝ → ℝ} (h : Envelope A) (w : ℝ) (c : ℂ) (s : ℝ) :
    𝓕 (paired A w c) s = conj (paired A w c s) := by
  unfold paired
  rw [fourier_sum ((wave_stable h w).scale c).integrable
      ((wave_stable h (-w)).scale (conj c)).integrable, fourier_scale, fourier_scale,
    wave_fourier h, wave_fourier h, neg_neg, map_add, map_mul, map_mul,
    starRingEnd_self_apply, add_comm]

theorem paired_dual {A : ℝ → ℝ} (h : Envelope A) (w : ℝ) (c : ℂ)
    (he : ∀ x : ℝ, paired A w c (-x) = paired A w c x) :
    SelfDual (fun x => ((paired A w c x).re : ℂ)) :=
  project_dual (paired_stable h w c) he (paired_fourier h w c)

end Mesh.Gauss

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh

open Gauss

theorem ground_dual : SelfDual ground :=
  Stable.base.selfDual ground_even ground_fourier

theorem cosine_dual {A : ℝ → ℝ} (h : Envelope A) (he : ∀ x, A (-x) = A x)
    (freq : ℝ) : SelfDual (cosine A freq) := by
  have hp (x : ℝ) : paired A freq (1/2) x = (wave A freq x + wave A (-freq) x) / 2 := by
    unfold paired
    rw [map_div₀, map_one, map_ofNat]
    ring
  have hu : cosine A freq = fun x => ((paired A freq (1/2) x).re : ℂ) := by
    funext x
    rw [hp, cosine]
  rw [hu]
  apply paired_dual h
  intro x
  rw [hp, hp, wave_even he, wave_even he, neg_neg, add_comm]

theorem sine_dual {A : ℝ → ℝ} (h : Envelope A) (he : ∀ x, A (-x) = -A x)
    (freq : ℝ) : SelfDual (sine A freq) := by
  have hp (x : ℝ) : paired A freq (1/(2*Complex.I)) x =
      (wave A freq x - wave A (-freq) x) / (2*Complex.I) := by
    unfold paired
    rw [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I, mul_neg, div_neg]
    ring
  have hu : sine A freq = fun x => ((paired A freq (1/(2*Complex.I)) x).re : ℂ) := by
    funext x
    rw [hp, sine]
  rw [hu]
  apply paired_dual h
  intro x
  rw [hp, hp, wave_odd he, wave_odd he, neg_neg]
  ring

end Mesh

end
