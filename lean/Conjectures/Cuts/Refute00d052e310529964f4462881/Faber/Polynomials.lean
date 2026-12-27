import Conjectures.Cuts.Refute00d052e310529964f4462881.Chart

noncomputable section
open Filter Metric
open scoped Topology

namespace Mesh.Faber

/-- Taylor coefficient at the origin. -/
def jet (m : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv m f 0 / (m.factorial : ℂ)

theorem jet_zero (f : ℂ → ℂ) : jet 0 f = f 0 := by simp [jet]

theorem jet_congr {f g : ℂ → ℂ} (m : ℕ) (h : f =ᶠ[𝓝 0] g) :
    jet m f = jet m g := by
  unfold jet
  rw [h.iteratedDeriv_eq m]

theorem jet_add {f g : ℂ → ℂ} (m : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet m (fun w => f w + g w) = jet m f + jet m g := by
  have hf' : ContDiffAt ℂ m f 0 := hf.contDiffAt
  have hg' : ContDiffAt ℂ m g 0 := hg.contDiffAt
  rw [jet, jet, jet, iteratedDeriv_fun_add hf' hg', add_div]

theorem jet_mul (m : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    jet m (fun w => c * f w) = c * jet m f := by
  rw [jet, jet, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Only the derivative of order one of the coordinate function
contributes to the Leibniz sum at the origin. -/
theorem jet_shift {f g : ℂ → ℂ} {c : ℂ} (m : ℕ)
    (he : f =ᶠ[𝓝 0] fun w => c + w * g w) (hg : AnalyticAt ℂ g 0) :
    jet (m+1) f = jet m g := by
  have h0 : jet (m+1) (fun _ => c) = 0 := by simp [jet, iteratedDeriv_const]
  have ha : AnalyticAt ℂ (fun w => w * g w) 0 := analyticAt_id.mul hg
  have hid : ContDiffAt ℂ ((m+1 : ℕ)) (fun w : ℂ => w) 0 := contDiffAt_id
  have hd : ContDiffAt ℂ ((m+1 : ℕ)) g 0 := hg.contDiffAt
  rw [jet_congr (m+1) he, jet_add (m+1) analyticAt_const ha, h0, zero_add,
    jet, jet, iteratedDeriv_fun_mul hid hd, Finset.sum_eq_single 1]
  · rw [iteratedDeriv_fun_id_zero, ite_eq_left rfl, Nat.choose_one_right, mul_one,
      Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hn : ((m+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Cauchy estimate in the same normalization. -/
theorem jet_bound {f : ℂ → ℂ} {R B : ℝ} (m : ℕ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) R))
    (hb : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B) :
    ‖jet m f‖ ≤ B / R^m := by
  have hd : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
    hf.differentiableOn.diffContOnCl_ball (fun _ hw => hw)
  have hb' (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) : ‖f w‖ ≤ B :=
    hb w (by simpa [mem_sphere] using hw)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hd hb'
  rw [jet, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  field_simp

end Mesh.Faber

end

noncomputable section
open Filter Polynomial
open scoped Topology

namespace Mesh.Faber

/-- Generating function with a variable numerator. -/
def kernel (H f : ℂ → ℂ) (Z w : ℂ) : ℂ := f w / (1 - Z * w / H w)

lemma kernel_at {H f : ℂ → ℂ} {Z w : ℂ} (hh : AnalyticAt ℂ H w)
    (hn : H w ≠ 0) (hf : AnalyticAt ℂ f w) (hd : 1 - Z * w / H w ≠ 0) :
    AnalyticAt ℂ (kernel H f Z) w :=
  hf.fun_div (analyticAt_const.fun_sub ((analyticAt_const.fun_mul analyticAt_id).fun_div hh hn)) hd

private lemma kernel_zero {H f : ℂ → ℂ} (hh : AnalyticAt ℂ H 0)
    (hn : H 0 ≠ 0) (hf : AnalyticAt ℂ f 0) (Z : ℂ) :
    AnalyticAt ℂ (kernel H f Z) 0 :=
  kernel_at hh hn hf (by simp)

/-- Peeling off the constant term of the geometric factor gives a
polynomial recurrence of depth m. -/
def poly (H : ℂ → ℂ) (m : ℕ) (f : ℂ → ℂ) : Polynomial ℂ :=
  match m with
  | 0 => C (f 0)
  | n+1 => C (jet (n+1) f) + X * poly H n (fun w => f w / H w)

theorem poly_eval {H f : ℂ → ℂ} (hh : AnalyticAt ℂ H 0)
    (hn : H 0 ≠ 0) (hf : AnalyticAt ℂ f 0) (m : ℕ) (Z : ℂ) :
    (poly H m f).eval Z = jet m (kernel H f Z) := by
  induction m generalizing f with
  | zero => simp [poly, kernel, jet_zero]
  | succ m ih =>
    let g := kernel H (fun w => f w / H w) Z
    have hg : AnalyticAt ℂ g 0 := kernel_zero hh hn (hf.fun_div hh hn) Z
    have hk : AnalyticAt ℂ (fun w => Z * g w) 0 := analyticAt_const.fun_mul hg
    have hden : AnalyticAt ℂ (fun w => 1 - Z * w / H w) 0 :=
      analyticAt_const.fun_sub ((analyticAt_const.fun_mul analyticAt_id).fun_div hh hn)
    have he : kernel H f Z =ᶠ[𝓝 0] fun w => f w + w * (Z * g w) := by
      filter_upwards [hden.continuousAt.eventually_ne (by simp : 1 - Z * 0 / H 0 ≠ 0),
        hh.continuousAt.eventually_ne hn] with w hw hnw
      have hne : H w - Z * w ≠ 0 := by
        intro hw'
        apply hw
        rw [← sub_eq_zero.mp hw', div_self hnw, sub_self]
      unfold g kernel
      field_simp
      ring
    have hw : (fun w => w * (Z * g w)) =ᶠ[𝓝 (0:ℂ)] fun w => 0 + w * (Z * g w) := by
      simp
    have hm : AnalyticAt ℂ (fun w => w * (Z * g w)) 0 := analyticAt_id.fun_mul hk
    rw [poly, eval_add, eval_C, eval_mul, eval_X, ih (hf.fun_div hh hn),
      jet_congr (m+1) he, jet_add (m+1) hf hm,
      jet_shift m hw hk, jet_mul]

/-- Taylor coefficients of a geometric series, with no restriction
on the size of the parameter. -/
theorem geometric_jet (m : ℕ) (a : ℂ) :
    jet m (fun w => 1 / (1 - a * w)) = a^m := by
  let f := fun w : ℂ => 1 / (1 - a * w)
  have hd : AnalyticAt ℂ (fun w => 1 - a * w) 0 :=
    analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.fun_div hd (by simp)
  have he : f =ᶠ[𝓝 0] fun w => 1 + w * (a * f w) := by
    filter_upwards [hd.continuousAt.eventually_ne (by simp : 1 - a * 0 ≠ 0)] with w hw
    unfold f
    field_simp
    ring
  change jet m f = a^m
  induction m with
  | zero => simp [jet_zero, f]
  | succ m ih =>
    rw [jet_shift m he (analyticAt_const.fun_mul hf), jet_mul, ih, pow_succ']

end Mesh.Faber

end

noncomputable section
open Filter Metric HalfLog
open scoped Topology Real

namespace Mesh.Faber

variable {T H : ℂ → ℂ}

def numerator (T H : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 - w * deriv H w / H w) / T w ^ 3

def family (T H : ℂ → ℂ) (m : ℕ) := seriesForm T H (poly H m (numerator T H))

lemma numerator_at (hc : Chart T H) {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (numerator T H) w := by
  have hmem : w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball] using hw
  have hh := hc.ha w hmem
  exact (analyticAt_const.fun_sub ((analyticAt_id.fun_mul hh.deriv).fun_div hh (hc.hn w hw))).fun_div
    ((hc.ta w hmem).fun_pow 3) (pow_ne_zero 3 (hc.tn w hw))

lemma as_jet (hc : Chart T H) (m : ℕ) (u : ℂ) :
    (poly H m (numerator T H)).eval (H u / u) =
      jet m (kernel H (numerator T H) (H u / u)) :=
  poly_eval (hc.ha 0 (mem_ball_self zero_lt_one)) (by rw [hc.h0]; exact one_ne_zero)
    (numerator_at hc (by simp)) m _

lemma nome_norm (z : ℂ) : ‖nome z‖ = r z.im := by
  simp [nome, Complex.norm_exp, r, Complex.mul_re, Complex.mul_im]

lemma nome_wall (y : ℝ) : nome (wall y) = -(r y : ℂ) := by
  have he : (π : ℂ) * Complex.I * wall y = (π : ℂ) * Complex.I + ((-π*y : ℝ) : ℂ) := by
    unfold wall
    push_cast
    rw [mul_add, mul_one, ← mul_assoc, mul_assoc _ Complex.I Complex.I, Complex.I_mul_I]
    ring
  rw [nome, he, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, neg_one_mul]
  rfl

lemma series_diff (hc : Chart T H) (P : Polynomial ℂ) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (seriesForm T H P) z := by
  have hn : nome z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, nome_norm, r, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz
  have hd : DifferentiableAt ℂ nome z := by unfold nome; fun_prop
  have ht := (hc.ta _ hn).differentiableAt.comp z hd
  have hh := (hc.ha _ hn).differentiableAt.comp z hd
  have harg := hh.div hd (Complex.exp_ne_zero _)
  exact (ht.pow 3).mul (P.differentiableAt.comp z harg)

lemma series_period (T H : ℂ → ℂ) (P : Polynomial ℂ) (z : ℂ) :
    seriesForm T H P (2+z) = seriesForm T H P z := by
  have he : nome (2+z) = nome z := by
    rw [nome, nome, mul_add, mul_comm _ (2:ℂ), ← mul_assoc, Complex.exp_add,
      Complex.exp_two_pi_mul_I, one_mul]
  rw [seriesForm, seriesForm, he]

end Mesh.Faber

end
