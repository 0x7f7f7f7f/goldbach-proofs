import Mathlib

/-!
Finite contours for dyadic reconstruction. The height of the rectangles may
depend on the requested rate, but never on the truncation index.
-/
open MeasureTheory Set
noncomputable section
namespace DyMellin
open Complex

def pt (x y : ℝ) : ℂ := x + y * I

@[simp] lemma pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] lemma pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

def H (a b y : ℝ) (f : ℂ → ℂ) := ∫ u in a..b, f (pt u y)
def V (T x : ℝ) (f : ℂ → ℂ) := ∫ u in (-T)..T, f (pt x u)

/-- Counterclockwise rectangle integral divided by i. -/
def box (a b T : ℝ) (f : ℂ → ℂ) :=
  V T b f - V T a f - I * (H a b (-T) f - H a b T f)

def Off (f : ℂ → ℂ) := ∀ z ≠ (0 : ℂ), ContinuousAt f z

variable {T a b : ℝ} {f g : ℂ → ℂ}

lemma px (ha : a ≠ 0) (u : ℝ) : pt a u ≠ 0 := by
  intro h
  exact ha (by simpa using congrArg re h)

lemma py (hb : b ≠ 0) (u : ℝ) : pt u b ≠ 0 := by
  intro h
  exact hb (by simpa using congrArg im h)

lemma Off.vert (hf : Off f) (ha : a ≠ 0) : Continuous fun u => f (pt a u) := by
  apply continuous_iff_continuousAt.2
  intro u
  exact (hf _ (px ha u)).comp (f := fun t => pt a t) (by unfold pt; fun_prop)

lemma Off.horiz (hf : Off f) (hb : b ≠ 0) : Continuous fun u => f (pt u b) := by
  apply continuous_iff_continuousAt.2
  intro u
  exact (hf _ (py hb u)).comp (f := fun t => pt t b) (by unfold pt; fun_prop)

lemma box_eq (ha : a ≠ 0) (hb : b ≠ 0) (ht : T ≠ 0)
    (h : ∀ z ≠ (0 : ℂ), f z = g z) : box a b T f = box a b T g := by
  have hv : ∀ x : ℝ, x ≠ 0 → V T x f = V T x g := by
    intro x hx
    exact congrArg (fun k : ℝ → ℂ => ∫ u in (-T)..T, k u) (funext fun u => h _ (px hx u))
  have hh : ∀ x : ℝ, x ≠ 0 → H a b x f = H a b x g := by
    intro x hx
    exact congrArg (fun k : ℝ → ℂ => ∫ u in a..b, k u) (funext fun u => h _ (py hx u))
  rw [box, box, hv _ ha, hv _ hb, hh _ ht, hh _ (neg_ne_zero.mpr ht)]

lemma box_mul (a b T : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    box a b T (fun z => c * f z) = c * box a b T f := by
  simp only [box, V, H, intervalIntegral.integral_const_mul]
  ring

lemma Off.mul (c : ℂ) (hf : Off f) : Off (fun z => c * f z) :=
  fun z hz => continuousAt_const.mul (hf z hz)

lemma box_sub (ha : a ≠ 0) (hb : b ≠ 0) (ht : T ≠ 0)
    (hf : Off f) (hg : Off g) :
    box a b T (fun z => f z - g z) = box a b T f - box a b T g := by
  unfold box V H
  rw [intervalIntegral.integral_sub ((hf.vert hb).intervalIntegrable ..)
      ((hg.vert hb).intervalIntegrable ..),
    intervalIntegral.integral_sub ((hf.vert ha).intervalIntegrable ..)
      ((hg.vert ha).intervalIntegrable ..),
    intervalIntegral.integral_sub ((hf.horiz (neg_ne_zero.mpr ht)).intervalIntegrable ..)
      ((hg.horiz (neg_ne_zero.mpr ht)).intervalIntegrable ..),
    intervalIntegral.integral_sub ((hf.horiz ht).intervalIntegrable ..)
      ((hg.horiz ht).intervalIntegrable ..)]
  ring

lemma zero_box (hf : DifferentiableOn ℂ f (Icc a b ×ℂ Icc (-T) T)) (hab : a ≤ b)
    (ht : 0 ≤ T) : box a b T f = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (pt a (-T)) (pt b T)
    (by simpa only [pt_re, pt_im, uIcc_of_le hab, uIcc_of_le (neg_le_self ht)] using hf)
  simp only [pt_re, pt_im, smul_eq_mul] at h
  change H a b (-T) f - H a b T f + I * V T b f - I * V T a f = 0 at h
  unfold box
  linear_combination -I * h + (V T b f - V T a f) * I_sq

/-- A common normalization for every pole in this rectangle. -/
def Z (T : ℝ) := box (-T) 3 T (fun z => z⁻¹)

lemma invOff : Off fun z => z⁻¹ := fun _ hz => continuousAt_id.inv₀ hz

lemma Z_ne (ht : 0 < T) : Z T ≠ 0 := by
  have h₃ : (3 : ℝ) ≠ 0 := by norm_num
  have hn := neg_ne_zero.mpr ht.ne'
  have hv : ∀ x : ℝ, x ≠ 0 →
      (V T x (fun z => z⁻¹)).re = ∫ u in (-T)..T, ((pt x u)⁻¹).re := by
    intro x hx
    exact (reCLM.intervalIntegral_comp_comm ((invOff.vert hx).intervalIntegrable ..)).symm
  have hh : ∀ y : ℝ, y ≠ 0 →
      (H (-T) 3 y (fun z => z⁻¹)).im = ∫ u in (-T)..3, ((pt u y)⁻¹).im := by
    intro y hy
    exact (imCLM.intervalIntegral_comp_comm ((invOff.horiz hy).intervalIntegrable ..)).symm
  have ab : -T < (3 : ℝ) := by linarith
  have tt : -T < T := by linarith
  have ha : 0 < (V T 3 (fun z => z⁻¹)).re := by
    rw [hv 3 h₃]
    refine intervalIntegral.integral_pos tt (continuous_re.comp (invOff.vert h₃)).continuousOn ?_
      ⟨0, ⟨by linarith, ht.le⟩, ?_⟩
    · intro x _
      rw [inv_re, pt_re]
      exact div_nonneg (by norm_num) (normSq_nonneg _)
    rw [inv_re, pt_re]
    exact div_pos (by norm_num) (normSq_pos.mpr (px h₃ 0))
  have hb : (V T (-T) (fun z => z⁻¹)).re ≤ 0 := by
    rw [hv _ hn]
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg tt.le
    intro x _
    apply neg_nonneg.mpr
    rw [inv_re, pt_re]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)
  have hc : 0 ≤ (H (-T) 3 (-T) (fun z => z⁻¹)).im := by
    rw [hh _ hn]
    apply intervalIntegral.integral_nonneg ab.le
    intro x _
    rw [inv_im, pt_im]
    exact div_nonneg (by linarith) (normSq_nonneg _)
  have hd : (H (-T) 3 T (fun z => z⁻¹)).im ≤ 0 := by
    rw [hh _ ht.ne']
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg ab.le
    intro x _
    apply neg_nonneg.mpr
    rw [inv_im, pt_im]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)
  intro hz
  have he := congrArg re hz
  simp only [Z, box, sub_re, I_mul_re, sub_im, zero_re] at he
  linarith

lemma entire_slope (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((differentiableOn_dslope (Filter.univ_mem : univ ∈ nhds (0 : ℂ))).mpr
    hf.differentiableOn)

lemma residue (ht : 0 < T) (hf : Differentiable ℂ f) :
    box (-T) 3 T (fun z => f z / z) = f 0 * Z T := by
  have h₃ : (3 : ℝ) ≠ 0 := by norm_num
  have hn := neg_ne_zero.mpr ht.ne'
  have dc : Off (fun z => f z / z) := fun _ hz =>
    hf.continuous.continuousAt.div continuousAt_id hz
  have h := zero_box (f := dslope f 0) (entire_slope hf).differentiableOn
    (show -T ≤ 3 by linarith) ht.le
  have he : ∀ z ≠ 0, dslope f 0 z = f z / z - f 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero]
    ring
  rw [box_eq hn h₃ ht.ne' he, box_sub hn h₃ ht.ne' dc (invOff.mul (f 0)), box_mul] at h
  exact sub_eq_zero.mp h

lemma primitive (ha : a ≠ 0) (hb : b ≠ 0) (ht : T ≠ 0) (hg : Off g)
    (dh : ∀ z ≠ (0 : ℂ), HasDerivAt f (g z) z) : box a b T g = 0 := by
  have hh (y : ℝ) (hy : y ≠ 0) : H a b y g = f (pt b y) - f (pt a y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (pt u y))
      (fun u _ => ?_) ((hg.horiz hy).intervalIntegrable ..)
    have hh := ((dh _ (py hy u)).comp (u : ℂ) (h := fun v : ℂ => v + y * I)
      ((hasDerivAt_id' (u : ℂ)).add_const ((y : ℂ) * I))).comp_ofReal
    simpa only [Function.comp_def, mul_one, pt] using hh
  have hv (x : ℝ) (hx : x ≠ 0) : I * V T x g = f (pt x T) - f (pt x (-T)) := by
    rw [V, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (pt x u))
      (fun u _ => ?_) ((hg.vert hx).intervalIntegrable .. |>.const_mul I)
    have hh := ((dh _ (px hx u)).comp (u : ℂ) (h := fun v : ℂ => x + v * I)
      (((hasDerivAt_id' (u : ℂ)).mul_const I).const_add (x : ℂ))).comp_ofReal
    simpa only [Function.comp_def, one_mul, mul_comm I, pt] using hh
  apply mul_left_cancel₀ I_ne_zero
  rw [box, mul_sub, mul_sub, hv b hb, hv a ha, hh T ht, hh _ (neg_ne_zero.mpr ht),
    ← mul_assoc, I_mul_I, mul_zero]
  ring

def ramp (t : ℝ) (d : ℕ) (z : ℂ) := exp ((t : ℂ) * z) / z^(d+1)

lemma off_ramp (t : ℝ) (d : ℕ) : Off (ramp t d) := by
  intro z hz
  unfold ramp
  fun_prop (disch := positivity)

lemma ramp_step (ht : 0 < T) (t : ℝ) (d : ℕ) :
    ((d : ℂ) + 1) * box (-T) 3 T (ramp t (d+1)) =
    (t : ℂ) * box (-T) 3 T (ramp t d) := by
  have h₃ : (3 : ℝ) ≠ 0 := by norm_num
  have hn := neg_ne_zero.mpr ht.ne'
  have ho := (off_ramp t d).mul (t : ℂ)
  have hi := (off_ramp t (d+1)).mul ((d : ℂ) + 1)
  let g := fun z => (t : ℂ) * ramp t d z - ((d : ℂ) + 1) * ramp t (d+1) z
  have hg : Off g := fun z hz => (ho z hz).sub (hi z hz)
  have dh : ∀ z ≠ (0 : ℂ), HasDerivAt (ramp t d) (g z) z := by
    intro z hz
    have idz := hasDerivAt_id' z
    have h := ((idz.const_mul (t : ℂ)).cexp).div (idz.pow (d+1)) (pow_ne_zero _ hz)
    apply h.congr_deriv
    simp only [Pi.pow_apply, g, ramp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp only [pow_succ]
    field_simp
  have h := primitive hn h₃ ht.ne' hg dh
  unfold g at h
  rw [box_sub hn h₃ ht.ne' ho hi, box_mul, box_mul] at h
  exact (sub_eq_zero.mp h).symm

lemma pole (ht : 0 < T) (t : ℝ) (d : ℕ) :
    box (-T) 3 T (ramp t d) = Z T * ((t : ℂ) ^ d / d.factorial) := by
  induction d with
  | zero =>
    have h := residue ht (f := fun z => exp (t * z)) (by fun_prop)
    unfold ramp
    simp only [zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [h, mul_zero, exp_zero, one_mul]
  | succ d ih =>
    apply mul_left_cancel₀ (show (d : ℂ) + 1 ≠ 0 by exact_mod_cast (Nat.succ_ne_zero d))
    rw [ramp_step ht, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hn : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
    field_simp

/-- The three noncentral sides together have length at most 6T. -/
lemma far_edges {D : ℝ} (ab : a ≤ b) (ht : 0 < T) (width : b - a ≤ 2 * T)
    (hd : 0 ≤ D) (bound : ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ T → T ≤ ‖z‖ → ‖f z‖ ≤ D / T) :
    (T ≤ |a| → ‖V T b f - box a b T f‖ ≤ 6 * D) ∧
    (T ≤ |b| → ‖V T a f + box a b T f‖ ≤ 6 * D) := by
  have tt : -T ≤ T := by linarith
  have length_bound {w : ℝ} (hw : w ≤ 2 * T) : D / T * w ≤ 2 * D := by
    calc
      _ ≤ D / T * (2 * T) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by field_simp
  have hh (y : ℝ) (hy : |y| = T) : ‖H a b y f‖ ≤ 2 * D := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := D / T) _).trans
    · apply length_bound
      rwa [abs_of_nonneg (sub_nonneg.mpr ab)]
    intro u hu
    rw [uIoc_of_le ab] at hu
    exact bound _ (by simpa using (Ioc_subset_Icc_self hu : u ∈ Icc a b))
      (by simp [hy]) ((abs_im_le_norm (pt u y)).trans' (by simp [hy]))
  have hv (x : ℝ) (hx : x ∈ Icc a b) (h : T ≤ |x|) : ‖V T x f‖ ≤ 2 * D := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := D / T) _).trans
    · apply length_bound
      rw [abs_of_nonneg (sub_nonneg.mpr tt)]
      linarith
    intro u hu
    rw [uIoc_of_le tt] at hu
    exact bound _ (by simpa using hx)
      (by simpa [abs_le] using (Ioc_subset_Icc_self hu : u ∈ Icc (-T) T))
      ((abs_re_le_norm (pt x u)).trans' (by simpa using h))
  have hc : ‖I * (H a b (-T) f - H a b T f)‖ ≤ 4 * D := by
    rw [norm_mul, norm_I, one_mul]
    apply (norm_sub_le ..).trans
    linarith [hh (-T) (by rw [abs_neg, abs_of_pos ht]), hh T (abs_of_pos ht)]
  constructor
  · intro ha
    rw [box, sub_sub_eq_add_sub, add_sub_right_comm, sub_sub_cancel]
    exact (norm_add_le ..).trans (by linarith [hv a (left_mem_Icc.mpr ab) ha])
  · intro hb
    have e : V T a f + box a b T f = V T b f - I * (H a b (-T) f - H a b T f) := by
      unfold box
      ring
    rw [e]
    exact (norm_sub_le ..).trans (by linarith [hv b (right_mem_Icc.mpr ab) hb])

lemma ramp_bound (d : ℕ) (t : ℝ) (ht : 0 < T)
    (z : ℂ) (h : t * z.re ≤ 3 * t) (hn : T ≤ ‖z‖) :
    ‖ramp t d z‖ ≤ Real.exp (3*t) / T^d / T := by
  rw [ramp, norm_div, norm_exp, re_ofReal_mul, norm_pow, ← div_mul_eq_div_div, ← pow_succ]
  exact div_le_div₀ (by positivity) (Real.exp_le_exp.mpr h)
    (by positivity) (pow_le_pow_left₀ ht.le hn _)

lemma truncated_inversion {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (ht : 3 ≤ T) :
    ‖V T 3 (ramp t d) - Z T * (((max t 0 : ℝ) : ℂ)^d / d.factorial)‖ ≤
      6 * (Real.exp (3*t) / T^d) := by
  have hp : 0 < T := by linarith
  by_cases h : 0 ≤ t
  · rw [max_eq_left h, ← pole hp]
    apply (far_edges (show -T ≤ 3 by linarith) hp (by linarith) (by positivity)
      (f := ramp t d) (D := Real.exp (3*t)/T^d) ?_).1 (by simp [abs_of_pos hp])
    intro z hz _ hn
    exact ramp_bound d t hp z (by nlinarith [hz.2]) hn
  · have hs : t ≤ 0 := le_of_not_ge h
    rw [max_eq_right hs, ofReal_zero, zero_pow (by omega : d ≠ 0), zero_div, mul_zero, sub_zero]
    have dz : DifferentiableOn ℂ (ramp t d) (Icc 3 T ×ℂ Icc (-T) T) := by
      intro z hz
      have hn : z ≠ 0 := by
        intro he
        have hi : 3 ≤ z.re := hz.1.1
        norm_num [he] at hi
      apply DifferentiableAt.differentiableWithinAt
      unfold ramp
      fun_prop (disch := positivity)
    have hb := (far_edges ht hp (by linarith) (by positivity)
      (f := ramp t d) (D := Real.exp (3*t)/T^d) (fun z hz _ hn =>
        ramp_bound d t hp z (by nlinarith [hz.1]) hn)).2 (le_abs_self T)
    rwa [zero_box dz ht hp.le, add_zero] at hb

def coeff (d j : ℕ) : ℂ := (-1 : ℂ)^(d-j) * (d.choose j : ℂ)

def mass (d : ℕ) (u : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (d+1), (-1 : ℝ)^(d-j) * (d.choose j : ℝ) *
    (max ((j : ℝ) - u) 0)^d) / d.factorial

lemma mass_eq (d : ℕ) (u : ℝ) :
    (mass d u : ℂ) = ∑ j ∈ Finset.range (d+1),
      coeff d j * (((max ((j : ℝ) - u) 0 : ℝ) : ℂ)^d / d.factorial) := by
  unfold mass coeff
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma beyond {d m : ℕ} (hd : 1 ≤ d) (hm : 2^d ≤ m) :
    mass d (Real.log m / Real.log 2) = 0 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (2 : ℝ)^d ≤ (m : ℝ) := by exact_mod_cast hm
  have h : (d : ℝ) ≤ Real.log m / Real.log 2 := by
    rw [le_div_iff₀ hl, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hn
  unfold mass
  refine (div_eq_zero_iff).2 (.inl ?_)
  apply Finset.sum_eq_zero
  intro j hj
  have hi : (j : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [max_eq_right (sub_nonpos.mpr (hi.trans h)), zero_pow (by omega : d ≠ 0), mul_zero]

lemma coeff_norm (d j : ℕ) : ‖coeff d j‖ = (d.choose j : ℝ) := by
  simp [coeff]

lemma binomial_kernel (d : ℕ) (u : ℝ) (z : ℂ) :
    ((exp z - 1)^d / z^(d+1)) * exp (-(u : ℂ) * z) =
      ∑ j ∈ Finset.range (d+1), coeff d j * ramp (j-u) d z := by
  rw [sub_eq_add_neg, add_pow, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [ramp, ofReal_sub, ofReal_natCast, sub_mul, sub_eq_add_neg, exp_add,
    exp_nat_mul, neg_mul, coeff]
  ring

lemma V_kernel (d : ℕ) (T u : ℝ) :
    V T 3 (fun z => ((exp z - 1)^d / z^(d+1)) * exp (-(u : ℂ) * z)) =
    ∑ j ∈ Finset.range (d+1), coeff d j * V T 3 (ramp (j-u) d) := by
  unfold V
  simp_rw [binomial_kernel]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
  intro j _
  exact ((off_ramp (j-u) d).vert (show (3 : ℝ) ≠ 0 by norm_num)).intervalIntegrable .. |>.const_mul _

def K (z : ℂ) := dslope Complex.exp 0 z

lemma K_diff : Differentiable ℂ K := by
  exact entire_slope Complex.differentiable_exp

lemma K_zero : K 0 = 1 := by
  rw [K, dslope_same, Complex.deriv_exp, Complex.exp_zero]

lemma K_formula {z : ℂ} (hz : z ≠ 0) : K z = (Complex.exp z - 1) / z := by
  rw [K, dslope_of_ne _ hz, slope_def_field, Complex.exp_zero, sub_zero]

lemma norm_K {T : ℝ} (ht : 0 < T) (z : ℂ) (hr : z.re ≤ 3) (hn : T ≤ ‖z‖) :
    ‖K z‖ ≤ (2 * Real.exp 3) / T := by
  rw [K_formula (norm_pos_iff.mp (ht.trans_le hn)), norm_div]
  refine div_le_div₀ (by positivity) ((norm_sub_le _ _).trans ?_) ht hn
  rw [Complex.norm_exp, norm_one, two_mul]
  exact add_le_add (Real.exp_le_exp.mpr hr) (Real.one_le_exp_iff.mpr (by norm_num))

lemma compact_bound (L : ℂ → ℂ) (hL : Differentiable ℂ L) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, x ∈ Set.Icc (1 : ℝ) 3 → ∀ z : ℂ,
      z.re ∈ Set.Icc (-T) 3 → |z.im| ≤ T →
      ‖L ((x : ℂ) + z / (Real.log 2 : ℂ))‖ ≤ M := by
  have hc : IsCompact (Set.Icc (1 : ℝ) 3 ×ˢ Set.Icc (-T) 3 ×ˢ Set.Icc (-T) T) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf : Continuous fun p : ℝ × ℝ × ℝ =>
      L ((p.1 : ℂ) + ((p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.I) / (Real.log 2 : ℂ)) :=
    hL.continuous.comp (by fun_prop)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun x hx z hz hi => ?_⟩
  apply le_max_of_le_right
  simpa only [Complex.re_add_im] using hM (x, z.re, z.im) ⟨hx, hz, abs_le.mp hi⟩


def W (d : ℕ) (z : ℂ) := K z ^ d / z

lemma W_eq (d : ℕ) (z : ℂ) :
    W d z = (exp z - 1)^d / z^(d+1) := by
  by_cases h : z = 0
  · simp [h, W]
  rw [W, K_formula h, div_pow, ← div_mul_eq_div_div, pow_succ]

def integralAtom (d : ℕ) (T u : ℝ) :=
  V T 3 (fun z => W d z * exp (-(u : ℂ) * z))

/-- The gain per difference absorbs both the binomial cost and any fixed
exponential rate once the height is chosen. -/
def ratio (T : ℝ) := 2 * Real.exp 3 / T

lemma atom_approx {d : ℕ} (hd : 1 ≤ d) (u : ℝ) (ht : 3 ≤ T) :
    ‖integralAtom d T u - Z T * (mass d u : ℂ)‖ ≤
      6 * ratio T ^ d * Real.exp (-3 * u) := by
  have hp : 0 < T := by linarith
  unfold integralAtom
  simp_rw [W_eq]
  rw [V_kernel, mass_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let R := 6 * (Real.exp (3 * ((d : ℝ) - u)) / T^d)
  calc
    _ ≤ ∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) * R := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [mul_left_comm (Z T), ← mul_sub, norm_mul, coeff_norm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (truncated_inversion hd (j-u) ht).trans
      have hjd : (j : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
        (by norm_num)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      unfold R ratio
      rw [show 3 * ((d : ℝ)-u) = (d : ℝ)*3 + (-3 * u) by ring, Real.exp_add,
        Real.exp_nat_mul, div_pow, mul_pow]
      ring

def traceL (L : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  L ((x : ℂ) + z / (Real.log 2 : ℂ))

def integralL (L : ℂ → ℂ) (d : ℕ) (T x : ℝ) :=
  V T 3 (fun z => W d z * traceL L x z)

lemma line_of_L {L : ℂ → ℂ} (hL : Differentiable ℂ L) {M x : ℝ} (d : ℕ)
    (ht : 3 ≤ T) (hm : 0 ≤ M)
    (hM : ∀ z : ℂ, z.re ∈ Set.Icc (-T) 3 → |z.im| ≤ T → ‖traceL L x z‖ ≤ M) :
    ‖integralL L d T x - Z T * L (x : ℂ)‖ ≤ 6 * (ratio T ^ d * M) := by
  have hp : 0 < T := by linarith
  have hd : Differentiable ℂ (fun z => K z ^ d * traceL L x z) :=
    (K_diff.pow _).mul (hL.comp (by fun_prop))
  have hv := residue hp hd
  simp only [traceL, K_zero, one_pow, one_mul, zero_div, add_zero] at hv
  rw [integralL, mul_comm (Z T), ← hv]
  simp only [W, div_mul_eq_mul_div, traceL]
  have hr : 0 ≤ ratio T := by unfold ratio; positivity
  apply (far_edges (show -T ≤ 3 by linarith) hp (by linarith)
    (show 0 ≤ ratio T ^ d * M by positivity) ?_).1 (by simp [abs_of_pos hp])
  intro z hz hi hn
  rw [norm_div, norm_mul, norm_pow]
  apply div_le_div₀ (by positivity) _ hp hn
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_K hp z hz.2 hn) _) (hM z hz hi)
    (norm_nonneg _) (pow_nonneg hr d)

end DyMellin

namespace DyMellin

private theorem series_line_re {x : ℝ} (hx : 1 ≤ x) (y : ℝ) :
    3 ≤ ((x : ℂ) + (3 + (y : ℂ) * Complex.I) / (Real.log 2 : ℂ)).re := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (3 : ℝ) ≤ 3 / Real.log 2 := by
    rw [le_div_iff₀ hp]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [Complex.add_re, Complex.div_ofReal_re]
  norm_num
  linarith

private theorem series_line_kernel (i : ℕ) (c w u : ℂ) (x : ℝ) :
    c * (((i : ℂ) + 1) ^ (-(x : ℂ))) *
        (w * Complex.exp (-((Real.log ((i : ℝ) + 1) / Real.log 2 : ℝ) : ℂ) * u)) =
    w * (c * (((i : ℂ) + 1) ^ (-((x : ℂ) + u / (Real.log 2 : ℂ))))) := by
  have hn : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast (show i + 1 ≠ 0 by omega)
  rw [neg_add, Complex.cpow_add _ _ hn, Complex.cpow_def_of_ne_zero hn (-(u / _)),
    Complex.ofReal_div, Complex.ofReal_log (by positivity), Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  have he : -(Complex.log ((i : ℂ) + 1) / (Real.log 2 : ℂ)) * u =
      Complex.log ((i : ℂ) + 1) * (-(u / (Real.log 2 : ℂ))) := by ring
  rw [he]
  ac_rfl

private theorem series_line_norm (i : ℕ) (c : ℂ) {z : ℂ} (hz : 3 ≤ z.re) :
    ‖c * (((i : ℂ) + 1) ^ (-z))‖ ≤ ‖c‖ / ((i : ℝ) + 1) ^ 3 := by
  have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by simp
  have hcast : (i : ℂ) + 1 = (((i : ℝ) + 1 : ℝ) : ℂ) := by simp
  rw [norm_mul, div_eq_mul_inv, hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.neg_re]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ((i : ℝ) + 1) ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hi (neg_le_neg hz)
    _ = _ := by rw [Real.rpow_neg (by positivity)]; norm_num

/-- Integrate on a finite vertical segment within absolute convergence. -/
theorem series_line (a : ℕ → ℂ) (L : ℂ → ℂ) (W : ℂ → ℂ) (T x : ℝ) (hx : 1 ≤ x)
    (hw : Continuous fun y : ℝ => W (3 + (y : ℂ) * Complex.I))
    (ha : Summable (fun i : ℕ => ‖a (i+1)‖ / ((i : ℝ) + 1)^3))
    (hs : ∀ z : ℂ, 3 ≤ z.re → HasSum (fun i : ℕ => a (i+1) * (((i : ℂ) + 1) ^ (-z))) (L z)) :
    HasSum (fun i : ℕ => a (i+1) * (((i : ℂ) + 1) ^ (-(x : ℂ))) *
      ∫ y : ℝ in (-T)..T, W (3 + (y : ℂ) * Complex.I) *
        Complex.exp (-((Real.log ((i : ℝ)+1) / Real.log 2 : ℝ) : ℂ) * (3 + (y : ℂ) * Complex.I)))
      (∫ y : ℝ in (-T)..T, W (3 + (y : ℂ) * Complex.I) *
        L ((x : ℂ) + (3 + (y : ℂ) * Complex.I) / (Real.log 2 : ℂ))) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun i (y : ℝ) => ‖W (3 + (y : ℂ) * Complex.I)‖ * (‖a (i+1)‖ / ((i : ℝ) + 1)^3))
    ?_ ?_ ?_ ?_ ?_
  · intro i
    apply Continuous.aestronglyMeasurable
    exact continuous_const.mul (hw.mul (by fun_prop))
  · intro i
    refine ae_of_all _ fun y _ => ?_
    rw [series_line_kernel, norm_mul]
    exact mul_le_mul_of_nonneg_left (series_line_norm i _ (series_line_re hx y)) (norm_nonneg _)
  · exact ae_of_all _ fun y _ => ha.mul_left _
  · simp_rw [tsum_mul_left]
    exact (hw.norm.mul continuous_const).intervalIntegrable _ _
  · refine ae_of_all _ fun y _ => ?_
    exact ((hs _ (series_line_re hx y)).mul_left _).congr_fun
      (fun i => series_line_kernel i _ _ _ _)

private theorem line_cutoff_exp {m : ℝ} (hm : 1 ≤ m) :
    Real.exp (-3 * (Real.log m / Real.log 2)) ≤ (m ^ 3)⁻¹ := by
  have hlog : Real.log m ≤ Real.log m / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    apply mul_le_of_le_one_right (Real.log_nonneg hm)
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ Real.exp (-3 * Real.log m) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (by norm_num))
    _ = _ := by
      rw [neg_mul, Real.exp_neg, ← Nat.cast_ofNat (R := ℝ) (n := 3), Real.exp_nat_mul,
        Real.exp_log (by linarith)]

private theorem line_cutoff_term {m x E : ℝ} (hm : 1 ≤ m) (hx : 1 ≤ x) (hE : 0 ≤ E)
    (c d : ℂ) (hd : ‖d‖ ≤ E * Real.exp (-3 * (Real.log m / Real.log 2))) :
    ‖c * ((m : ℂ) ^ (-(x : ℂ))) * d‖ ≤ E * (‖c‖ / m ^ 3) := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.neg_re, Complex.ofReal_re]
  calc
    _ ≤ ‖c‖ * 1 * (E * (m ^ 3)⁻¹) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith)) (norm_nonneg _))
        (hd.trans (mul_le_mul_of_nonneg_left (line_cutoff_exp hm) hE))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Transfer a single-atom estimate to the finite Dirichlet reconstruction. -/
theorem line_cutoff (a : ℕ → ℂ) (B : ℕ → ℝ) (J : ℕ → ℂ) (G Z : ℂ) (x E : ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hx : 1 ≤ x) (hE : 0 ≤ E)
    (ha : Summable (fun i : ℕ => ‖a (i+1)‖ / ((i : ℝ) + 1)^3))
    (hs : HasSum (fun i : ℕ => a (i+1) * (((i : ℂ) + 1) ^ (-(x : ℂ))) * J (i+1)) G)
    (hB : ∀ m, n ≤ m → B m = 0)
    (hj : ∀ m : ℕ, 1 ≤ m →
      ‖J m - Z * (B m : ℂ)‖ ≤ E * Real.exp (-3 * (Real.log m / Real.log 2))) :
    ‖G - Z * (∑ m ∈ Finset.Ico 1 n, a m * ((m : ℂ) ^ (-(x : ℂ))) * (B m : ℂ))‖ ≤
      E * ∑' i : ℕ, ‖a (i+1)‖ / ((i : ℝ) + 1)^3 := by
  have hf : HasSum (fun i : ℕ => a (i+1) * (((i : ℂ) + 1) ^ (-(x : ℂ))) * (B (i+1) : ℂ))
      (∑ m ∈ Finset.Ico 1 n, a m * ((m : ℂ) ^ (-(x : ℂ))) * (B m : ℂ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_comm 1, Nat.cast_add, Nat.cast_one]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hB (i+1) (by omega)]
  refine (hs.sub (hf.mul_left Z)).norm_le_of_bounded (ha.hasSum.mul_left E) ?_
  intro i
  rw [mul_left_comm Z, ← mul_sub]
  have hd := hj (i+1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hd
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
    line_cutoff_term (m := (i : ℝ) + 1) (by simp) hx hE (a (i+1)) _ hd


def recon (a : ℕ → ℂ) (d : ℕ) (x : ℝ) :=
  ∑ m ∈ Finset.Ico 1 (2^d), a m * ((m : ℂ) ^ (-(x : ℂ))) *
    (mass d (Real.log m / Real.log 2) : ℂ)

def cost (a : ℕ → ℂ) := ∑' i : ℕ, ‖a (i+1)‖ / ((i : ℝ) + 1)^3

lemma line_of_a (a : ℕ → ℂ) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (ha : Summable (fun i : ℕ => ‖a (i+1)‖ / ((i : ℝ) + 1)^3))
    (hs : ∀ z : ℂ, 3 ≤ z.re → HasSum (fun i : ℕ => a (i+1) * (((i : ℂ) + 1) ^ (-z))) (L z))
    {T : ℝ} (ht : 3 ≤ T) {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    ‖integralL L d T x - Z T * recon a d x‖ ≤ 6 * ratio T ^ d * cost a := by
  have hT : 0 < T := by linarith
  have hw : Off (W d) := fun z hz => (K_diff.continuous.continuousAt.pow d).div continuousAt_id hz
  have hw' : Continuous (fun y : ℝ => W d (3 + (y : ℂ) * Complex.I)) := by
    simpa only [pt, Complex.ofReal_ofNat] using hw.vert (show (3 : ℝ) ≠ 0 by norm_num)
  apply line_cutoff a (fun m => mass d (Real.log m / Real.log 2))
    (fun m => integralAtom d T (Real.log m / Real.log 2))
    (integralL L d T x) (Z T) x (6 * ratio T ^ d) (2 ^ d) (Nat.one_le_pow d 2 (by decide))
    hx (by unfold ratio; positivity) ha _ (fun _ hm => beyond hd hm)
    (fun _ _ => atom_approx hd _ ht)
  simpa only [integralAtom, integralL, traceL, V, pt, Complex.ofReal_ofNat, Nat.cast_add,
    Nat.cast_one] using series_line a L (W d) T x hx hw' ha hs

end DyMellin
end

open DyMellin

theorem Conjectures.Bsd.DyadicMellinReconstruction : (by
  classical
  exact
    ∀ (a : ℕ → ℂ) (L : ℂ → ℂ),
    let B := fun (d m : ℕ) =>
      (∑ j ∈ Finset.range (d + 1), (-1 : ℝ)^(d - j) * (Nat.choose d j : ℝ) *
        (max ((j : ℝ) - Real.log m / Real.log 2) 0)^d) / (Nat.factorial d : ℝ)
    let H := fun (d : ℕ) (x : ℝ) =>
      ∑ m ∈ Finset.Ico 1 (2^d), a m * ((m : ℂ) ^ (-(x : ℂ))) * (B d m : ℂ)
    Differentiable ℂ L →
      Summable (fun i : ℕ => ‖a (i+1)‖ / ((i : ℝ) + 1)^3) →
      (∀ z : ℂ, 3 ≤ z.re → HasSum (fun i : ℕ =>
        a (i+1) * (((i : ℂ) + 1) ^ (-z))) (L z)) →
      ∀ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
        ∀ x : ℝ, x ∈ Set.Icc (1 : ℝ) 3 →
          ‖L (x : ℂ) - H d x‖ ≤ C / (2 : ℝ)^(A*d)) := by
  intro a L
  dsimp only
  intro hL ha hs A
  let T := 3 + 2 * Real.exp 3 * (2 : ℝ)^A
  have ht : 3 ≤ T := by unfold T; exact le_add_of_nonneg_right (by positivity)
  have hT : 0 < T := by linarith
  have hr : 0 ≤ ratio T := by unfold ratio; positivity
  have he : ratio T ≤ 1 / (2 : ℝ)^A := by
    rw [le_div_iff₀ (by positivity), ratio, div_mul_eq_mul_div, div_le_iff₀ hT, one_mul]
    exact le_add_of_nonneg_left (by norm_num)
  have hn : 0 < ‖Z T‖ := norm_pos_iff.mpr (Z_ne hT)
  have hc : 0 ≤ cost a := tsum_nonneg (fun _ => by positivity)
  obtain ⟨M,hm,hM⟩ := compact_bound L hL T
  refine ⟨6 * (M + cost a) / ‖Z T‖, by positivity, ?_⟩
  intro d hd x hx
  change ‖L (x : ℂ) - recon a d x‖ ≤ _
  apply le_of_mul_le_mul_left _ hn
  rw [← norm_mul, mul_sub]
  have hl := line_of_L hL d ht hm (x := x) (hM x hx)
  have hb := line_of_a a L hL ha hs ht hd hx.1
  calc
    _ ≤ ‖integralL L d T x - Z T * L (x : ℂ)‖ +
        ‖integralL L d T x - Z T * recon a d x‖ := by
      rw [norm_sub_rev (integralL L d T x) (Z T * L (x : ℂ))]
      exact norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 6 * (ratio T ^ d * M) + 6 * ratio T ^ d * cost a := add_le_add hl hb
    _ = 6 * (M + cost a) * ratio T ^ d := by ring
    _ ≤ 6 * (M + cost a) * (1 / (2 : ℝ)^A)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr he d) (by positivity)
    _ = _ := by
      rw [div_pow, one_pow, ← pow_mul]
      field_simp
