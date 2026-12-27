import Conjectures.Cuts.Refute00d052e310529964f4462881.Contour.Sampling

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

/- Move a chord to greater height without assuming periodicity.
   Both vertical sides are retained. -/
def side (g : ℂ → ℂ) (x y Y : ℝ) : ℂ :=
  ∫ t : ℝ in y..Y, g (x + Complex.I*t)

private lemma positive_height {y Y t : ℝ} (hy : 0 < y) (hY : 0 < Y)
    (ht : t ∈ uIcc y Y) : 0 < t := by
  rcases mem_uIcc.mp ht with h | h
  · exact hy.trans_le h.1
  · exact hY.trans_le h.1

private lemma rectangle {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    {y Y : ℝ} (hy : 0 < y) (hY : 0 < Y) :
    chord g y - chord g Y = Complex.I * (side g (-1) y Y - side g 1 y Y) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (⟨-1, y⟩ : ℂ) (⟨1, Y⟩ : ℂ) (by
      intro z hz
      exact (hd z (positive_height hy hY hz.2)).differentiableWithinAt)
  change (∫ x : ℝ in (-1 : ℝ)..1, g (x + y * Complex.I)) -
      (∫ x : ℝ in (-1 : ℝ)..1, g (x + Y * Complex.I)) +
      Complex.I * (∫ t : ℝ in y..Y, g (((1 : ℝ) : ℂ) + t * Complex.I)) -
      Complex.I * (∫ t : ℝ in y..Y, g (((-1 : ℝ) : ℂ) + t * Complex.I)) = 0 at h
  simp only [chord, side, mul_comm Complex.I] at h ⊢
  linear_combination h

private lemma decay_integral {M a y Y : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hy : 0 < y) :
    (∫ t : ℝ in y..Y, M * Real.exp (-a*t)) ≤ M / a := by
  have hder (t : ℝ) : HasDerivAt (fun s => -(M/a) * Real.exp (-a*s))
      (M * Real.exp (-a*t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-a)).exp.const_mul (-(M/a))) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have he : Real.exp (-a*y) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_pos ha hy).le)
  have hh : 0 ≤ M/a := div_nonneg hM ha.le
  linarith [mul_le_of_le_one_right hh he, mul_nonneg hh (Real.exp_pos (-a*Y)).le]

private lemma side_bound {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    {x M a y Y : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hb : ∀ t : ℝ, 0 < t → ‖g (x + Complex.I*t)‖ ≤ M * Real.exp (-a*t))
    (hy : 0 < y) (hY : y ≤ Y) : ‖side g x y Y‖ ≤ M / a := by
  have hc : ContinuousOn (fun t : ℝ => g (x + Complex.I*t)) (Icc y Y) := by
    intro t ht
    have hp : 0 < ((x:ℂ)+Complex.I*t).im := by simpa using hy.trans_le ht.1
    exact ((hd _ hp).continuousAt.comp (f := fun s : ℝ => (x:ℂ)+Complex.I*s)
      (x := t) (by fun_prop)).continuousWithinAt
  unfold side
  refine (intervalIntegral.norm_integral_le_integral_norm hY).trans ?_
  refine (intervalIntegral.integral_mono_on hY (hc.norm.intervalIntegrable_of_Icc hY)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht => hb t (hy.trans_le ht.1))).trans ?_
  exact decay_integral hM ha hy

theorem arc_bound {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hc : cusp g) (ht : Tendsto g Samples.high (𝓝 0))
    {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hb : ∀ x : ℝ, x = -1 ∨ x = 1 → ∀ t : ℝ, 0 < t →
      ‖g (x + Complex.I*t)‖ ≤ M * Real.exp (-a*t)) :
    ‖arcInt g‖ ≤ 2 * M / a := by
  have htop := chord_zero ht
  refine le_of_tendsto (HalfLog.Contour.lifted_tendsto hd hc).norm ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [HalfLog.Contour.lifted_eq hd hy]
  have hlim : Tendsto (fun Y => ‖chord g y - chord g Y‖) atTop (𝓝 ‖chord g y‖) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub htop).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop y] with Y hY
  rw [rectangle hd hy (hy.trans_le hY), norm_mul, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul, add_div]
  exact add_le_add (side_bound hd hM ha (hb (-1) (Or.inl rfl)) hy hY)
    (side_bound hd hM ha (hb 1 (Or.inr rfl)) hy hY)

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

/- After the leading growth of G has been paid for, keep one full
   exponential of the gap for the side integral. -/
def wallBound (g : ℂ → ℂ) (m : ℕ) (v M : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y →
    ‖g (wall y)‖ * Real.exp (-π * v * y) ≤ M * Real.exp (-(v-m)*y)

variable {G : ℕ → ℂ → ℂ} {m : ℕ} {v w M : ℝ}

lemma wall_mono {g : ℂ → ℂ} (hb : wallBound g m v M) (hM : 0 ≤ M) (hw : v ≤ w) :
    wallBound g m w M := by
  intro y hy
  have he : -π*w*y = -π*v*y + -π*(w-v)*y := by ring
  rw [he, Real.exp_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hb y hy) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) hM
  have hx := mul_nonneg (mul_nonneg (show 0 ≤ π-1 by linarith [Real.pi_gt_three])
    (sub_nonneg.mpr hw)) hy.le
  linarith

private lemma at_side (h : Principal G) (hb : wallBound (G m) m v M)
    (x : ℝ) (hx : x = -1 ∨ x = 1) (t : ℝ) (ht : 0 < t) :
    ‖tone (G m) v (x + Complex.I*t)‖ ≤ M * Real.exp (-(v-m)*t) := by
  have hs : G m (x + Complex.I*t) = G m (wall t) := by
    rcases hx with rfl | rfl
    · have hp : 0 < (((-1:ℝ):ℂ)+Complex.I*t).im := by simpa using ht
      rw [← h.period m _ hp, wall, Complex.ofReal_neg, Complex.ofReal_one,
        show (2:ℂ)+(-1+Complex.I*t) = 1+Complex.I*t by ring]
    · rw [wall, Complex.ofReal_one]
  rw [tone, norm_mul, hs, osc_norm]
  simpa using hb t ht

theorem coeff_bound (h : Principal G) (hv : (m:ℝ) < v) (hM : 0 ≤ M)
    (hb : wallBound (G m) m v M) :
    ‖coeff (G m) v‖ ≤ 2 * M / (v-m) :=
  arc_bound (tone_diff h m v) (tone_cusp h m ((Nat.cast_nonneg m).trans hv.le))
    (tone_high h hv) hM (sub_pos.mpr hv) (at_side h hb)

theorem crude_bound (h : Principal G) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ v : ℝ, (m:ℝ) < v →
      wallBound (G m) m v (C * ((m:ℝ)+1)^5) := by
  obtain ⟨C, hC, hc⟩ := h.crude
  refine ⟨C, hC, fun m v hv y hy => ?_⟩
  refine (mul_le_mul_of_nonneg_right (hc m y hy) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) (by positivity)
  have hx := mul_nonneg (mul_nonneg (show 0 ≤ π-1 by linarith [Real.pi_gt_three])
    (sub_nonneg.mpr hv.le)) hy.le
  linarith

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

variable {G : ℕ → ℂ → ℂ} {m : ℕ} {v M : ℝ}

def total : ℝ := 1 + ∑' j : ℕ, invSquare j

lemma total_pos : 0 < total := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg invSquare_nonneg)

private lemma one_bound (h : Principal G) (hv : (m:ℝ) < v) (hM : 0 ≤ M)
    (hb : wallBound (G m) m v M) (j : ℕ) :
    ‖coeff (G m) (freq j v)‖ ≤ 2 * M / (v-m) * invSquare j := by
  have hv₀ := (Nat.cast_nonneg m).trans hv.le
  have hw := freq_ge j hv₀
  have hm : 0 < v-(m:ℝ) := sub_pos.mpr hv
  have hj : 1 ≤ ((j:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have hgap : (v-m)*((j:ℝ)+1)^2 ≤ freq j v - m := by
    rw [freq]
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) m) hj]
  refine (coeff_bound h (hv.trans_le hw) hM (wall_mono hb hM hw)).trans ?_
  rw [invSquare, div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hgap

theorem correction_bound (h : Principal G) (hv₁ : 1 ≤ v) (hv : (m:ℝ) < v)
    (hM : 0 ≤ M) (hb : wallBound (G m) m v M) :
    |correction G m (Real.log v/2)| ≤
      Real.exp ((Real.log v/2)/2) * (M * total / (v-m)) := by
  have hgap : 0 < v-(m:ℝ) := sub_pos.mpr hv
  let f (j : ℕ) := coeff (G m) (freq j v)
  have hs := invSquare_sum.mul_left (2*M/(v-m))
  have hnorm : Summable (fun j => ‖f j‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (one_bound h hv hM hb)
  have hsum : |(∑' j : ℕ, f j).re| ≤ 2*M/(v-m) * total := by
    refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hnorm).trans ?_)
    refine (hnorm.tsum_le_tsum (one_bound h hv hM hb) hs).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [correction_series h m hv₁, abs_div, abs_mul, Real.abs_exp,
    show |(2:ℝ)| = 2 by norm_num]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
    (Real.exp_pos _).le) zero_le_two).trans_eq ?_
  ring

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

/- Two choices of height. Write x for the square root of the frequency.
   The comparison with the splitting point is made on the product x*y. -/
lemma large_exponent {m v x y ρ d : ℝ} (hx : 0 < x) (hxx : x^2 = v)
    (hy : 0 < y) (hρ : ρ < 1) (hm : m ≤ ρ*v) (hd : d ≤ x*y) :
    π*m*y + -π*v*y ≤ -((1-ρ)*d)*x + -(v-m)*y := by
  have h₁ : (1-ρ)*d*x ≤ (v-m)*y := by
    calc
      _ ≤ (1-ρ)*(x*y)*x := by gcongr
      _ = (v-ρ*v)*y := by rw [← hxx]; ring
      _ ≤ _ := by gcongr
  have hv : 0 < v := hxx ▸ sq_pos_of_pos hx
  have h₂ : 0 ≤ (π-2)*(v-m)*y := by
    have hmv := hm.trans (mul_le_of_le_one_left hv.le hρ.le)
    exact mul_nonneg (mul_nonneg (by linarith [Real.pi_gt_three])
      (sub_nonneg.mpr hmv)) hy.le
  linarith

lemma small_exponent {m v x y A c ρ d : ℝ} (hx : 0 < x) (hxx : x^2 = v)
    (hy : 0 < y) (hm₀ : 0 ≤ m) (hm : m ≤ v) (hA : 0 < A)
    (hρ : 0 < ρ) (hd : 0 < d) (hd₁ : d ≤ 1/2)
    (hd₂ : d ≤ c / (π+A+1)) (hxy : x*y ≤ d) :
    π*m*x⁻¹ + A/x⁻¹ - c/y + -π*v*y ≤ -((1-ρ)*d)*x + -(v-m)*y := by
  have h₁ : π*m*x⁻¹ ≤ π*x := by
    rw [← div_eq_mul_inv, div_le_iff₀ hx, mul_assoc, ← sq, hxx]
    exact mul_le_mul_of_nonneg_left hm Real.pi_pos.le
  have h₂ : (π+A+1)*x ≤ c/y := by
    rw [le_div_iff₀ hy, mul_assoc, mul_comm (π+A+1)]
    exact (mul_le_mul_of_nonneg_right hxy (by positivity)).trans
      ((le_div_iff₀ (by positivity)).mp hd₂)
  have h₃ : (1-ρ)*d*x ≤ x := by
    apply mul_le_of_le_one_left hx.le
    nlinarith [mul_nonneg hρ.le hd.le]
  have hv : 0 ≤ v := hm₀.trans hm
  have h₄ : 0 ≤ (π-1)*v*y :=
    mul_nonneg (mul_nonneg (by linarith [Real.pi_gt_three]) hv) hy.le
  rw [div_inv_eq_mul]
  linarith [mul_nonneg hm₀ hy.le]

/- Taking ten copies of the linear exponential bound absorbs the fifth
   power of v. The remaining half of the decay is uniform in the index. -/
lemma absorb {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 < x →
      (2*x^2)^5 * Real.exp (-a*x) ≤ B * Real.exp (-(a/2)*x) := by
  refine ⟨2^5 * ((a/20)^10)⁻¹, by positivity, fun x hx => ?_⟩
  have he : (a/20)^10 * x^10 ≤ Real.exp ((a/2)*x) := by
    rw [← mul_pow, show a/2*x = (10:ℕ)*(a/20*x) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (a/20*x)]) 10
  have hb : x^10 ≤ ((a/20)^10)⁻¹ * Real.exp ((a/2)*x) :=
    (le_inv_mul_iff₀ (by positivity)).mpr he
  rw [mul_pow, ← pow_mul, show 2 * 5 = (10:ℕ) by rfl]
  calc
    _ ≤ 2^5 * (((a/20)^10)⁻¹ * Real.exp ((a/2)*x)) * Real.exp (-a*x) := by gcongr
    _ = _ := by
      rw [← mul_assoc, mul_assoc _ (Real.exp _) _, ← Real.exp_add,
        show a/2*x + -a*x = -(a/2)*x by ring]

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

variable {G : ℕ → ℂ → ℂ}

private lemma far_preliminary (h : Principal G) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ m : ℕ, ∀ v : ℝ, 1 ≤ v → (m:ℝ) ≤ ρ*v →
      wallBound (G m) m v (C * ((2*v)^5 * Real.exp (-a * Real.sqrt v))) := by
  obtain ⟨C, hc, hcr⟩ := h.crude
  obtain ⟨D, c, A, hD, hpos, hA, hlo⟩ := h.low
  let d := min (1/2) (c / (π+A+1))
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ 1/2 := min_le_left _ _
  have hd₂ : d ≤ c / (π+A+1) := min_le_right _ _
  refine ⟨C+D, (1-ρ)*d, by positivity, mul_pos (by linarith) hd, ?_⟩
  intro m v hv hm y hy
  let x := Real.sqrt v
  have hv₀ := zero_lt_one.trans_le hv
  have hx : 0 < x := Real.sqrt_pos.mpr hv₀
  have hxx : x^2 = v := Real.sq_sqrt hv₀.le
  have hx₁ : 1 ≤ x := by nlinarith
  have hxv : x ≤ v := by nlinarith
  have hmv := hm.trans (mul_le_of_le_one_left hv₀.le hρ'.le)
  have hcombine : ∀ P L E : ℝ, P ≤ C+D → 0 ≤ P → L ≤ 2*v → 0 ≤ L →
      ‖G m (wall y)‖ ≤ P * L^5 * Real.exp E →
      E + -π*v*y ≤ -((1-ρ)*d)*x + -(v-m)*y →
      ‖G m (wall y)‖ * Real.exp (-π*v*y) ≤
        (C+D) * ((2*v)^5 * Real.exp (-((1-ρ)*d)*x)) * Real.exp (-(v-m)*y) := by
    intro P L E hP hP₀ hL hL₀ hb he
    refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← mul_assoc (C+D), mul_assoc _ (Real.exp _) _,
      ← Real.exp_add]
    exact mul_le_mul (mul_le_mul hP (pow_le_pow_left₀ hL₀ hL 5)
      (by positivity) (by positivity)) (Real.exp_monotone he) (by positivity) (by positivity)
  rcases le_total d (x*y) with hlarge | hsmall
  · exact hcombine C ((m:ℝ)+1) (π*m*y) (le_add_of_nonneg_right hD.le) hc.le
      (by linarith) (by positivity) (hcr m y hy)
      (large_exponent hx hxx hy hρ' hm hlarge)
  · have hy₂ : 2*y ≤ x⁻¹ := by
      rw [← one_div, le_div_iff₀ hx]
      linarith
    have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx₁
    refine hcombine D (1+(x⁻¹)⁻¹) (π*m*x⁻¹+A/x⁻¹-c/y)
      (le_add_of_nonneg_left hc.le) hD.le (by rw [inv_inv]; linarith) (by positivity)
      (hlo m y x⁻¹ hy hy₂ hxi) ?_
    exact small_exponent hx hxx hy (Nat.cast_nonneg _) hmv hA hρ hd hd₁ hd₂ hsmall

theorem far_bound (h : Principal G) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, ∀ v : ℝ, 1 ≤ v → (m:ℝ) ≤ ρ*v →
      wallBound (G m) m v (C * Real.exp (-c * Real.sqrt v)) := by
  obtain ⟨C, a, hC, ha, hb⟩ := far_preliminary h hρ hρ'
  obtain ⟨B, hB, hpoly⟩ := absorb ha
  refine ⟨C*B, a/2, by positivity, by positivity, ?_⟩
  intro m v hv hm y hy
  have he := hpoly (Real.sqrt v) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hv))
  rw [Real.sq_sqrt (zero_le_one.trans hv)] at he
  refine (hb m v hv hm y hy).trans ?_
  rw [mul_assoc C B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) (Real.exp_pos _).le

end Mesh.Contour

end

noncomputable section
open HalfLog
namespace Mesh
namespace Contour

variable {G : ℕ → ℂ → ℂ}

theorem correction_edge (h : Principal G) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ v : ℝ, (m:ℝ) < v →
      |correction G m (Real.log v/2)| ≤
        Real.exp ((Real.log v/2)/2) * (C * circleCost m v) := by
  obtain ⟨C, hC, hb⟩ := crude_bound h
  have ht := total_pos
  refine ⟨C*total, by positivity, fun m hm v hv => ?_⟩
  have hv₁ : 1 ≤ v := le_trans (by exact_mod_cast hm : 1 ≤ (m:ℝ)) hv.le
  refine (correction_bound h hv₁ hv (by positivity) (hb m v hv)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [circleCost, ← mul_div_assoc, mul_right_comm C _ total]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide : 5 ≤ 6))
      (by positivity)) (sub_nonneg.mpr hv.le)

theorem correction_far (h : Principal G) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ m : ℕ, 1 ≤ m → ∀ v : ℝ, 1 ≤ v → (m:ℝ) ≤ ρ*v →
      |correction G m (Real.log v/2)| ≤
        Real.exp ((Real.log v/2)/2) * (C * Real.exp (-c * Real.sqrt v)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := far_bound h hρ hρ'
  have ht := total_pos
  have hd := sub_pos.mpr hρ'
  refine ⟨C * total / (1-ρ), c, by positivity, hc, fun m _ v hv hm => ?_⟩
  have hgap : 1-ρ ≤ v-m := by linarith [le_mul_of_one_le_right hd.le hv]
  have hmv := sub_pos.mp (hd.trans_le hgap)
  refine (correction_bound h hv hmv (by positivity) (hb m v hv hm)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div, mul_right_comm C _ total]
  exact div_le_div_of_nonneg_left (by positivity) hd hgap

end Contour

theorem has_correctors {G : ℕ → ℂ → ℂ} (h : Principal G) : ∃ b, Correctors b :=
  ⟨Contour.correction G, Contour.correction_good h,
    fun m n _ hn => Contour.correction_hit h m n hn,
    Contour.correction_edge h, Contour.correction_far h⟩

end Mesh

end
