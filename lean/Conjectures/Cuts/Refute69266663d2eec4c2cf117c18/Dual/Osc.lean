import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic

open MeasureTheory Set Filter
noncomputable section
namespace Annulus.Dual

/- Integration by parts for the phase w y − t log y. The reciprocal of
   its derivative has derivative of one sign, so its total variation is
   bounded by the endpoint values even close to the stationary point. -/
section Osc

def osc (w t y : ℝ) : ℂ := e (w * y - t * Real.log y)

def wave (w t : ℝ) (A : ℝ → ℝ) (y : ℝ) : ℂ := (A y : ℂ) * osc w t y

def moment (w t : ℝ) (A : ℝ → ℝ) (a b : ℝ) : ℂ :=
  ∫ y in a..b, wave w t A y

def invSlope (w t y : ℝ) : ℝ := y / (w * y - t)
def slopeD (w t y : ℝ) : ℝ := -t / (w * y - t)^2
def slopeDD (w t y : ℝ) : ℝ := 2 * w * t / (w * y - t)^3

def step (w t : ℝ) (A D : ℝ → ℝ) (y : ℝ) : ℝ :=
  D y * invSlope w t y + A y * slopeD w t y

variable {w t a b y : ℝ} {A D : ℝ → ℝ}

lemma norm_osc (w t y : ℝ) : ‖osc w t y‖ = 1 := e_norm _

lemma norm_wave (w t : ℝ) (A : ℝ → ℝ) (y : ℝ) :
    ‖wave w t A y‖ = |A y| := by
  rw [wave, norm_mul, norm_osc, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma deriv_osc (w t : ℝ) (hy : 0 < y) :
    HasDerivAt (osc w t) (osc w t y * (Complex.I * ((w - t / y : ℝ) : ℂ))) y := by
  have h : HasDerivAt (fun z => w * z - t * Real.log z) (w - t / y) y := by
    simpa [div_eq_mul_inv] using!
      ((hasDerivAt_id' y).const_mul w).sub ((Real.hasDerivAt_log hy.ne').const_mul t)
  exact (h.ofReal_comp.const_mul Complex.I).cexp

lemma deriv_invSlope (hne : w * y - t ≠ 0) :
    HasDerivAt (invSlope w t) (slopeD w t y) y := by
  refine ((hasDerivAt_id' y).fun_div (((hasDerivAt_id' y).const_mul w).sub_const t) hne).congr_deriv ?_
  unfold slopeD
  ring

lemma deriv_slopeD (hne : w * y - t ≠ 0) :
    HasDerivAt (slopeD w t) (slopeDD w t y) y := by
  refine ((hasDerivAt_const y (-t)).fun_div
    ((((hasDerivAt_id' y).const_mul w).sub_const t).pow 2) (pow_ne_zero 2 hne)).congr_deriv ?_
  simp only [slopeDD, Pi.pow_apply, mul_one, zero_mul, Nat.reduceSub, pow_one]
  field_simp [hne]
  ring

lemma slopeD_cont (hne : ∀ y ∈ Icc a b, w * y - t ≠ 0) :
    ContinuousOn (slopeD w t) (Icc a b) :=
  fun y hy => (deriv_slopeD (hne y hy)).continuousAt.continuousWithinAt

lemma invSlope_cont (hne : ∀ y ∈ Icc a b, w * y - t ≠ 0) :
    ContinuousOn (invSlope w t) (Icc a b) :=
  fun y hy => (deriv_invSlope (hne y hy)).continuousAt.continuousWithinAt

lemma wave_cont (ha : 0 < a) (hA : ContinuousOn A (Icc a b)) :
    ContinuousOn (wave w t A) (Icc a b) := by
  have hc : ContinuousOn (osc w t) (Icc a b) :=
    fun y hy => (deriv_osc w t (ha.trans_le hy.1)).continuousAt.continuousWithinAt
  exact (Complex.continuous_ofReal.comp_continuousOn hA).mul hc

lemma step_cont (hne : ∀ y ∈ Icc a b, w * y - t ≠ 0)
    (hA : ContinuousOn A (Icc a b)) (hD : ContinuousOn D (Icc a b)) :
    ContinuousOn (step w t A D) (Icc a b) :=
  (hD.mul (invSlope_cont hne)).add (hA.mul (slopeD_cont hne))

lemma wave_int (w t : ℝ) (ha : 0 < a) (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    IntervalIntegrable (wave w t A) volume a b :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact wave_cont ha hA)

lemma moment_bound {M : ℝ} (w t : ℝ) (hab : a ≤ b)
    (hA : ∀ y ∈ Icc a b, |A y| ≤ M) :
    ‖moment w t A a b‖ ≤ M * (b - a) := by
  conv_rhs => rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hab]
  intro y hy
  rw [norm_wave]
  exact hA y ⟨hy.1.le, hy.2⟩

lemma moment_join {c : ℝ} (w t : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : ContinuousOn A (Icc a c)) :
    moment w t A a b + moment w t A b c = moment w t A a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (wave_int w t ha hab (hA.mono (Icc_subset_Icc_right hbc)))
    (wave_int w t (ha.trans_le hab) hbc (hA.mono (Icc_subset_Icc_left hab)))

lemma deriv_boundary (hy : 0 < y) (hne : w * y - t ≠ 0) (hA : HasDerivAt A (D y) y) :
    HasDerivAt (wave w t (fun z => A z * invSlope w t z))
      (wave w t (step w t A D) y + Complex.I * wave w t A y) y := by
  have hid : (invSlope w t y : ℂ) * ((w - t / y : ℝ) : ℂ) = 1 := by
    norm_cast
    rw [invSlope, show w - t / y = (w * y - t) / y by field_simp, div_mul_div_cancel₀ hne,
      div_self hy.ne']
  refine ((hA.mul (deriv_invSlope hne)).ofReal_comp.mul (deriv_osc w t hy)).congr_deriv ?_
  simp only [wave, step, Pi.mul_apply, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination Complex.I * (A y : ℂ) * osc w t y * hid

lemma ibp (ha : 0 < a) (hab : a ≤ b) (hne : ∀ y ∈ Icc a b, w * y - t ≠ 0)
    (hA : ∀ y ∈ Icc a b, HasDerivAt A (D y) y) (hD : ContinuousOn D (Icc a b)) :
    ‖moment w t A a b‖ ≤ |A b| * |invSlope w t b| + |A a| * |invSlope w t a| +
      ‖moment w t (step w t A D) a b‖ := by
  have hAc : ContinuousOn A (Icc a b) := fun y hy => (hA y hy).continuousAt.continuousWithinAt
  have hi := wave_int w t ha hab (step_cont hne hAc hD)
  have hj := (wave_int w t ha hab hAc).const_mul Complex.I
  let v := wave w t (fun z => A z * invSlope w t z)
  have heq : moment w t (step w t A D) a b + Complex.I * moment w t A a b = v b - v a := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi hj]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi.add hj)
    rw [uIcc_of_le hab]
    intro y hy
    exact deriv_boundary (ha.trans_le hy.1) (hne y hy) (hA y hy)
  calc
    _ = ‖v b - v a - moment w t (step w t A D) a b‖ := by
      rw [← heq, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖v b - v a‖ + ‖moment w t (step w t A D) a b‖ := norm_sub_le _ _
    _ ≤ ‖v b‖ + ‖v a‖ + ‖moment w t (step w t A D) a b‖ := add_le_add_left
      (norm_sub_le _ _) _
    _ = _ := by simp only [v, norm_wave, abs_mul]

lemma first_test {M L P : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (_hP : 0 ≤ P)
    (hne : ∀ y ∈ Icc a b, w * y - t ≠ 0)
    (hp : ∀ y ∈ Icc a b, |invSlope w t y| ≤ P)
    (hA : ∀ y ∈ Icc a b, HasDerivAt A (D y) y) (hD : ContinuousOn D (Icc a b))
    (hAb : ∀ y ∈ Icc a b, |A y| ≤ M) (hDb : ∀ y ∈ Icc a b, |D y| ≤ L) :
    ‖moment w t A a b‖ ≤ (4 * M + (b - a) * L) * P := by
  have hi : IntervalIntegrable (slopeD w t) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact slopeD_cont hne)
  have heq : ∫ y in a..b, slopeD w t y = invSlope w t b - invSlope w t a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
    rw [uIcc_of_le hab]
    exact fun y hy => deriv_invSlope (hne y hy)
  have hu : ‖moment w t (step w t A D) a b‖ ≤
      ∫ y in a..b, L * P - M * slopeD w t y := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab _
      (intervalIntegrable_const.sub (hi.const_mul M))
    filter_upwards with y hy
    have hy' : y ∈ Icc a b := ⟨hy.1.le, hy.2⟩
    have hs : slopeD w t y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)
    rw [norm_wave, step, sub_eq_add_neg, ← mul_neg, ← abs_of_nonpos hs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact hDb y hy'
    · exact hp y hy'
    · exact hAb y hy'
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul M),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, heq] at hu
  have ha' := left_mem_Icc.mpr hab
  have hb' := right_mem_Icc.mpr hab
  refine (ibp ha hab hne hA hD).trans ?_
  have h1 := mul_le_mul (hAb b hb') (hp b hb') (abs_nonneg _) hM
  have h2 := mul_le_mul (hAb a ha') (hp a ha') (abs_nonneg _) hM
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (hp a ha')).2 hM
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp (hp b hb')).1 hM
  linarith

end Osc

/- We keep the exact integral on the central interval. With T = q^100
   its radius is q⁻³² for freezing the weight. A second split at q⁻⁵⁰
   bounds the common integral on the natural stationary scale. -/
section Stationary

variable {a b t d q : ℝ} {A D : ℝ → ℝ}

def core (t d : ℝ) : ℂ := moment t t (fun _ => 1) (1 - d) (1 + d)

lemma far_slope (ht : 0 < t) (hd : 0 < d) (hy : 0 < a) (hb : a ≤ b)
    (hg : d ≤ |a - 1|) :
    t * a - t ≠ 0 ∧ |invSlope t t a| ≤ b / (t * d) := by
  have hl : t * d ≤ |t * a - t| := by
    rw [← mul_sub_one, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hg ht.le
  have hp := (mul_pos ht hd).trans_le hl
  refine ⟨abs_pos.mp hp, ?_⟩
  rw [invSlope, abs_div, abs_of_pos hy]
  exact div_le_div₀ (hy.le.trans hb) hb (mul_pos ht hd) hl

lemma far_bound {M L B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ B)
    (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg : ∀ y ∈ Icc a b, d ≤ |y - 1|)
    (hA : ∀ y ∈ Icc a b, HasDerivAt A (D y) y) (hD : ContinuousOn D (Icc a b))
    (hAb : ∀ y ∈ Icc a b, |A y| ≤ M) (hDb : ∀ y ∈ Icc a b, |D y| ≤ L) :
    ‖moment t t A a b‖ ≤ (4 * M + B * L) * (B / (t * d)) := by
  have hB := (ha.trans_le hab).trans_le hb
  have H := fun y (hy : y ∈ Icc a b) =>
    far_slope ht hd (ha.trans_le hy.1) (hy.2.trans hb) (hg y hy)
  refine (first_test ha hab ht hM hL (div_nonneg hB.le (mul_pos ht hd).le)
    (fun y hy => (H y hy).1) (fun y hy => (H y hy).2) hA hD hAb hDb).trans ?_
  have : b - a ≤ B := by linarith
  gcongr

lemma truncate {M L : ℝ} (ha : 0 < a) (hl : a ≤ 1 - d) (hr : 1 + d ≤ b)
    (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hA : ∀ y ∈ Icc a b, HasDerivAt A (D y) y) (hD : ContinuousOn D (Icc a b))
    (hAb : ∀ y ∈ Icc a b, |A y| ≤ M) (hDb : ∀ y ∈ Icc a b, |D y| ≤ L) :
    ‖moment t t A a b - moment t t A (1 - d) (1 + d)‖ ≤
      2 * ((4 * M + b * L) * (b / (t * d))) := by
  have hm : 1 - d ≤ 1 + d := by linarith
  have hs : Icc a (1 - d) ⊆ Icc a b := Icc_subset_Icc_right (hm.trans hr)
  have hu : Icc (1 + d) b ⊆ Icc a b := Icc_subset_Icc_left (hl.trans hm)
  have hAc : ContinuousOn A (Icc a b) := fun y hy => (hA y hy).continuousAt.continuousWithinAt
  have el := far_bound ha hl (hm.trans hr) ht hd hM hL
    (fun y hy => le_trans (by linarith [hy.2] : d ≤ -(y - 1)) (neg_le_abs _))
    (fun y hy => hA y (hs hy)) (hD.mono hs) (fun y hy => hAb y (hs hy))
    (fun y hy => hDb y (hs hy))
  have er := far_bound (ha.trans_le (hl.trans hm)) hr le_rfl ht hd hM hL
    (fun y hy => le_trans (by linarith [hy.1] : d ≤ y - 1) (le_abs_self _))
    (fun y hy => hA y (hu hy)) (hD.mono hu) (fun y hy => hAb y (hu hy))
    (fun y hy => hDb y (hu hy))
  rw [← moment_join t t ha (hl.trans hm) hr hAc,
    ← moment_join t t ha hl hm (hAc.mono (Icc_subset_Icc_right hr)), add_right_comm, add_sub_cancel_right,
    two_mul]
  exact (norm_add_le _ _).trans (add_le_add el er)

lemma freeze {L : ℝ} (ha : 0 < a) (hl : a ≤ 1 - d) (hr : 1 + d ≤ b)
    (hd : 0 < d) (hL : 0 ≤ L)
    (hA : ∀ y ∈ Icc a b, HasDerivAt A (D y) y)
    (hDb : ∀ y ∈ Icc a b, |D y| ≤ L) (t : ℝ) :
    ‖moment t t A (1 - d) (1 + d) - (A 1 : ℂ) * core t d‖ ≤ 2 * L * d^2 := by
  have hm : 1 - d ≤ 1 + d := by linarith
  have hs : Icc (1 - d) (1 + d) ⊆ Icc a b := Icc_subset_Icc hl hr
  have hc : ContinuousOn A (Icc a b) := fun y hy => (hA y hy).continuousAt.continuousWithinAt
  have h1 : (1 : ℝ) ∈ Icc a b := ⟨by linarith, by linarith⟩
  have he : moment t t A (1 - d) (1 + d) - (A 1 : ℂ) * core t d =
      moment t t (fun y => A y - A 1) (1 - d) (1 + d) := by
    have hi := wave_int t t (ha.trans_le hl) hm (hc.mono hs)
    have hj := (wave_int t t (ha.trans_le hl) hm
      (continuousOn_const (c := (1 : ℝ)))).const_mul (A 1 : ℂ)
    unfold core moment
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi hj]
    apply intervalIntegral.integral_congr
    intro y _
    simp [wave, sub_mul]
  rw [he]
  have hB : ∀ y ∈ Icc (1 - d) (1 + d), |A y - A 1| ≤ L * d := by
    intro y hy
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hA z hz).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hDb z hz) h1 (hs hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) hL)
  refine (moment_bound (A := fun y => A y - A 1) t t hm hB).trans ?_
  exact le_of_eq (by ring)

lemma q_small (hq : 100 ≤ q) {j : ℕ} (hj : 1 ≤ j) : 1 / q^j ≤ 1 / 2 := by
  have h1 : 1 ≤ q := by linarith
  have h2 : 2 ≤ q^j := le_trans (by linarith : (2:ℝ) ≤ q)
    (le_self_pow₀ h1 (by omega : j ≠ 0))
  exact one_div_le_one_div_of_le (by norm_num) h2

set_option maxHeartbeats 1200000 in
lemma core_bound (hq : 100 ≤ q) (ht : q^100 ≤ t) :
    ‖core t (1 / q^32)‖ ≤ 18 / q^50 := by
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hq1 : 1 ≤ q := by linarith
  have h32 := q_small hq (by decide : 1 ≤ 32)
  have hd : 1 / q^50 ≤ 1 / q^32 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq1 (by decide))
  have hp : 0 < 1 / q^50 := by positivity
  have h := truncate (a := 1 - 1 / q^32) (b := 1 + 1 / q^32)
    (A := fun _ => 1) (D := fun _ => 0) (M := 1) (L := 0)
    (by linarith) (by linarith) (by linarith) ht0 hp zero_le_one le_rfl
    (fun y _ => hasDerivAt_const y 1) continuousOn_const
    (fun _ _ => le_of_eq (abs_one)) (fun _ _ => le_of_eq abs_zero)
  have hc := moment_bound (A := fun _ => 1) (a := 1 - 1 / q^50) (b := 1 + 1 / q^50)
    (M := 1) t t (by linarith) (fun _ _ => le_of_eq abs_one)
  have hi : (1 + 1 / q^32) / (t * (1 / q^50)) ≤ 2 / q^50 := by
    have hden : q^50 ≤ t * (1 / q^50) := by
      calc
        _ = q^100 * (1 / q^50) := by field_simp
        _ ≤ _ := by gcongr
    exact div_le_div₀ (by norm_num) (by linarith) (by positivity) hden
  unfold core
  simp only [mul_zero, add_zero, mul_one, one_mul] at h hc
  refine (norm_le_norm_sub_add _
    (moment t t (fun _ => 1) (1 - 1 / q^50) (1 + 1 / q^50))).trans ((add_le_add h hc).trans ?_)
  rw [show 2 / q^50 = 2 * (1 / q^50) by ring] at hi
  rw [show 18 / q^50 = 18 * (1 / q^50) by ring]
  linarith only [hi]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma stationary (hq : 100 ≤ q) (ht : q^100 ≤ t)
    (hA : ∀ y ∈ Icc (1 / q) (q^3), HasDerivAt A (D y) y)
    (hD : ContinuousOn D (Icc (1 / q) (q^3)))
    (hAb : ∀ y ∈ Icc (1 / q) (q^3), |A y| ≤ q^4)
    (hDb : ∀ y ∈ Icc (1 / q) (q^3), |D y| ≤ q^4) :
    ‖moment t t A (1 / q) (q^3) - (A 1 : ℂ) * core t (1 / q^32)‖ ≤ 1 / q^57 := by
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hq1 : 1 ≤ q := by linarith
  have h32 := q_small hq (by decide : 1 ≤ 32)
  have hd : 0 < 1 / q^32 := by positivity
  have hl : 1 / q ≤ 1 - 1 / q^32 := by
    have h := q_small hq (by decide : 1 ≤ 1)
    rw [pow_one] at h
    linarith
  have hr : 1 + 1 / q^32 ≤ q^3 := by linarith [le_self_pow₀ hq1 (by decide : 3 ≠ 0)]
  have hx := truncate (M := q^4) (L := q^4) (by positivity) hl hr ht0 hd (by positivity) (by positivity) hA hD hAb hDb
  have hy := freeze (L := q^4) (by positivity) hl hr hd (by positivity) hA hDb t
  refine (norm_sub_le_norm_sub_add_norm_sub _ (moment t t A (1 - 1/q^32) (1 + 1/q^32)) _).trans
    ((add_le_add hx hy).trans ?_)
  have hmax : 4 * q^4 + q^3 * q^4 ≤ 5 * q^7 := by
    linarith [pow_le_pow_right₀ hq1 (by decide : 4 ≤ 7)]
  calc
    _ ≤ 2 * (5 * q^7 * (q^3 / (q^100 * (1 / q^32)))) + 2 * q^4 * (1 / q^32)^2 := by
      have hh := mul_le_mul_of_nonneg_right ht hd.le
      have hdv := div_le_div₀ (by positivity : 0 ≤ q^3) le_rfl
        (mul_pos (pow_pos hq0 100) hd) hh
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul hmax hdv (by positivity) (by positivity)) (by norm_num)) _
    _ = 10 / q^58 + 2 / q^60 := by field_simp; ring
    _ ≤ 10 / q^58 + 2 / q^58 := add_le_add_right
      (div_le_div₀ (by norm_num) le_rfl (by positivity)
        (pow_le_pow_right₀ hq1 (by decide : 58 ≤ 60))) _
    _ = 12 / q^58 := by ring
    _ ≤ q / q^58 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

end Stationary

/- Differentiation preserves the form V(c − d log y) y^(-p), up to
   increasing p and replacing V by a combination of V and its derivative. -/
section Weight

variable {V U W : ℝ → ℝ} {c d p q y : ℝ}

structure Bounds (W : ℝ → ℝ) (q : ℝ) : Prop where
  smooth : ContDiff ℝ 2 W
  val : ∀ z, |W z| ≤ q
  first : ∀ z, |deriv W z| ≤ q
  second : ∀ z, |deriv (deriv W) z| ≤ q

lemma eventually_bounded (hV : Continuous V) (hs : HasCompactSupport V) :
    ∀ᶠ q : ℝ in atTop, ∀ z, |V z| ≤ q := by
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuous hV
  filter_upwards [eventually_ge_atTop C] with q hq z
  simpa only [Real.norm_eq_abs] using (hc z).trans hq

lemma eventually_bounds (hW : ContDiff ℝ 2 W) (hs : HasCompactSupport W) :
    ∀ᶠ q : ℝ in atTop, Bounds W q := by
  have hd : ContDiff ℝ 1 (deriv W) := hW.deriv'
  filter_upwards [eventually_bounded hW.continuous hs, eventually_bounded hd.continuous hs.deriv,
    eventually_bounded hd.continuous_deriv_one hs.deriv.deriv] with q h1 h2 h3
  exact ⟨hW, h1, h2, h3⟩

def profile (c d p : ℝ) (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  V (c - d * Real.log y) * y ^ (-p)

def mix (d p : ℝ) (V U : ℝ → ℝ) (z : ℝ) : ℝ :=
  -d * U z - p * V z

def amp (c d : ℝ) (W : ℝ → ℝ) := profile c d (1/2) W

def ampD (c d : ℝ) (W : ℝ → ℝ) :=
  profile c d (1/2 + 1) (mix d (1/2) W (deriv W))

def ampDD (c d : ℝ) (W : ℝ → ℝ) :=
  profile c d (1/2 + 1 + 1)
    (mix d (1/2 + 1) (mix d (1/2) W (deriv W)) (mix d (1/2) (deriv W) (deriv (deriv W))))

lemma amp_eq (hy : 0 < y) (c d : ℝ) (W : ℝ → ℝ) :
    amp c d W y = W (c - d * Real.log y) / Real.sqrt y := by
  rw [amp, profile, Real.rpow_neg hy.le, Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv]

lemma amp_one (c d : ℝ) (W : ℝ → ℝ) : amp c d W 1 = W c := by
  simp [amp, profile]

lemma deriv_profile (c d p : ℝ) (hy : 0 < y) (hV : ∀ z, HasDerivAt V (U z) z) :
    HasDerivAt (profile c d p V) (profile c d (p + 1) (mix d p V U) y) y := by
  have hz : HasDerivAt (fun z => c - d * Real.log z) (-(d * y⁻¹)) y :=
    ((Real.hasDerivAt_log hy.ne').const_mul d).const_sub c
  refine (((hV _).comp y hz).mul
    (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hy.ne'))).congr_deriv ?_
  simp only [profile, mix, Function.comp_apply]
  rw [show -(p + 1) = -p - 1 by ring, Real.rpow_sub hy, Real.rpow_one]
  ring

lemma deriv_amp (hW : ContDiff ℝ 2 W) (c d : ℝ) (hy : 0 < y) :
    HasDerivAt (amp c d W) (ampD c d W y) y :=
  deriv_profile c d (1/2) hy (fun z => (hW.differentiable (by norm_num) z).hasDerivAt)

lemma deriv_ampD (hW : ContDiff ℝ 2 W) (c d : ℝ) (hy : 0 < y) :
    HasDerivAt (ampD c d W) (ampDD c d W y) y := by
  refine deriv_profile c d (1/2+1) hy ?_
  intro z
  exact ((hW.differentiable_deriv_two z).hasDerivAt.const_mul (-d)).sub
    ((hW.differentiable (by norm_num) z).hasDerivAt.const_mul (1/2))

lemma ampDD_cont (hW : ContDiff ℝ 2 W) (c d : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (ampDD c d W) (Icc a b) := by
  have h1 : ContDiff ℝ 1 (deriv W) := hW.deriv'
  have hw := hW.continuous
  have hd := h1.continuous
  have he := h1.continuous_deriv_one
  intro z hz
  have hz' := ha.trans_le hz.1
  apply ContinuousAt.continuousWithinAt
  unfold ampDD profile mix
  fun_prop (disch := positivity)

lemma profile_bound {M : ℝ} {j : ℕ} (hq : 1 ≤ q) (hy : 1 / q ≤ y)
    (hp : 0 ≤ p) (hj : p ≤ (j : ℝ)) (hV : ∀ z, |V z| ≤ M) (c d : ℝ) :
    |profile c d p V y| ≤ M * q^j := by
  have hq0 : 0 < q := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hi : y⁻¹ ≤ q := by
    rw [one_div] at hy
    exact inv_le_of_inv_le₀ hq0 hy
  have he : y ^ (-p) ≤ q^j := by
    rw [Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) hi hp).trans
      (Real.rpow_le_rpow_of_exponent_le hq hj)
  rw [profile, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 (-p))]
  exact mul_le_mul (hV _) he (by positivity) ((abs_nonneg _).trans (hV 0))

lemma mix_bound {M : ℝ} (hd : |d| ≤ 1) (hp : |p| ≤ 2)
    (hV : ∀ z, |V z| ≤ M) (hU : ∀ z, |U z| ≤ M) (z : ℝ) :
    |mix d p V U z| ≤ 3 * M := by
  rw [mix]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  have h1 := mul_le_mul hd (hU z) (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul hp (hV z) (abs_nonneg _) (by norm_num)
  linarith

lemma amp_bounds (hW : Bounds W q) (hq : 100 ≤ q) (hd : |d| ≤ 1)
    (hy : 1 / q ≤ y) (c : ℝ) :
    |amp c d W y| ≤ q^4 ∧ |ampD c d W y| ≤ q^4 ∧ |ampDD c d W y| ≤ q^5 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hb := mix_bound hd (by norm_num : |(1:ℝ)/2| ≤ 2) hW.val hW.first
  have hb' := mix_bound hd (by norm_num : |(1:ℝ)/2| ≤ 2) hW.first hW.second
  have hc := mix_bound hd (by norm_num : |(1:ℝ)/2 + 1| ≤ 2) hb hb'
  refine ⟨?_, ?_, ?_⟩
  · refine (profile_bound (p := 1/2) (j := 1) hq1 hy (by norm_num) (by norm_num)
      hW.val c d).trans ?_
    linarith [pow_le_pow_right₀ hq1 (by decide : 2 ≤ 4)]
  · refine (profile_bound (p := 1/2+1) (j := 2) hq1 hy (by norm_num) (by norm_num)
      hb c d).trans ?_
    linarith [mul_le_mul_of_nonneg_right (by linarith : 3 ≤ q) (by positivity : 0 ≤ q^3)]
  · refine (profile_bound (p := 1/2+1+1) (j := 3) hq1 hy (by norm_num) (by norm_num)
      hc c d).trans ?_
    linarith [mul_le_mul_of_nonneg_right (by linarith : 9 ≤ q) (by positivity : 0 ≤ q^4)]

end Weight

/- For frequencies outside the short sum we integrate by parts twice.
   Only the original weight needs to vanish at the endpoints. -/
section Tail

def stepD (w t : ℝ) (A D E : ℝ → ℝ) (y : ℝ) : ℝ :=
  (E y * invSlope w t y + D y * slopeD w t y) +
  (D y * slopeD w t y + A y * slopeDD w t y)

variable {A D E : ℝ → ℝ} {w t y q M P a b k T : ℝ}

lemma deriv_step (hne : w * y - t ≠ 0) (hA : HasDerivAt A (D y) y)
    (hD : HasDerivAt D (E y) y) :
    HasDerivAt (step w t A D) (stepD w t A D E y) y :=
  (hD.mul (deriv_invSlope hne)).add (hA.mul (deriv_slopeD hne))

lemma stepD_cont (hne : ∀ y ∈ Icc a b, w * y - t ≠ 0)
    (hA : ContinuousOn A (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hE : ContinuousOn E (Icc a b)) :
    ContinuousOn (stepD w t A D E) (Icc a b) := by
  have hc : ContinuousOn (slopeDD w t) (Icc a b) := by
    have hd : Continuous (fun z : ℝ => (w * z - t)^3) := by fun_prop
    exact (continuousOn_const (c := 2 * w * t)).div hd.continuousOn
      (fun z hz => pow_ne_zero 3 (hne z hz))
  exact ((hE.mul (invSlope_cont hne)).add (hD.mul (slopeD_cont hne))).add
    ((hD.mul (slopeD_cont hne)).add (hA.mul hc))

lemma step_bound (hM : 0 ≤ M) (hA : |A y| ≤ M) (hD : |D y| ≤ M)
    (hp : |invSlope w t y| ≤ P) (hp' : |slopeD w t y| ≤ P) :
    |step w t A D y| ≤ 2 * M * P := by
  unfold step
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_assoc, two_mul]
  exact add_le_add (mul_le_mul hD hp (abs_nonneg _) hM) (mul_le_mul hA hp' (abs_nonneg _) hM)

set_option maxHeartbeats 1200000 in
lemma twice (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hne : ∀ y ∈ Icc a b, w * y - t ≠ 0)
    (hp : ∀ y ∈ Icc a b, |invSlope w t y| ≤ P)
    (hp' : ∀ y ∈ Icc a b, |slopeD w t y| ≤ P)
    (hp'' : ∀ y ∈ Icc a b, |slopeDD w t y| ≤ P)
    (hA : ∀ y ∈ Icc a b, HasDerivAt A (D y) y)
    (hD : ∀ y ∈ Icc a b, HasDerivAt D (E y) y) (hE : ContinuousOn E (Icc a b))
    (hAb : ∀ y ∈ Icc a b, |A y| ≤ M) (hDb : ∀ y ∈ Icc a b, |D y| ≤ M)
    (hEb : ∀ y ∈ Icc a b, |E y| ≤ M) (ha0 : A a = 0) (hb0 : A b = 0) :
    ‖moment w t A a b‖ ≤ 10 * M * P^2 := by
  have hAc : ContinuousOn A (Icc a b) := fun y hy => (hA y hy).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc a b) := fun y hy => (hD y hy).continuousAt.continuousWithinAt
  have hs := fun y (hy : y ∈ Icc a b) =>
    step_bound hM (hAb y hy) (hDb y hy) (hp y hy) (hp' y hy)
  have hu : ∀ y ∈ Icc a b, |stepD w t A D E y| ≤ 4 * M * P := by
    intro y hy
    unfold stepD
    refine (abs_add_le _ _).trans ?_
    rw [show 4 * M * P = 2 * M * P + 2 * M * P by ring]
    refine add_le_add (step_bound hM (hDb y hy) (hEb y hy) (hp y hy) (hp' y hy)) ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_assoc, two_mul]
    exact add_le_add (mul_le_mul (hDb y hy) (hp' y hy) (abs_nonneg _) hM)
      (mul_le_mul (hAb y hy) (hp'' y hy) (abs_nonneg _) hM)
  have hv : ∀ y ∈ Icc a b,
      |step w t (step w t A D) (stepD w t A D E) y| ≤ 6 * M * P^2 := by
    intro y hy
    rw [step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hi := mul_le_mul (hu y hy) (hp y hy) (abs_nonneg _) (by positivity)
    have hj := mul_le_mul (hs y hy) (hp' y hy) (abs_nonneg _) (by positivity)
    linarith
  have h1 := ibp ha hab hne hA hDc
  rw [ha0, hb0, abs_zero, zero_mul, zero_mul, zero_add, zero_add] at h1
  have h2 := ibp ha hab hne (fun y hy => deriv_step (hne y hy) (hA y hy) (hD y hy))
    (stepD_cont hne hAc hDc hE)
  have h3 := moment_bound (A := step w t (step w t A D) (stepD w t A D E)) w t hab hv
  have h4 := mul_le_mul (hs a (left_mem_Icc.mpr hab)) (hp a (left_mem_Icc.mpr hab))
    (abs_nonneg _) (by positivity)
  have h5 := mul_le_mul (hs b (right_mem_Icc.mpr hab)) (hp b (right_mem_Icc.mpr hab))
    (abs_nonneg _) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left (by linarith : b - a ≤ 1)
    (by positivity : 0 ≤ 6 * M * P^2)
  linarith

set_option maxHeartbeats 1200000 in
lemma gap (hq : 100 ≤ q) (hT : 0 < T) (ht : T ≤ t) (ht' : t ≤ 2 * T)
    (hk : k ≤ 0 ∨ q^2 < k) (hy : 1 / q ≤ y) :
    T * (1 + |k|) / q ≤ |2 * Real.pi * k * T * y - t| := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have h0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hm : 1 ≤ y * q := (div_le_iff₀ hq0).mp hy
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rcases hk with hk | hk
  · rw [abs_of_nonpos hk]
    refine le_trans ?_ (neg_le_abs _)
    rw [div_le_iff₀ hq0]
    have h1 := mul_le_mul ht hq1 (by norm_num) (by linarith : 0 ≤ t)
    have h2 := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le hp hm) (mul_nonneg (neg_nonneg.mpr hk) hT.le)
    linarith
  · rw [abs_of_pos (lt_trans (by positivity : 0 < q^2) hk)]
    refine le_trans ?_ (le_abs_self _)
    rw [div_le_iff₀ hq0]
    have hkk : 1 + k + 2 * q ≤ 6 * k := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hkk hT.le
    have h2 := mul_le_mul_of_nonneg_right ht' hq0.le
    have hk0 : 0 < k := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith [Real.pi_gt_three] : 6 ≤ 2 * Real.pi) hm
        zero_le_one (by positivity))
      (by positivity : 0 ≤ k * T)
    linarith

set_option maxHeartbeats 1200000 in
lemma slope_bounds (hq : 100 ≤ q) (hT : 0 < T)
    (ht : 0 < t) (ht' : t ≤ 2 * T) (hy : 0 < y) (hy' : y ≤ 1)
    (hw : |w| ≤ 8 * T * (1 + |k|))
    (hg : T * (1 + |k|) / q ≤ |w * y - t|) :
    w * y - t ≠ 0 ∧ |invSlope w t y| ≤ q^4 / (T * (1 + |k|)) ∧
    |slopeD w t y| ≤ q^4 / (T * (1 + |k|)) ∧
    |slopeDD w t y| ≤ q^4 / (T * (1 + |k|)) := by
  let R := T * (1 + |k|)
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hR : 0 < R := by unfold R; positivity
  have htr : t ≤ 2 * R := by unfold R; nlinarith [mul_nonneg hT.le (abs_nonneg k)]
  have hqr : 0 < R / q := by positivity
  refine ⟨abs_pos.mp (hqr.trans_le hg), ?_, ?_, ?_⟩
  · rw [invSlope, abs_div, abs_of_pos hy]
    refine (div_le_div₀ zero_le_one hy' hqr hg).trans ?_
    change 1 / (R / q) ≤ q^4 / R
    rw [one_div, inv_div]
    exact div_le_div_of_nonneg_right (le_self_pow₀ hq1 (by decide)) hR.le
  · rw [slopeD, abs_div, abs_neg, abs_of_pos ht, abs_pow]
    refine (div_le_div₀ (by positivity) htr (sq_pos_of_pos hqr)
      (pow_le_pow_left₀ hqr.le hg 2)).trans ?_
    change 2 * R / (R / q)^2 ≤ q^4 / R
    calc
      _ = 2 * q^2 / R := by field_simp
      _ ≤ _ := by
        have h : 2 ≤ q^2 := by linarith [le_self_pow₀ hq1 (by decide : 2 ≠ 0)]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_right h (sq_nonneg q)]) hR.le
  · rw [slopeDD, abs_div, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_pow]
    have hn : 2 * |w| * t ≤ 2 * (8 * R) * (2 * R) := by
      have hw' : |w| ≤ 8 * R := by unfold R; linarith
      gcongr
    refine (div_le_div₀ (by positivity) hn (pow_pos hqr 3)
      (pow_le_pow_left₀ hqr.le hg 3)).trans ?_
    change 2 * (8 * R) * (2 * R) / (R / q)^3 ≤ q^4 / R
    calc
      _ = 32 * q^3 / R := by field_simp; ring
      _ ≤ _ := by
        have h32 : 32 ≤ q := by linarith
        apply div_le_div_of_nonneg_right _ hR.le
        linarith [mul_le_mul_of_nonneg_right h32 (by positivity : 0 ≤ q^3)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma nonstationary (hq : 100 ≤ q) (he : q^100 = T)
    (ht : T ≤ t) (ht' : t ≤ 2 * T) (hk : k ≤ 0 ∨ q^2 < k)
    (hA : ∀ y ∈ Icc (1/q) 1, HasDerivAt A (D y) y)
    (hD : ∀ y ∈ Icc (1/q) 1, HasDerivAt D (E y) y)
    (hE : ContinuousOn E (Icc (1/q) 1))
    (hAb : ∀ y ∈ Icc (1/q) 1, |A y| ≤ q^5)
    (hDb : ∀ y ∈ Icc (1/q) 1, |D y| ≤ q^5)
    (hEb : ∀ y ∈ Icc (1/q) 1, |E y| ≤ q^5)
    (ha0 : A (1 / q) = 0) (hb0 : A 1 = 0) :
    ‖moment (2 * Real.pi * k * T) t A (1/q) 1‖ ≤ 1 / q^57 / (1 + |k|)^2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hT : 0 < T := lt_of_lt_of_eq (pow_pos hq0 100) he
  have ha : 0 < 1 / q := by positivity
  have hab : 1 / q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
  have hw : |2 * Real.pi * k * T| ≤ 8 * T * (1 + |k|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hT, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * 4 * (1 + |k|) * T := by gcongr <;> linarith [Real.pi_lt_four]
      _ = _ := by ring
  have H := fun y (hy : y ∈ Icc (1/q) 1) =>
    slope_bounds hq hT (hT.trans_le ht) ht' (ha.trans_le hy.1) hy.2 hw (gap hq hT ht ht' hk hy.1)
  refine (twice ha hab le_rfl (M := q^5) (P := q^4 / (T * (1 + |k|)))
    (by positivity) (by positivity) (fun y hy => (H y hy).1)
    (fun y hy => (H y hy).2.1) (fun y hy => (H y hy).2.2.1)
    (fun y hy => (H y hy).2.2.2) hA hD hE hAb hDb hEb ha0 hb0).trans ?_
  rw [← he]
  calc
    _ = 10 / q^187 / (1 + |k|)^2 := by field_simp
    _ ≤ q / q^187 / (1 + |k|)^2 :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)
    _ = 1 / q^186 / (1 + |k|)^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hq1 (by decide : 57 ≤ 186))) (sq_nonneg _)

end Tail

end Annulus.Dual
