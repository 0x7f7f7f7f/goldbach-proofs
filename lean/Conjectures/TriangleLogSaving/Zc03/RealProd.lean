import Conjectures.TriangleLogSaving.Zc03.Defs

/- Real product estimates using the exponential weight convention of ZE01 by allezgavin. -/
noncomputable section
open Real Filter
namespace ZC

private lemma tanhPositive {t : ℝ} (ht : 0 < t) : 0 < tanh t := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr ht) (cosh_pos _)

private lemma sinhUpper (u : ℝ) : sinh u ≤ u * exp u := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-2*u)) (exp_pos u).le
  rw [← exp_add, show -2*u + u = -u by ring] at h
  rw [sinh_eq]
  linarith

private lemma tanhGrowth {b t : ℝ} (hb : 1 ≤ b) (ht : 0 < t) :
    tanh (b*t) ≤ tanh t * exp (2*(b-1)*exp (-t)) := by
  have hc : exp (b*t) / 2 ≤ cosh (b*t) := by
    rw [cosh_eq]
    linarith [exp_pos (-(b*t))]
  have hp : 0 ≤ 2*(b-1)*exp (-t) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb)) (exp_pos _).le
  have h : sinh (b*t-t) ≤ 2*(b-1)*exp (-t)*(cosh (b*t)*sinh t) := by
    calc
      _ ≤ (b*t-t)*exp (b*t-t) := sinhUpper _
      _ = 2*(b-1)*exp (-t)*(exp (b*t)/2*t) := by
        rw [sub_eq_add_neg (b*t), exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hc (self_le_sinh_iff.mpr ht.le) ht.le (cosh_pos _).le) hp
  rw [sinh_sub] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (tanhPositive ht).le)
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_mul_eq_mul_div,
    div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
  linarith only [h]

private lemma argBounds {b r u : ℝ} (hb : 1 ≤ b) (h2 : b ≤ 2)
    (hu : 0 < |u|) (hr : |u| ≤ r) :
    0 < π*r/(4*b) ∧ exp (-(π*r/(4*b))) ≤ weight u := by
  have hp : 0 < b := by linarith
  have hrp : 0 < r := hu.trans_le hr
  refine ⟨by positivity, exp_le_exp.mpr ?_⟩
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num : (0:ℝ) < 10) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hu.le, mul_le_mul_of_nonneg_right pi_gt_three.le hrp.le]

private lemma argGrowth {b r u : ℝ} (hb : 1 ≤ b) (h2 : b ≤ 2)
    (hu : 0 < |u|) (hr : |u| ≤ r) :
    tanh (π*r/4) ≤ tanh (π*r/(4*b)) * exp (2*(b-1)*weight u) := by
  obtain ⟨ht, he⟩ := argBounds hb h2 hu hr
  have hp : 0 < b := by linarith
  have ht' := tanhGrowth hb ht
  rw [show b*(π*r/(4*b)) = π*r/4 by field_simp] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (sub_nonneg.mpr hb))))
      (tanhPositive ht).le)

private lemma distances {g : ℝ} (hg : hit g) (y : Roots g) :
    0 < |g-y.val| ∧ |g-y.val| ≤ g+y.val := by
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr y.property.2.symm),
    abs_sub_le_iff.mpr ⟨by linarith [y.property.1.1], by linarith [hg.1]⟩⟩

theorem ratio : ∃ K : ℝ, 0 < K ∧ ∀ {b g : ℝ}, 1 ≤ b → b ≤ 2 → hit g →
    ∀ y : Roots g, pair 1 g y.val ≤ pair b g y.val * Real.exp (K*(b-1)*((mu y.val:ℝ)*weight (g-y.val))) := by
  refine ⟨4, by norm_num, ?_⟩
  intro b g hb h2 hg y
  obtain ⟨hu, hr⟩ := distances hg y
  have h₁ := argGrowth hb h2 hu le_rfl
  have h₂ := argGrowth hb h2 hu hr
  have ha := tanhPositive (argBounds hb h2 hu le_rfl).1
  have hy : 0 < g+y.val := hu.trans_le hr
  have hc : 0 < tanh (π*(g+y.val)/4) := tanhPositive (by positivity)
  have hd : 0 < tanh (π*|g-y.val|/4) := tanhPositive (by positivity)
  have h := pow_le_pow_left₀ (mul_pos hd hc).le
    (mul_le_mul h₁ h₂ hc.le (mul_pos ha (exp_pos _)).le) (mu y.val)
  unfold pair
  rw [mul_one]
  refine h.trans_eq ?_
  rw [mul_mul_mul_comm (tanh _) (exp _), ← exp_add, mul_pow, ← exp_nat_mul]
  ring_nf

private lemma defect (t : ℝ) : 1 - tanh t ≤ exp (-t) := by
  rw [tanh_eq_sinh_div_cosh, sub_le_comm, le_div_iff₀ (cosh_pos t)]
  have h : cosh t - sinh t = exp (-t) := by
    rw [cosh_eq, sinh_eq]
    ring
  linarith [mul_le_mul_of_nonneg_left (one_le_cosh t) (exp_pos (-t)).le]

private lemma twoFactors {s t w : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : exp (-s) ≤ w) (ht' : exp (-t) ≤ w) (n : ℕ) :
    0 < (tanh s * tanh t)^n ∧ (tanh s * tanh t)^n ≤ 1 ∧
      1 - (tanh s * tanh t)^n ≤ 2 * ((n : ℝ) * w) := by
  have hpos := mul_pos (tanhPositive hs) (tanhPositive ht)
  have hle : tanh s * tanh t ≤ 1 :=
    (mul_le_of_le_one_left (tanhPositive ht).le (tanh_lt_one s).le).trans (tanh_lt_one t).le
  refine ⟨pow_pos hpos _, pow_le_one₀ hpos.le hle, ?_⟩
  have h : 1 - tanh s * tanh t ≤ 2*w := by
    nlinarith [(defect s).trans hs', (defect t).trans ht',
      mul_nonneg (sub_nonneg.mpr (tanh_lt_one s).le) (sub_nonneg.mpr (tanh_lt_one t).le)]
  have hb := one_add_mul_le_pow (show -2 ≤ tanh s*tanh t-1 by linarith) n
  rw [add_sub_cancel] at hb
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

lemma pairBounds {b g : ℝ} (hb : 1 ≤ b) (h2 : b ≤ 2) (hg : hit g)
    (y : Roots g) : 0 < pair b g y.val ∧ pair b g y.val ≤ 1 ∧
      1 - pair b g y.val ≤ 2 * ((mu y.val : ℝ) * weight (g-y.val)) := by
  obtain ⟨hu, hr⟩ := distances hg y
  obtain ⟨ht, he⟩ := argBounds hb h2 hu le_rfl
  obtain ⟨ht', he'⟩ := argBounds hb h2 hu hr
  exact twoFactors ht ht' he he' _

theorem product_ok {b g : ℝ} (hb : 1 ≤ b) (h2 : b ≤ 2) (hg : hit g)
    (hs : Summable (fun y : Roots g => (mu y.val : ℝ) * weight (g-y.val))) :
    0 < full b g ∧ HasProd (fun y : Roots g => pair b g y.val) (full b g) := by
  have hp : ∀ y : Roots g, 0 < pair b g y.val := fun y => (pairBounds hb h2 hg y).1
  have hd : Summable (fun y : Roots g => 1 - pair b g y.val) := by
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) (hs.mul_left 2)
    · exact sub_nonneg.mpr (pairBounds hb h2 hg y).2.1
    · exact (pairBounds hb h2 hg y).2.2
  have hl : Summable (fun y : Roots g => log (pair b g y.val)) := by
    simpa only [neg_sub, add_sub_cancel] using (summable_log_one_add_of_summable hd.neg)
  refine ⟨?_, (multipliable_of_summable_log hp hl).hasProd⟩
  unfold full
  rw [← rexp_tsum_eq_tprod hp hl]
  exact exp_pos _

theorem barrier_ok {g : ℝ} (hg : hit g)
    (hs : Summable (fun y : Roots g => (mu y.val : ℝ) * weight (g-y.val))) :
    barrier g (full 1 g) := by
  classical
  have hp := pairBounds (b := 1) le_rfl (by norm_num) hg
  have ha : Antitone (fun E : Finset (Roots g) => ∏ y ∈ E, pair 1 g y.val) :=
    Finset.prod_anti_set_of_le_one₀ (fun y => (hp y).1.le) (fun y => (hp y).2.1)
  have hl := isGLB_of_tendsto_atTop ha
    (product_ok (b := 1) le_rfl (by norm_num) hg hs).2
  unfold barrier
  convert hl using 1
  ext v
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨E.subtype (fun y => hit y ∧ y ≠ g), ?_⟩
    simpa only [pair, mul_one] using (Finset.prod_subtype_of_mem (pair 1 g) hE)
  · rintro ⟨E, rfl⟩
    refine ⟨E.image Subtype.val, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact x.property
    · simpa only [pair, mul_one] using
        (Finset.prod_image (s := E) (f := pair 1 g) (g := Subtype.val)
          Subtype.val_injective.injOn).symm

end ZC
