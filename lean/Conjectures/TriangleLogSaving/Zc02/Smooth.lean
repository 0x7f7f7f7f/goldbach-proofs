import Conjectures.TriangleLogSaving.Zc02.Defs

/- Adapted from allezgavin's earlier ZC01 work (Codex, GPT-6.3 Astra). -/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ZDensityWindow

private def bm : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

private def K (g x : ℝ) : ℂ := (bm.normed volume x : ℂ) * wave (-g) x

private lemma K_smooth (g : ℝ) (l : ℕ) : ContDiff ℝ l (K g) := by
  have h : ContDiff ℝ l (bm.normed volume) := bm.contDiff_normed (n := l)
  have w : ContDiff ℝ l (fun x : ℝ => wave (-g) x) := by
    unfold wave
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id))).cexp
  exact (Complex.ofRealCLM.contDiff.comp h).mul w

private lemma K_off (g x : ℝ) (hx : 1 < |x|) : K g x = 0 := by
  have h : bm.rOut ≤ dist x 0 := by rw [Real.dist_eq, sub_zero]; exact hx.le
  rw [K, bm.normed_def, bm.zero_of_le_dist h, zero_div, Complex.ofReal_zero, zero_mul]

private lemma K_bound (g x : ℝ) :
    ‖K g x‖ ≤ 1 / (∫ s : ℝ, bm s) := by
  rw [K, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bm.nonneg_normed x)]
  have hw : ‖wave (-g) x‖ = 1 := by simp [wave, Complex.norm_exp]
  rw [hw, mul_one, bm.normed_def]
  exact div_le_div_of_nonneg_right bm.le_one bm.integral_pos.le

private lemma wave_plus (y x t : ℝ) : wave y (x+t) = wave y x * wave y t := by
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

private lemma wave_cancel (g x : ℝ) : wave g x * K g x = (bm.normed volume x : ℂ) := by
  have h : wave g x * wave (-g) x = 1 := by
    rw [wave, wave, ← Complex.exp_add]
    simp
  rw [K, mul_left_comm, h, mul_one]

private lemma int_bounded {f : ℝ → ℂ} {R : ℝ} (hc : Continuous f)
    (hz : ∀ x : ℝ, R < |x| → f x = 0) : Integrable f := by
  apply hc.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => hz x ?_
  simpa [Metric.mem_closedBall, Real.dist_eq] using hx

private def mom (h : ℝ → ℂ) (y : ℝ) (j : ℕ) :=
  ∫ x : ℝ, (x:ℂ)^j * wave y x * h x

variable {ι : Type} [Fintype ι]

private def pack (a : ι → ℂ) (t : ι → ℝ) (g x : ℝ) := ∑ i, a i * K g (x - t i)

private lemma pack_smooth (a : ι → ℂ) (t : ι → ℝ) (g : ℝ) (l : ℕ) :
    ContDiff ℝ l (pack a t g) := by
  unfold pack
  exact ContDiff.sum fun i _ => contDiff_const.mul
    ((K_smooth g l).comp (contDiff_id.sub contDiff_const))

private lemma pack_off (a : ι → ℂ) (t : ι → ℝ) (g R : ℝ) (ht : ∀ i, |t i| ≤ R)
    (x : ℝ) (hx : R + 1 < |x|) : pack a t g x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : 1 < |x - t i| := by linarith [abs_sub_abs_le_abs_sub x (t i), ht i]
  rw [K_off _ _ h, mul_zero]

private lemma pack_bound (a : ι → ℂ) (t : ι → ℝ) (g M : ℝ) (ha : (∑ i, ‖a i‖) ≤ M)
    (x : ℝ) : ‖pack a t g x‖ ≤ M * (1 / (∫ s : ℝ, bm s)) := by
  have h : 0 < ∫ s : ℝ, bm s := bm.integral_pos
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (K_bound _ _) (norm_nonneg _)

private lemma wave_cont (y : ℝ) : Continuous (wave y) := by unfold wave; fun_prop

private lemma pack_shift (a : ι → ℂ) (t : ι → ℝ) (g y : ℝ) (j : ℕ) :
    mom (pack a t g) y j = ∫ x : ℝ,
      (∑ i, a i * ((t i : ℂ) + x)^j * wave y (t i)) * (wave y x * K g x) := by
  let F := fun (i : ι) (x : ℝ) => (x:ℂ)^j * wave y x * (a i * K g (x - t i))
  let G := fun (i : ι) (x : ℝ) => a i * ((t i : ℂ) + x)^j * wave y (t i) *
    (wave y x * K g x)
  have hc := (K_smooth g 0).continuous
  have hw := wave_cont y
  have hf (i : ι) : Integrable (F i) := by
    refine int_bounded (R := |t i| + 1) (by unfold F; fun_prop) ?_
    intro x hx
    have h : 1 < |x - t i| := by linarith [abs_sub_abs_le_abs_sub x (t i)]
    simp only [F, K_off _ _ h, mul_zero]
  have hg (i : ι) : Integrable (G i) := by
    refine int_bounded (R := 1) (by unfold G; fun_prop) ?_
    intro x hx
    simp only [G, K_off _ _ hx, mul_zero]
  unfold mom pack
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum (f := F) _ (fun i _ => hf i),
    integral_finsetSum (f := G) _ (fun i _ => hg i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add_right_eq_self (F i) (t i)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F, G, add_sub_cancel_right, wave_plus, Complex.ofReal_add]
  rw [add_comm (x:ℂ)]
  ring

private lemma pack_one (a : ι → ℂ) (t : ι → ℝ) (g : ℝ) (ha : jet a t g 0 = 1) :
    mom (pack a t g) g 0 = 1 := by
  rw [pack_shift]
  simp only [jet, pow_zero] at ha
  simp only [pow_zero, ha, one_mul, wave_cancel, integral_complex_ofReal, bm.integral_normed,
    Complex.ofReal_one]

private lemma pack_kill (a : ι → ℂ) (t : ι → ℝ) (g y : ℝ) (j : ℕ)
    (hv : ∀ k, k ≤ j → jet a t y k = 0) : mom (pack a t g) y j = 0 := by
  rw [pack_shift]
  have hz (x : ℝ) : (∑ i, a i * ((t i : ℂ) + x)^j * wave y (t i)) = 0 := by
    simp only [add_pow, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have h := hv k (by simpa using hk)
    calc
      _ = jet a t y k * ((x:ℂ)^(j-k) * j.choose k) := by
        rw [jet, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h, zero_mul]
  simp only [hz, zero_mul, integral_zero]

private lemma mom_int {h : ℝ → ℂ} {R : ℝ} (hc : Continuous h)
    (hz : ∀ x : ℝ, R < |x| → h x = 0) (y : ℝ) (j : ℕ) :
    Integrable (fun x : ℝ => (x:ℂ)^j * wave y x * h x) := by
  have hw := wave_cont y
  refine int_bounded (R := R) (by fun_prop) fun x hx => ?_
  rw [hz x hx, mul_zero]

private lemma mom_even {h : ℝ → ℂ} {R : ℝ} (hc : Continuous h)
    (hz : ∀ x : ℝ, R < |x| → h x = 0) (y : ℝ) (j : ℕ) :
    mom (fun x => h x + h (-x)) y j = mom h y j + (-1:ℂ)^j * mom h (-y) j := by
  have hr : ∀ x : ℝ, R < |x| → h (-x) = 0 := fun x hx => hz _ (by simpa using hx)
  unfold mom
  simp only [mul_add]
  rw [integral_add (mom_int hc hz y j) (mom_int (h := fun x => h (-x)) (hc.comp continuous_neg) hr y j)]
  congr 1
  rw [← integral_neg_eq_self, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have e : wave y (-x) = wave (-y) x := by simp [wave]
  rw [neg_neg, e, Complex.ofReal_neg, neg_pow]
  ring

private lemma mom_real {h : ℝ → ℂ} {R : ℝ} (hc : Continuous h)
    (hz : ∀ x : ℝ, R < |x| → h x = 0) (y : ℝ) (j : ℕ) :
    2 * J (fun x => (h x).re) y j = mom h y j + conj (mom h (-y) j) := by
  have hu : Integrable (fun x : ℝ => conj ((x:ℂ)^j * wave (-y) x * h x)) := by
    have hw := wave_cont (-y)
    refine int_bounded (R := R) (by fun_prop) fun x hx => ?_
    rw [hz x hx, mul_zero, map_zero]
  unfold mom J
  rw [← integral_const_mul, ← integral_conj,
    ← integral_add (mom_int hc hz y j) hu]
  apply integral_congr_ae
  filter_upwards with x
  have e : conj (wave (-y) x) = wave y x := by
    simp [wave, ← Complex.exp_conj]
  change 2 * ((x:ℂ)^j * wave y x * ((h x).re:ℂ)) = _
  rw [map_mul, map_mul, map_pow, Complex.conj_ofReal, e, ← mul_add, Complex.add_conj]
  push_cast
  ring

theorem synth : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g R M : ℝ) (m : ℝ → ℕ), 0 ≤ R → 0 ≤ M →
    Can g R M m → 0 < m (-g) → ∃ f : ℝ → ℝ, smooth f ∧ sym f ∧ box f (R+1) ∧
    (∀ x, |f x| ≤ C*M) ∧ J f g 0 = 1 ∧
    ∀ y : ℝ, ∀ j : ℕ, j < m y → j < m (-y) → J f y j = 0 := by
  let B : ℝ := 1 / (∫ s : ℝ, bm s)
  refine ⟨max 1 (2*B), le_max_left _ _, ?_⟩
  rintro g R M m _ hM ⟨ι, inst, a, t, ht, ha, hj, hv⟩ hg
  let h := pack a t g
  let u := fun x => h x + h (-x)
  have hc : Continuous h := (pack_smooth a t g 0).continuous
  have hz : ∀ x : ℝ, R + 1 < |x| → h x = 0 := pack_off a t g R ht
  have uc : Continuous u := hc.add (hc.comp continuous_neg)
  have uz : ∀ x : ℝ, R + 1 < |x| → u x = 0 := by
    intro x hx
    simp only [u, hz x hx, hz (-x) (by simpa using hx), add_zero]
  have ho : mom h g 0 = 1 := pack_one a t g hj
  have hk (y : ℝ) (j : ℕ) (hy : j < m y) : mom h y j = 0 :=
    pack_kill a t g y j fun k hkj => hv y k (lt_of_le_of_lt hkj hy)
  refine ⟨fun x => (u x).re, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    have hd : ContDiff ℝ l h := pack_smooth a t g l
    exact Complex.reCLM.contDiff.comp (hd.add (hd.comp contDiff_id.neg))
  · intro x
    simp [u, add_comm]
  · intro x hx
    simp only [uz x hx, Complex.zero_re]
  · intro x
    have hb (z : ℝ) : ‖h z‖ ≤ M*B := pack_bound a t g M ha z
    calc
      _ ≤ ‖h x + h (-x)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖h x‖ + ‖h (-x)‖ := norm_add_le _ _
      _ ≤ M*B + M*B := add_le_add (hb _) (hb _)
      _ = 2*B*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
  · apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
    rw [mom_real uc uz]
    unfold u
    rw [mom_even hc hz, mom_even hc hz, neg_neg, ho, hk _ _ hg]
    norm_num
  · intro y j hy hn
    apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
    rw [mom_real uc uz]
    unfold u
    rw [mom_even hc hz, mom_even hc hz, neg_neg, hk _ _ hy, hk _ _ hn]
    simp

end ZDensityWindow
