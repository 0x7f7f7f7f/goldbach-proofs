import Conjectures.TriangleLogSaving.Zc02.Defs
import Conjectures.TriangleLogSaving.Zb01

/- Adapted from allezgavin's earlier ZC01 work (Codex, GPT-6.3 Astra). -/

/- Adapted from xiao-qiu-qiu's Zb01.Closure and Convex.Smoothing.
The same symmetric atoms now translate a bump with a prescribed plateau. -/
open MeasureTheory ZeroWindow ZeroWindow.Atoms
open scoped Real Classical
noncomputable section
namespace ZDensityWindow

variable {ι : Type} [Fintype ι]

private def flat (bump : ContDiffBump (0 : ℝ)) (a t : ι → ℝ) (x : ℝ) : ℝ :=
  (∑ i, a i * (bump (x - t i) + bump (x - -t i))) / 2

section
variable (bump : ContDiffBump (0 : ℝ)) {g : ℝ → ℂ}

private theorem weighted_integrable (hg : Continuous g) (u : ℝ) :
    Integrable (fun x ↦ g x * (bump (x - u) : ℂ)) := by
  have hb : Continuous bump := bump.continuous
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.intro (isCompact_closedBall u bump.rOut)
  intro x hx
  have hu : bump.rOut ≤ dist (x - u) 0 := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    rw [Real.dist_eq, sub_zero]
    exact (lt_of_not_ge hx).le
  simp only [bump.zero_of_le_dist hu, Complex.ofReal_zero, mul_zero]

private theorem shifted_integrable (hg : Continuous g) (u : ℝ) :
    Integrable (fun x ↦ g (x + u) * (bump x : ℂ)) := by
  have hc : Continuous (fun x ↦ g (x + u)) := hg.comp (continuous_id.add continuous_const)
  simpa only [sub_zero] using weighted_integrable bump hc 0

private theorem integral_shift (g : ℝ → ℂ) (u : ℝ) :
    (∫ x, g x * (bump (x - u) : ℂ)) = ∫ x, g (x + u) * (bump x : ℂ) := by
  rw [← integral_add_right_eq_self (fun x ↦ g x * (bump (x - u) : ℂ)) u]
  simp only [add_sub_cancel_right]

/- Move each translation from the bump onto the test function. The sum on
the right then vanishes at every integration point. -/
private theorem flat_integral {a t : ι → ℝ} (hg : Continuous g)
    (hz : ∀ x, sample a t g x = 0) :
    (∫ x, g x * (flat bump a t x : ℂ)) = 0 := by
  let before (i : ι) (x : ℝ) := (a i : ℂ) *
    (g x * (bump (x - t i) : ℂ) + g x * (bump (x - -t i) : ℂ))
  let after (i : ι) (x : ℝ) := (a i : ℂ) *
    (g (x + t i) * (bump x : ℂ) + g (x + -t i) * (bump x : ℂ))
  have hbefore (i : ι) (_ : i ∈ Finset.univ) : Integrable (before i) :=
    ((weighted_integrable bump hg (t i)).add (weighted_integrable bump hg (-t i))).const_mul _
  have hafter (i : ι) (_ : i ∈ Finset.univ) : Integrable (after i) :=
    ((shifted_integrable bump hg (t i)).add (shifted_integrable bump hg (-t i))).const_mul _
  have hmove (i : ι) : (∫ x, before i x) = ∫ x, after i x := by
    unfold before after
    rw [integral_const_mul, integral_const_mul,
      integral_add (weighted_integrable bump hg (t i)) (weighted_integrable bump hg (-t i)),
      integral_add (shifted_integrable bump hg (t i)) (shifted_integrable bump hg (-t i)),
      integral_shift, integral_shift]
  have hleft (x : ℝ) : g x * (flat bump a t x : ℂ) = (∑ i, before i x) / 2 := by
    rw [flat, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_add, mul_left_comm, mul_add]
  have hright (x : ℝ) : (∑ i, after i x) = 0 := by
    calc
      _ = sample a t g x * (bump x : ℂ) := by
        rw [sample, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        unfold after
        ring
      _ = 0 := by rw [hz, zero_mul]
  simp_rw [hleft]
  rw [integral_div, integral_finsetSum _ hbefore]
  simp_rw [hmove]
  rw [← integral_finsetSum _ hafter]
  simp only [hright, integral_zero, zero_div]

end

private theorem flat_good (R : ℝ) (hr : 0 < R) (a t : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (ht : ∀ i, |t i| ≤ R) :
    ∃ f : ℝ → ℝ, smooth f ∧ sym f ∧ box f (5*R) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x ≤ 1) ∧ (∀ x, |x| ≤ R → f x = 1) ∧
      ∀ g : ℝ → ℂ, Continuous g → (∀ x, sample a t g x = 0) →
        (∫ x, g x * (f x : ℂ)) = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨2*R, 4*R, by linarith, by linarith⟩
  have ht' (i : ι) : |-t i| ≤ R := by simpa using ht i
  have two : ∑ i, a i * (1+1) = 2 := by rw [← Finset.sum_mul, hs]; norm_num
  refine ⟨flat b a t, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => flat_integral b⟩
  · intro l
    have hb : ContDiff ℝ l b := b.contDiff
    have hshift (u : ℝ) : ContDiff ℝ l (fun x ↦ b (x - u)) :=
      hb.comp (contDiff_id.sub contDiff_const)
    unfold flat
    apply ContDiff.div_const
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((hshift (t i)).add (hshift (-t i)))
  · intro x
    have hpair (u : ℝ) : b (-x - u) + b (-x - -u) = b (x - u) + b (x - -u) := by
      rw [show -x - u = -(x - -u) by ring, show -x - -u = -(x - u) by ring,
        b.neg, b.neg, add_comm]
    simp only [flat, hpair]
  · intro x hx
    have hz (u : ℝ) (hu : |u| ≤ R) : b (x - u) = 0 := by
      apply b.zero_of_le_dist
      rw [Real.dist_eq, sub_zero]
      change 4*R ≤ |x - u|
      have h := abs_add_le (x - u) u
      rw [sub_add_cancel] at h
      linarith
    simp only [flat, hz _ (ht _), hz _ (ht' _), zero_add, mul_zero,
      Finset.sum_const_zero, zero_div]
  · intro x
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i)
      (add_nonneg b.nonneg b.nonneg)) (by norm_num)
  · intro x
    unfold flat
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
    exact le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add b.le_one b.le_one) (ha i)) two.le
  · intro x hx
    have hone (u : ℝ) (hu : |u| ≤ R) : b (x - u) = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change |x - u| ≤ 2 * R
      linarith [abs_sub x u]
    simp only [flat, hone _ (ht _), hone _ (ht' _), two]
    norm_num

theorem filler (hrh : RiemannHypothesis) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ R : ℝ, Real.log T + 8 ≤ R →
      ∃ f : ℝ → ℝ, smooth f ∧ sym f ∧ box f (5*R) ∧ (∀ x, 0 ≤ f x) ∧
        (∀ x, f x ≤ 1) ∧ (∀ x, |x| ≤ R → f x = 1) ∧
        ∀ y, hit y → y ≤ T → ∀ j : ℕ, j < mu y → J f y j = 0 := by
  obtain ⟨A, ha, htables⟩ := tables hrh
  obtain ⟨B, _, hB⟩ := exclude_positive
  obtain ⟨T₀, ht0, hw⟩ := large_threshold ha B
  refine ⟨T₀, ht0, fun T hT R hR => ?_⟩
  obtain ⟨hBT, hl⟩ := hw T hT
  obtain ⟨S, hd⟩ := htables T
  obtain ⟨n, p, b, q, hc⟩ := choose_grid hd hl
  obtain ⟨P, hcov, hmatch⟩ := matched_grid hd hl.tpos hc.npos hc.capacity
  have htest : ∀ c : Index S → ℝ, ∃ x : ℝ, |x| ≤ (Real.log T + 6)/2 ∧ test c x ≤ 0 := by
    intro c
    have ht := hl.tpos
    have hlog : 0 < Real.log T := by linarith [hl.log_ge]
    have hα : 0 < T/(π*Real.log T) := by positivity
    have hπ := div_pos Real.pi_pos ht
    obtain ⟨hu, hs, hi, hz, hui, huz⟩ := signal_data (b := b) hd hπ hα hcov c
    have hh := shift_bound hmatch (by positivity) hπ hα hc.qeq hc.width hc.bound_p
      hc.small hc.cost hu hi hz
    exact hB T b (test c) hBT ht hl.log_ge hc.bpos hc.inner hu hs hui huz hi hh
  obtain ⟨α, hα, a, t, hp, hs, ht, hz⟩ := Atoms.weights htest
  have hr : 0 < R := by linarith [hl.log_ge]
  have ht' (i : α) : |t i| ≤ R := by linarith [ht i, hl.log_ge]
  obtain ⟨f, hf, he, hb, hp', hu, ho, hi⟩ := flat_good R hr a t hp hs ht'
  refine ⟨f, hf, he, hb, hp', hu, ho, ?_⟩
  intro y hy hyT j hj
  have hyS := (hd.spec y).mpr ⟨hy, hyT⟩
  have hc' : Continuous (Atoms.mode y j) := by
    unfold Atoms.mode phase
    fun_prop
  exact hi _ hc' (Atoms.sample_zero (hz y hyS) hj)

end ZDensityWindow
