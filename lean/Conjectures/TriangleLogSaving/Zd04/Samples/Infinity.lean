import Conjectures.TriangleLogSaving.Zd04.Basic

/- Only the leading coefficient at infinity is used. -/
noncomputable section
open Filter Topology Complex
open scoped Real
namespace HalfLog.Samples

def high : Filter ℂ := comap Complex.im atTop

def phase (z : ℂ) : ℂ := Complex.exp (π * I * z)

theorem phase_ne (z : ℂ) : phase z ≠ 0 := Complex.exp_ne_zero _

theorem phase_zero : Tendsto phase high (𝓝 0) := by
  have h : Tendsto (Function.Periodic.qParam 2) high (𝓝 (0 : ℂ)) :=
    (Function.Periodic.qParam_tendsto (by norm_num : (0:ℝ)<2)).mono_right nhdsWithin_le_nhds
  refine h.congr fun z => ?_
  simp only [phase, Function.Periodic.qParam, Complex.ofReal_ofNat]
  congr 1
  ring

theorem im_large : ∀ᶠ z in high, 0 < z.im := by
  exact (eventually_gt_atTop 0).filter_mono tendsto_comap

private lemma normalized_theta_series :
    Tendsto (fun q : ℂ => ∑' j : ℕ, q ^ (j*(j+2))) (𝓝 0) (𝓝 1) := by
  have h : Tendsto (fun q : ℂ => ∑' j : ℕ, q ^ (j*(j+2))) (𝓝 0)
      (𝓝 (∑' j : ℕ, (0:ℂ) ^ (j*(j+2)))) := tendsto_tsum_of_dominated_convergence
    (f := fun q : ℂ => fun j : ℕ => q ^ (j*(j+2)))
    (g := fun j : ℕ => (0:ℂ) ^ (j*(j+2)))
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
    (fun j => (continuousAt_id.pow _).tendsto) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ)<1/2)] with q hq
      intro j
      rw [norm_pow]
      have hn : ‖q‖ ≤ 1/2 := le_of_lt (by simpa [Metric.mem_ball] using hq)
      exact (pow_le_pow_left₀ (norm_nonneg q) hn _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by nlinarith : j ≤ j*(j+2))))
  have h0 : (∑' j : ℕ, (0:ℂ) ^ (j*(j+2))) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      exact zero_pow (mul_ne_zero hj (by omega))
  rw [h0] at h
  exact h

theorem theta_lead : Tendsto (fun z => (jacobiTheta z - 1) / phase z) high (𝓝 2) := by
  have h := (normalized_theta_series.comp phase_zero).const_mul (2 : ℂ)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [im_large] with z hz
  dsimp only [Function.comp_apply]
  rw [jacobiTheta_eq_tsum_nat hz, add_sub_cancel_left, mul_div_assoc,
    ← tsum_div_const]
  congr 1
  refine tsum_congr fun j => ?_
  rw [phase, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem theta_limit : Tendsto jacobiTheta high (𝓝 1) := by
  have h := (theta_lead.mul phase_zero).add_const (1:ℂ)
  rw [mul_zero, zero_add] at h
  exact h.congr fun z => by rw [div_mul_cancel₀ _ (phase_ne z), sub_add_cancel]

private theorem eta_limit :
    Tendsto (fun z => ModularForm.eta z ^ 12 / phase z) high (𝓝 1) := by
  let prod (q : ℂ) := ∏' j : ℕ, (1 - q^(j+1))
  have hc : ContinuousAt prod 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt
      (Metric.ball_mem_nhds _ zero_lt_one)
  have hp : prod 0 = 1 := by simp [prod]
  have hq : Tendsto (Function.Periodic.qParam 1) high (𝓝 (0:ℂ)) :=
    (Function.Periodic.qParam_tendsto (by norm_num : (0:ℝ)<1)).mono_right nhdsWithin_le_nhds
  have h := (hc.tendsto.comp hq).pow 12
  rw [hp, one_pow] at h
  refine h.congr fun z => ?_
  have he : Function.Periodic.qParam 24 z ^ 12 = phase z := by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, phase]
    congr 1
    push_cast
    ring
  rw [ModularForm.eta, mul_pow, he, mul_div_cancel_left₀ _ (phase_ne z)]
  rfl

theorem form_lead (k : ℕ) : Tendsto (fun z => form k z * phase z ^ k) high (𝓝 1) := by
  have h := (theta_limit.pow 3).mul
    (((theta_limit.pow 12).div eta_limit one_ne_zero).pow k)
  simp only [one_pow, div_one, one_mul] at h
  refine h.congr fun z => ?_
  simp only [Pi.div_apply, form, div_pow, div_div_eq_mul_div, mul_pow]
  ring

theorem phase_multiple (z : ℂ) (n : ℕ) : phase (z*n) = phase z ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem twisted_lead (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    Tendsto (twisted n (form k)) high (𝓝 (if k=n then 2 else 0)) := by
  have hmul : Tendsto (fun z : ℂ => z*n) high high := by
    have h : Tendsto Complex.im high atTop := tendsto_comap
    refine tendsto_comap_iff.mpr ?_
    simpa [Function.comp_def] using
      h.atTop_mul_const (by exact_mod_cast hn.trans_lt' Nat.zero_lt_one : 0 < (n:ℝ))
  have h := ((form_lead k).mul (theta_lead.comp hmul)).mul (phase_zero.pow (n-k))
  have h0 : (1:ℂ) * 2 * 0^(n-k) = if k=n then 2 else 0 := by
    split_ifs with he
    · simp [he]
    · rw [zero_pow (by omega : n-k ≠ 0), mul_zero]
  rw [h0] at h
  refine h.congr fun z => ?_
  simp only [Function.comp_apply, twisted, phase_multiple]
  have hpow : phase z ^ n = phase z ^ k * phase z ^ (n-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  field_simp [phase_ne]

end HalfLog.Samples
