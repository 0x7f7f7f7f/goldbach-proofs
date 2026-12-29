import Conjectures.TriangleLogSaving.Wp03.Defs
import Conjectures.TriangleLogSaving.D02dV2

/- Uses the pointwise estimate in D02aV2 and the dyadic budget
   summation of D02c via D02dV2. Credit to Amaori for the problems
   and to kamyururi for D02aV2 and D02dV2 and lfalive for D02c. -/
noncomputable section
namespace WTot
open MeasureTheory Set

private lemma jm (X : ℝ) : Measurable (fun t => ZUpper.Jc X t / t^2) := by
  have hm : Measurable psi := by
    exact (measurable_of_countable (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n)).comp
        (show Measurable (fun x : ℝ => ⌊x⌋₊) by fun_prop)
  have hf : Measurable (fun p : ℝ × ℝ => (psi (p.2+p.1)-psi p.2-p.1)^2) :=
    (((hm.comp (measurable_snd.add measurable_fst)).sub (hm.comp measurable_snd)).sub
      measurable_fst).pow_const 2
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc X (2*X)))).measurable.div (measurable_id.pow_const 2)

private lemma major {X H C D : ℝ} (hx : 0 < X) (hh : H ≤ X)
    (hc : 0 < C) (hd : 0 ≤ D) (L : ℕ) (q : ℕ → ℝ) (hq : ∀ m, 0 ≤ q m)
    (p : ∀ t ∈ Icc 1 H, ∃ m ∈ Finset.range L, t ≤ X / 2^m ∧
      ZUpper.Jc X t / t^2 ≤ C * (2 * 2^m * q m + D)) :
    IntegrableOn (fun t => ZUpper.Jc X t / t^2) (Icc 1 H) ∧
    (∫ t in Icc 1 H, ZUpper.Jc X t / t^2) ≤ C * (2*X*(∑ m ∈ Finset.range L, q m)+X*D) := by
  let f := fun m : ℕ => (Icc (0:ℝ) (X/2^m)).indicator (fun _ => 2 * 2^m * q m)
  let g := (Icc 0 X).indicator (fun _ => D)
  have hf (m : ℕ) : Integrable (f m) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hp (m : ℕ) (t : ℝ) : 0 ≤ f m t :=
    indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (hq m)) _
  let F := fun t => C * ((∑ m ∈ Finset.range L, f m t) + g t)
  have hi : Integrable F :=
    ((integrable_finsetSum (Finset.range L) (fun m _ => hf m)).add hg).const_mul C
  have hpos (t : ℝ) : 0 ≤ F t :=
    mul_nonneg hc.le (add_nonneg (Finset.sum_nonneg (fun m _ => hp m t))
      (indicator_nonneg (fun _ _ => hd) t))
  have hle (t : ℝ) (ht : t ∈ Icc 1 H) : ZUpper.Jc X t / t^2 ≤ F t := by
    obtain ⟨m,hm,hmt,he⟩ := p t ht
    have ht0 : 0 ≤ t := le_trans zero_le_one ht.1
    apply he.trans
    have hsum := Finset.single_le_sum (f := fun i => f i t) (fun i _ => hp i t) hm
    have heq : f m t = 2 * 2^m * q m := indicator_of_mem (show t ∈ Icc 0 (X/2^m) from ⟨ht0,hmt⟩) _
    have geq : g t = D := indicator_of_mem (show t ∈ Icc 0 X from ⟨ht0,ht.2.trans hh⟩) _
    exact mul_le_mul_of_nonneg_left (add_le_add (heq.ge.trans hsum) geq.ge) hc.le
  have hv : IntegrableOn (fun t => ZUpper.Jc X t / t^2) (Icc 1 H) := by
    refine hi.integrableOn.mono' (jm X).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc ?_)
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ZLayer.Jc_nonneg X t) (sq_nonneg _))]
    exact hle t ht
  refine ⟨hv, (setIntegral_mono_on hv hi.integrableOn measurableSet_Icc hle).trans
    ((setIntegral_le_integral hi (Filter.Eventually.of_forall hpos)).trans_eq ?_)⟩
  have ef (m : ℕ) : (∫ t, f m t) = 2*X*q m := by
    unfold f
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by positivity), smul_eq_mul]
    field_simp
    ring
  have eg : (∫ t, g t) = X*D := by
    unfold g
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le hx.le, smul_eq_mul, sub_zero]
  unfold F
  rw [integral_const_mul, integral_add (integrable_finsetSum _ (fun m _ => hf m)) hg,
    integral_finsetSum _ (fun m _ => hf m), eg]
  simp_rw [ef, Finset.mul_sum]

private lemma divide {X t T q C D J : ℝ} (ht : 1 ≤ t) (hc : 0 < C) (hd : 0 ≤ D)
    (hq : 0 ≤ q) (h : X/t < 2*T) (hj : J ≤ C*(t*X*q+D)) :
    J / t^2 ≤ C*(2*T*q+D) := by
  have ht0 : 0 < t := by linarith
  calc
    J / t^2 ≤ C*(t*X*q+D)/t^2 := div_le_div_of_nonneg_right hj (sq_nonneg _)
    _ = C * (X/t*q+D/t^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h.le hq)
      (div_le_self hd (one_le_pow₀ ht))) hc.le

theorem mean (hrh : RiemannHypothesis) (h : B4)
    (hA : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ZUpper.A X ≤ C * (Real.log X)^2) : B3 := by
  have _ := h
  obtain ⟨K,hK,hscore⟩ := hA
  obtain ⟨C,hC,hest⟩ := ZUpper.final_est hrh
  refine ⟨C*(170*K+4),by positivity,?_⟩
  intro X hx H g V
  have hx2 : 2 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hH : H ≤ X := by
    apply mul_le_of_le_one_right hx0.le
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨L,h₁,h₂⟩ := ZUpper.dyadic_ceil hx2
  let q := fun m : ℕ => ZUpper.budget X (2^m) (L-m) + ZUpper.budget (2*X) (2^m) (L-m)
  have hq (m : ℕ) : 0 ≤ q m :=
    (add_nonneg (ZUpper.budget_pos hx0 (by positivity) _)
      (ZUpper.budget_pos (by positivity) (by positivity) _))
  have step (t : ℝ) (ht : t ∈ Icc 1 H) :
      IntegrableOn (g t) (Icc X (2*X)) ∧ ∃ m ∈ Finset.range L, t ≤ X / 2^m ∧
        ZUpper.Jc X t / t^2 ≤ C*(2 * 2^m * q m + Real.log (2*X)^2) := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have htx : t ≤ X := ht.2.trans hH
    obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div ht0).mpr htx)
      (by norm_num : (1:ℝ)<2)
    have hml : m < L := by
      apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      exact (hm.trans (div_le_self hx0.le ht.1)).trans_lt
        ((show X < X^2 by nlinarith).trans_le h₁)
    have hi : X/t < 2*2^m := by simpa only [pow_succ, mul_comm] using hm'
    have hlo : X/(2*t) < 2^m := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ ht0] at hi
      linarith
    have hmt : t ≤ X / 2^m := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (le_div_iff₀ ht0).mp hm
    have e := (hest X t m L hx2 ht.1 htx hlo hm h₁ h₂).2
    exact ⟨e.1, m, Finset.mem_range.mpr hml, hmt, divide ht.1 hC (sq_nonneg _) (hq m) hi e.2⟩
  obtain ⟨hi,he⟩ := major hx0 hH hC (sq_nonneg (Real.log (2*X))) L q hq
    (fun t ht => (step t ht).2)
  refine ⟨fun t ht => (step t ht).1, hi, he.trans ?_⟩
  have hl : Real.log (2*X)^2 ≤ 4 * Real.log X^2 := by
    have hp := Real.log_nonneg (show 1 ≤ 2*X by linarith)
    have hl' : Real.log (2*X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith [Real.log_le_log (by norm_num) hx2]
    nlinarith
  have hsum : (∑ m ∈ Finset.range L, q m) ≤ 85*K*Real.log X^2 := by
    apply (ZUpper.dyadic_total hx2 h₁ h₂).trans
    have h2 := (hscore (2*X) (by linarith)).trans (mul_le_mul_of_nonneg_left hl hK.le)
    linarith [hscore X hx2]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*X by positivity))
    (mul_le_mul_of_nonneg_left hl hx0.le)) hC.le).trans_eq
  ring

end WTot
