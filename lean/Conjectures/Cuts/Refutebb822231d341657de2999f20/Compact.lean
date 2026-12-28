import Conjectures.Cuts.Refutebb822231d341657de2999f20.Base

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace OneSide

private theorem weight_test {w t f : ℝ → ℝ} (hw : Integrable w) (ht : Continuous t)
    (ht' : ∀ x, t x ∈ Icc (0 : ℝ) 1) (hf : Continuous f) :
    Integrable (fun x => w x * f (t x)) := by
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0 : ℝ) 1))
  exact hw.mul_bdd (hf.comp ht).aestronglyMeasurable
    (Eventually.of_forall fun x => hb _ (ht' x))

private theorem approx_test {w t f : ℝ → ℝ} (hw : Integrable w) (ht : Continuous t)
    (ht' : ∀ x, t x ∈ Icc (0 : ℝ) 1) (hf : Continuous f)
    {ε : ℝ} (p : Polynomial ℝ) (hp : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - f x| < ε) :
    dist (∫ x, w x * p.eval (t x)) (∫ x, w x * f (t x)) ≤ (∫ x, ‖w x‖) * ε := by
  rw [dist_eq_norm, ← integral_sub (weight_test hw ht ht' p.continuous)
    (weight_test hw ht ht' hf), ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.norm.mul_const ε)
  filter_upwards with x
  rw [← mul_sub, norm_mul, Real.norm_eq_abs (p.eval _ - _)]
  exact mul_le_mul_of_nonneg_left (hp _ (ht' x)).le (norm_nonneg _)

private theorem equal_test {w v t s : ℝ → ℝ} (hw : Integrable w) (hv : Integrable v)
    (ht : Continuous t) (hs : Continuous s) (ht' : ∀ x, t x ∈ Icc (0 : ℝ) 1)
    (hs' : ∀ x, s x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ n : ℕ, (∫ x, w x * t x ^ n) = ∫ x, v x * s x ^ n)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, w x * f (t x)) = ∫ x, v x * f (s x) := by
  have pol (p : Polynomial ℝ) : (∫ x, w x * p.eval (t x)) = ∫ x, v x * p.eval (s x) := by
    induction p using Polynomial.induction_on' with
    | add p q h k =>
      simp only [Polynomial.eval_add, mul_add]
      rw [integral_add (weight_test hw ht ht' p.continuous) (weight_test hw ht ht' q.continuous),
        integral_add (weight_test hv hs hs' p.continuous) (weight_test hv hs hs' q.continuous), h, k]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_left_comm (w _) a, mul_left_comm (v _) a,
        integral_const_mul, hm]
  apply eq_of_forall_dist_le
  intro ε hε
  let b := (∫ x, ‖w x‖) + (∫ x, ‖v x‖) + 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (ε / b) (by positivity)
  refine (dist_triangle _ (∫ x, w x * p.eval (t x)) _).trans ?_
  rw [dist_comm _ (∫ x, w x * p.eval (t x))]
  have av := approx_test hv hs hs' hf p hp
  rw [← pol] at av
  refine (add_le_add (approx_test hw ht ht' hf p hp) av).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (show _ ≤ b by unfold b; linarith)
    (by positivity : 0 ≤ ε / b)).trans_eq (mul_div_cancel₀ _ hb.ne')

private theorem z_mem (u : ℝ) : z u ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simpa using Real.pi_pos.le) (sq_nonneg _))⟩

private theorem z_cont : Continuous z := by unfold z; fun_prop

private theorem thin_int {h : ℝ → ℝ} (hh : Thin h) (s : ℝ) (hs : 0 < s) :
    Integrable (fun r => h r * (Real.exp (-Real.pi * s * (Real.exp r)^2) - 1)) := by
  refine (hh.2.2.norm.mul_const (Real.pi * s)).mono' ?_ ?_
  · exact (hh.1.mul (by fun_prop : Continuous (fun r : ℝ =>
      Real.exp (-Real.pi * s * (Real.exp r)^2) - 1))).aestronglyMeasurable
  filter_upwards with r
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hr : 0 < r
  · simp [hh.2.1 r hr]
  rw [mul_assoc |h r|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hr' := Real.exp_le_one_iff.mpr (not_lt.mp hr)
  have hr0 := Real.exp_pos r
  have hs' : 0 < Real.pi * s := by positivity
  rw [abs_le]
  constructor
  · have hb := Real.add_one_le_exp (-Real.pi * s * (Real.exp r)^2)
    nlinarith [mul_le_mul_of_nonneg_left (show (Real.exp r)^2 ≤ Real.exp r by nlinarith) hs'.le]
  · exact (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by
      rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity)))).trans (by positivity)

private theorem z_step (u : ℝ) (n : ℕ) :
    Real.exp (-Real.pi * ((n : ℝ) + 1) * u^2) = z u ^ n * z u := by
  unfold z
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

private def wt (w t : ℝ → ℝ) (x : ℝ) := w x * t x * (1 - t x)

private theorem test_zero {h : ℝ → ℝ} (hh : Thin h) (D : ℝ → ℝ)
    (hi : ∀ s : ℝ, 0 < s → Integrable (fun u : ℝ => D u * Real.exp (-Real.pi * s * u^2)))
    (heq : ∀ s : ℝ, 0 < s → Phi D s = G h s)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, z 1 ≤ x → f x = 0) :
    Integrable (fun x => wt D z x * f (z x)) ∧ (∫ x, wt D z x * f (z x)) = 0 := by
  let t := fun r => z (Real.exp r)
  have hD (n : ℕ) : (fun x => wt D z x * z x ^ n) =
      fun x => D x * Real.exp (-Real.pi * ((n : ℝ) + 1) * x^2) -
        D x * Real.exp (-Real.pi * (((n+1 : ℕ) : ℝ) + 1) * x^2) := by
    funext x
    rw [z_step, z_step, pow_succ]
    unfold wt
    ring
  have hh' (n : ℕ) : (fun x => wt h t x * t x ^ n) =
      fun x => h x * (Real.exp (-Real.pi * ((n : ℝ) + 1) * (Real.exp x)^2) - 1) -
        h x * (Real.exp (-Real.pi * (((n+1 : ℕ) : ℝ) + 1) * (Real.exp x)^2) - 1) := by
    funext x
    rw [z_step, z_step, pow_succ]
    unfold wt t
    ring
  have hw : Integrable (wt D z) := by
    have e := hD 0
    simp only [pow_zero, mul_one] at e
    change Integrable (fun x => wt D z x)
    rw [e]
    exact (hi _ (by positivity)).sub (hi _ (by positivity))
  have hv : Integrable (wt h t) := by
    have e := hh' 0
    simp only [pow_zero, mul_one] at e
    change Integrable (fun x => wt h t x)
    rw [e]
    exact (thin_int hh _ (by positivity)).sub (thin_int hh _ (by positivity))
  have hm (n : ℕ) : (∫ x, wt D z x * z x ^ n) = ∫ x, wt h t x * t x ^ n := by
    rw [hD n, hh' n, integral_sub (hi _ (by positivity)) (hi _ (by positivity)),
      integral_sub (thin_int hh _ (by positivity)) (thin_int hh _ (by positivity))]
    exact congrArg₂ (· - ·) (heq _ (by positivity)) (heq _ (by positivity))
  refine ⟨weight_test hw z_cont z_mem hf, ?_⟩
  rw [equal_test hw hv z_cont (z_cont.comp Real.continuous_exp) z_mem
    (fun x => z_mem (Real.exp x)) hm f hf]
  have ez (x : ℝ) : wt h t x * f (t x) = 0 := by
    by_cases hx : 0 < x
    · simp [wt, hh.2.1 x hx]
    have hl := Real.exp_le_one_iff.mpr (not_lt.mp hx)
    have ht : z 1 ≤ t x := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
      nlinarith [Real.exp_pos x]
    rw [hf0 _ ht, mul_zero]
  change (∫ x, wt h t x * f (t x)) = 0
  simp only [ez, integral_zero]

private theorem z_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : z y < z x := by
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_neg_left (by nlinarith) (neg_neg_of_pos Real.pi_pos)

private theorem z_lt_abs {x y : ℝ} : z x < z y → |y| < |x| := by
  intro h
  by_contra! h'
  apply (not_le.mpr h)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x]

theorem compact_cos {h : ℝ → ℝ} (hh : Thin h) (D : ℝ → ℝ) (hd : Continuous D) (he : ∀ u : ℝ, D (-u) = D u)
       (hi : ∀ s : ℝ, 0 < s → Integrable (fun u : ℝ => D u * Real.exp (-Real.pi * s * u^2)))
       (heq : ∀ s : ℝ, 0 < s → Phi D s = G h s) :
       ∀ u : ℝ, 1 < u → D u = 0 := by
  intro u hu
  by_contra hne
  have hn : 0 < D u * D u := mul_self_pos.mpr hne
  have hev : ∀ᶠ y in 𝓝 u, 1 < y ∧ 0 < D y * D u :=
    (lt_mem_nhds hu).and ((hd.mul continuous_const).continuousAt.eventually (lt_mem_nhds hn))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
  let d := min (u - 1) ε
  have hd0 : 0 < d := lt_min (by linarith) hε
  have hleft : 1 ≤ u - d := by linarith [show d ≤ u - 1 from min_le_left _ _]
  let b := fun x => max 0 (min (x - z (u+d)) (z (u-d) - x))
  let f := fun x => D u * b x
  have hf : Continuous f := by unfold f b; fun_prop
  have hf0 (x : ℝ) (hx : z 1 ≤ x) : f x = 0 := by
    have e : z (u-d) ≤ z 1 := by
      rcases hleft.eq_or_lt with h' | h'
      · rw [← h']
      · exact (z_lt (by norm_num) h').le
    unfold f b
    rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (e.trans hx))), mul_zero]
  obtain ⟨hint, hint0⟩ := test_zero hh D hi heq f hf hf0
  let F := fun x => wt D z x * f (z x)
  have hcont : Continuous F := by
    unfold F wt
    exact ((hd.mul z_cont).mul (continuous_const.sub z_cont)).mul (hf.comp z_cont)
  have heqF (x : ℝ) : F x = D x * D u * z x * (1 - z x) * b (z x) := by
    unfold F wt f
    ring
  have hnonneg : 0 ≤ F := by
    intro x
    change 0 ≤ F x
    rw [heqF]
    by_cases hb : 0 < b (z x)
    · have hm := lt_min_iff.mp ((lt_max_iff.mp hb).resolve_left (lt_irrefl _))
      have h1 := z_lt_abs (sub_pos.mp hm.1)
      have h2 := z_lt_abs (sub_pos.mp hm.2)
      rw [abs_of_pos (by linarith : 0 < u + d)] at h1
      rw [abs_of_pos (by linarith : 0 < u - d)] at h2
      have hdε : d ≤ ε := min_le_right _ _
      have hy : dist |x| u < ε := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      have hp := (hball hy).2
      have heven : D |x| = D x := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, he]
      rw [heven] at hp
      exact mul_nonneg (mul_nonneg (mul_nonneg hp.le (z_mem x).1)
        (sub_nonneg.mpr (z_mem x).2)) hb.le
    · rw [le_antisymm (le_of_not_gt hb) (le_max_left _ _), mul_zero]
  have hzero : F = 0 := (hcont.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hnonneg hint).mp hint0)
  have hb : 0 < b (z u) := lt_max_of_lt_right
    (lt_min (sub_pos.mpr (z_lt (by linarith) (by linarith)))
      (sub_pos.mpr (z_lt (by linarith) (by linarith))))
  have hzu : 0 < z u := Real.exp_pos _
  have hz1 : 0 < 1 - z u := sub_pos.mpr ((z_lt (by norm_num) hu).trans_le (z_mem 1).2)
  have hpos : 0 < F u := by
    rw [heqF]
    exact mul_pos (mul_pos (mul_pos hn hzu) hz1) hb
  exact hpos.ne' (congrFun hzero u)

end OneSide
