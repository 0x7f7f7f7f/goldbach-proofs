import Conjectures.Cuts.Refute00d052e310529964f4462881.Eta.Products
import Conjectures.Cuts.Refute00d052e310529964f4462881.Eta.Transform

/- The decrease of budget R n pays for the variation of one factor.
   Summing only over odd powers uses no differentiation under a product. -/
noncomputable section
open Filter
namespace Mesh.Eta

private def budget (R : ℝ) (n : ℕ) : ℝ := (1 + n*(1-R))*R^n

private lemma step (R : ℝ) (n : ℕ) :
    budget R n - budget R (n+1) = ((n:ℝ)+1) * R^n * (1-R)^2 := by
  rw [budget, budget, pow_succ]
  push_cast
  ring

private lemma step_nonneg {R : ℝ} (hr : 0 ≤ R) (n : ℕ) :
    budget R (n+1) ≤ budget R n := by
  rw [← sub_nonneg, step]
  positivity

private lemma power_diff {w z : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖w^(n+1) - z^(n+1)‖ ≤ ((n:ℝ)+1) * R^n * ‖w-z‖ := by
  have hr := (norm_nonneg w).trans hw
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖w * (w^(n+1) - z^(n+1)) + z^(n+1) * (w-z)‖ := by
        congr 1
        ring
      _ ≤ ‖w‖ * ‖w^(n+1) - z^(n+1)‖ + ‖z‖^(n+1)*‖w-z‖ := by
        simpa only [norm_mul, norm_pow] using
          norm_add_le (w * (w^(n+1) - z^(n+1))) (z^(n+1) * (w-z))
      _ ≤ R * (((n:ℝ)+1)*R^n*‖w-z‖) + R^(n+1)*‖w-z‖ := add_le_add
          (mul_le_mul hw ih (norm_nonneg _) hr)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _))
      _ = _ := by push_cast; ring

private lemma factor_change {w z : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hr : R < 1) (hd : ‖w-z‖ ≤ (1-R)^3) (n : ℕ) :
    ‖1 + w^(n+1)‖ ≤ Real.exp (budget R n - budget R (n+1)) * ‖1 + z^(n+1)‖ := by
  have hr0 := (norm_nonneg z).trans hz
  have hlow : 1-R ≤ ‖1 + z^(n+1)‖ := by
    have hp : ‖z^(n+1)‖ ≤ R := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans
        (pow_le_of_le_one hr0 hr.le (Nat.succ_ne_zero n))
    have h := norm_sub_norm_le (1:ℂ) (-(z^(n+1)))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h
    exact (sub_le_sub_left hp 1).trans h
  have hdiff : ‖w^(n+1) - z^(n+1)‖ ≤
      (budget R n - budget R (n+1)) * ‖1 + z^(n+1)‖ := by
    refine (power_diff hw hz n).trans ?_
    rw [step]
    calc
      _ ≤ ((n:ℝ)+1)*R^n*(1-R)^3 :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = ((n:ℝ)+1)*R^n*(1-R)^2*(1-R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  calc
    _ = ‖(w^(n+1) - z^(n+1)) + (1 + z^(n+1))‖ := by congr 1; ring
    _ ≤ ‖w^(n+1) - z^(n+1)‖ + ‖1 + z^(n+1)‖ := norm_add_le _ _
    _ ≤ (budget R n - budget R (n+1)) * ‖1 + z^(n+1)‖ + ‖1 + z^(n+1)‖ := add_le_add hdiff le_rfl
    _ = (budget R n - budget R (n+1) + 1) * ‖1 + z^(n+1)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)

private lemma odds_change {w z : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hr : R < 1) (hd : ‖w-z‖ ≤ (1-R)^3) (n : ℕ) :
    ‖odds w n‖ ≤ Real.exp (1 - budget R (2*n)) * ‖odds z n‖ := by
  induction n with
  | zero => simp [odds, budget]
  | succ n ih =>
    rw [odds_next, odds_next, norm_mul, norm_mul]
    refine (mul_le_mul ih (factor_change hw hz hr hd (2*n)) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.exp_le_exp, show 2*(n+1) = 2*n+1+1 by omega]
    linarith [step_nonneg ((norm_nonneg z).trans hz) (2*n+1)]

theorem odd_change {w z : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hr : R < 1) (hd : ‖w-z‖ ≤ (1-R)^3) :
    ‖oddPart w‖ ≤ Real.exp 1 * ‖oddPart z‖ := by
  refine le_of_tendsto_of_tendsto (odds_limit (hw.trans_lt hr)).norm
    ((odds_limit (hz.trans_lt hr)).norm.const_mul (Real.exp 1)) (Eventually.of_forall fun n => ?_)
  have hr0 := (norm_nonneg z).trans hz
  have hb : 0 ≤ budget R (2*n) := by
    have := sub_nonneg.mpr hr.le
    unfold budget
    positivity
  exact (odds_change hw hz hr hd n).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_self 1 hb)) (norm_nonneg _))

end Mesh.Eta

end

/- Cauchy's estimate on a disc of radius comparable to the cube
   of the distance to the unit circle. -/
noncomputable section
open Metric
open scoped Real
namespace Mesh.Eta

private lemma deriv_bound {q : ℂ} (hq : ‖q‖ < 1) :
    ‖deriv H q‖ ≤ (Real.exp 1)^24 * ‖H q‖ / ((1-‖q‖)/2)^3 := by
  let R := (1+‖q‖)/2
  have hr : R < 1 := by unfold R; linarith
  have hq' : ‖q‖ ≤ R := by unfold R; linarith
  have he : (1-‖q‖)/2 = 1-R := by unfold R; ring
  rw [he]
  have hd : 0 < (1-R)^3 := pow_pos (sub_pos.mpr hr) _
  have hball (w : ℂ) (hw : w ∈ closedBall q ((1-R)^3)) : ‖w‖ ≤ R := by
    have h1 : (1-R)^3 ≤ 1-R :=
      pow_le_of_le_one (sub_nonneg.mpr hr.le) (by linarith [norm_nonneg q]) (by norm_num)
    have h2 : ‖w-q‖ ≤ (1-R)^3 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have h3 := norm_sub_norm_le w q
    linarith
  have hsub : closedBall q ((1-R)^3) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    simpa [mem_ball] using (hball w hw).trans_lt hr
  have hf : DifferentiableOn ℂ H (ball 0 1) :=
    fun w hw => (H_analytic w hw).differentiableAt.differentiableWithinAt
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd (hf.diffContOnCl_ball hsub)
  intro w hw
  have hd' : ‖w - q‖ ≤ (1-R)^3 := by
    simpa [mem_closedBall, dist_eq_norm] using sphere_subset_closedBall hw
  have h := odd_change (hball w (sphere_subset_closedBall hw)) hq' hr hd'
  rw [H, H, norm_pow, norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 24

private lemma radius_reciprocal {t : ℝ} (ht : 0 < t) : (1-r t)⁻¹ ≤ 1+t⁻¹ := by
  have hp : t + 1 ≤ Real.exp (π*t) :=
    (add_le_add (le_mul_of_one_le_left ht.le (by linarith [Real.pi_gt_three] : 1 ≤ π)) le_rfl).trans
      (Real.add_one_le_exp _)
  have he : r t * (t+1) ≤ 1 := by
    rw [r, neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact hp
  rw [← one_div, div_le_iff₀ (sub_pos.mpr (radius_lt ht))]
  field_simp
  linarith

private lemma relative_deriv {q : ℂ} (hq : ‖q‖ < 1) :
    ‖q * deriv H q / H q‖ ≤ (Real.exp 1)^24 * 8 * ((1-‖q‖)⁻¹)^3 := by
  have hh := norm_pos_iff.mpr (H_ne hq)
  have hd := sub_pos.mpr hq
  rw [norm_div, norm_mul]
  calc
    _ ≤ ‖deriv H q‖ / ‖H q‖ := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hq.le) hh.le
    _ ≤ ((Real.exp 1)^24 * ‖H q‖ / ((1-‖q‖)/2)^3) / ‖H q‖ :=
      div_le_div_of_nonneg_right (deriv_bound hq) hh.le
    _ = _ := by field_simp; ring

theorem log_bound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ q : ℂ, ‖q‖ = r t →
    ‖1 - q * deriv H q / H q‖ ≤ C * (1+t⁻¹)^4 := by
  refine ⟨1 + (Real.exp 1)^24*8, by positivity, fun t ht q hq => ?_⟩
  have h := relative_deriv (hq.trans_lt (radius_lt ht))
  rw [hq] at h
  have hr : 1 ≤ 1+t⁻¹ := le_add_of_nonneg_right (by positivity)
  have hp : ((1-r t)⁻¹)^3 ≤ (1+t⁻¹)^4 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr (radius_lt ht).le))
      (radius_reciprocal ht) 3).trans (pow_le_pow_right₀ hr (by norm_num))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, add_mul, one_mul]
  exact add_le_add (one_le_pow₀ hr) (h.trans (mul_le_mul_of_nonneg_left hp (by positivity)))

end Mesh.Eta

end

noncomputable section
namespace Mesh

theorem has_chart : ∃ T H : ℂ → ℂ, Chart T H := by
  refine ⟨Eta.T, Eta.H, ?_⟩
  exact {
    t0 := Eta.T_zero
    h0 := Eta.H_zero
    ta := Eta.T_analytic
    ha := Eta.H_analytic
    tn := fun _ h => Eta.T_ne h
    hn := fun _ h => Eta.H_ne h
    tmin := Eta.T_min
    hmin := Eta.H_min
    logbound := Eta.log_bound
    decay := Eta.decay
    flat := Eta.flat
    trans := Eta.transform
  }

end Mesh

end
