import Conjectures.TriangleLogSaving.Zn06.Vanish

/- A positive causal buffer decays more slowly up to a logarithmic distance.
   Its exponential moment is only logarithmic in T. -/
noncomputable section
open MeasureTheory Filter ZE Set
namespace OneSide

def cushion (T x : ℝ) := min 1 (max 0 (8*x)) * cover T x

variable {T : ℝ}

lemma cushion_supp (T : ℝ) : Causal.posSupp (cushion T) := by
  intro x hx
  rw [cushion,max_eq_left (by linarith),min_eq_right (by norm_num),zero_mul]

lemma cushion_nonneg (ht : 0 < T) (x : ℝ) : 0 ≤ cushion T x :=
  mul_nonneg (le_min zero_le_one (le_max_left _ _)) (cover_pos ht x).le

lemma cushion_le (ht : 0 < T) (x : ℝ) : cushion T x ≤ cover T x :=
  mul_le_of_le_one_left (cover_pos ht x).le (min_le_left _ _)

lemma cushion_fast (ht : 0 < T) : fast 2 (cushion T) :=
  cover_fast (by unfold cushion cover; fun_prop) (cushion_supp T) zero_lt_one ht (fun x => by
    rw [abs_of_nonneg (cushion_nonneg ht _),one_mul]
    exact cushion_le ht x)

lemma cushion_lift (ht : 0 < T) {x y : ℝ} (hx : 1/4 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1/8) :
    cover T x ≤ cushion T (x-y) := by
  rw [cushion,min_eq_left (le_max_of_le_right (by linarith)),one_mul]
  unfold cover
  exact min_le_min (Real.exp_le_exp.mpr (by linarith))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))

lemma cushion_top (ht : 0 < T) (x : ℝ) : cushion T x ≤ 1 := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [cushion_supp T _ hx]; norm_num
  exact (cushion_le ht _).trans ((min_le_left _ _).trans (Real.exp_le_one_iff.mpr (by linarith)))

lemma cushion_weight (ht : 0 < T) :
    Integrable (fun x : ℝ => Real.exp (2*x) * cushion T x) := by
  have hc := (cushion_fast ht).1
  have hm : Integrable (fun x : ℝ => Real.exp (-|x/2|)) :=
    exp_tail.comp_div (by norm_num : (2:ℝ) ≠ 0)
  refine (hm.const_mul (T^3)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (cushion_nonneg ht _))]
  rcases lt_or_ge x 0 with hx|hx
  · rw [cushion_supp T _ hx,mul_zero]; positivity
  apply (mul_le_mul_of_nonneg_left ((cushion_le ht _).trans (min_le_right _ _))
    (Real.exp_pos (2*x)).le).trans_eq
  rw [mul_left_comm,← Real.exp_add,abs_of_nonneg (by positivity : 0 ≤ x/2)]
  ring_nf

private lemma cost_piece (ht : 0 < T) (L x : ℝ) :
    paid (cushion T) x ≤
      (Icc 0 L).indicator (fun _ => (1:ℝ)) x +
      (Ioi L).indicator (fun y => T^3 * Real.exp (-y)) x := by
  have hp : 0 ≤ (Ioi L).indicator (fun y => T^3 * Real.exp (-y)) x :=
    indicator_nonneg (fun y _ => by positivity) _
  have hp' : 0 ≤ (Icc 0 L).indicator (fun _ => (1:ℝ)) x :=
    indicator_nonneg (fun y _ => zero_le_one) _
  rcases lt_or_ge x 0 with hx|hx
  · rw [paid,cushion_supp T _ hx,mul_zero]; exact add_nonneg hp' hp
  rcases le_or_gt x L with h|h
  · apply le_add_of_le_of_nonneg _ hp
    rw [indicator_of_mem (show x ∈ Icc 0 L from ⟨hx,h⟩)]
    apply (mul_le_mul_of_nonneg_left ((cushion_le ht x).trans (min_le_left _ _))
      (Real.exp_pos (x/2)).le).trans
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith
  apply le_add_of_nonneg_of_le hp'
  rw [indicator_of_mem (show x ∈ Ioi L from h)]
  apply (mul_le_mul_of_nonneg_left ((cushion_le ht x).trans (min_le_right _ _))
    (Real.exp_pos (x/2)).le).trans
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

lemma cushion_cost (ht : 0 < T) (hl : 1 ≤ Real.log T) :
    (∫ x, paid (cushion T) x) ≤ 4*Real.log T := by
  let L := 3*Real.log T
  have hi : Integrable ((Icc 0 L).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hj : Integrable ((Ioi L).indicator (fun y => T^3 * Real.exp (-y))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_neg_Ioi L).const_mul _)
  apply (integral_mono (fast_paid (cushion_fast ht)) (hi.add hj) (cost_piece ht L)).trans
  rw [integral_add' hi hj,integral_indicator measurableSet_Icc,integral_indicator measurableSet_Ioi,
    setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by unfold L; linarith),
    integral_const_mul,integral_exp_neg_Ioi]
  have he : Real.exp L = T^3 := by
    unfold L
    simpa [Real.exp_log ht] using Real.exp_nat_mul (Real.log T) 3
  rw [Real.exp_neg,he,mul_inv_cancel₀ (by positivity)]
  unfold L
  linarith

end OneSide
