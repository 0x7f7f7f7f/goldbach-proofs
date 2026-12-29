import Conjectures.TriangleLogSaving.Wp03.Slice
import Conjectures.TriangleLogSaving.Wp03.Geom
import Conjectures.TriangleLogSaving.Wp03.Bands
noncomputable section
namespace WTot
open Real MeasureTheory
open scoped Classical

open Filter

theorem sumY {X : ℝ} (hx : 16 ≤ X) : ∑ j ∈ J X, Y j ≤ 2*X := by
  let l := ⌊logb 2 X⌋₊
  have h : Y l ≤ X := by
    have hl : (l:ℝ) ≤ logb 2 X := Nat.floor_le (logb_nonneg (by norm_num) (by linarith))
    have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl
    rwa [rpow_natCast, rpow_logb (by norm_num) (by norm_num) (by linarith)] at he
  calc
    _ ≤ ∑ j ∈ Finset.range (l+1), Y j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => (ypos j).le
    _ ≤ _ := by
      unfold Y at *
      rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
      linarith

theorem lg1 {X : ℝ} (hx : 16 ≤ X) : 1 ≤ (log X)^2 := by
  have hh : 1 ≤ log X := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  nlinarith

private lemma finite_pos {X : ℝ} (hx : 16 ≤ X) {C : ℝ} (_hc : 0 < C)
    (hv : ∀ m : ℕ, (∑ j ∈ J X, Y j * band j m) ≤
        C * (Y m^2 + X * Y m) * (1+(m:ℝ))^2)
    (hg : ∀ j ∈ J X, Integrable (G X j)) (M : ℕ) :
    (∑ j ∈ J X, Y j * (∫ t in (0:ℝ)..log (Y M), G X j t)) ≤
      2*C * (∑ m ∈ Finset.range M,
        weight X m * (Y m^2 + X * Y m) * (1+(m:ℝ))^2) := by
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ j ∈ J X, ∑ m ∈ Finset.range M,
          2 * weight X m * (Y j * band j m) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have e := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun m => log (Y m)) (n := M) (fun _ _ => (hg j hj).intervalIntegrable)
      rw [show log (Y 0) = 0 by simp [Y]] at e
      rw [← e, Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ =>
        (mul_le_mul_of_nonneg_left (slice hx' (hg j hj) m) (ypos j).le).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.mul_sum]
      have hw := weight_nn X m
      exact (mul_le_mul_of_nonneg_left (hv m) (by positivity : 0 ≤ 2*weight X m)).trans_eq
        (by ring)

theorem budget (h : B2) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X →
    (∀ j ∈ J X, Integrable (G X j)) →
    (∑ j ∈ J X, Y j * ∫ t, G X j t) ≤ C * (log X)^2 := by
  obtain ⟨c,hc,hv⟩ := bands h
  obtain ⟨b,hb,hw⟩ := geom
  have hl : 0 ≤ leftConst := sq_nonneg _
  refine ⟨2*leftConst+2*c*b,by positivity,?_⟩
  intro X hx hg
  have hx' : 0 < X := by linarith
  have lim : Tendsto (fun m : ℕ => log (Y m)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have big : (∑ j ∈ J X, Y j * (∫ t in Set.Ioi (0:ℝ), G X j t)) ≤
      2*c*b*(log X)^2 := by
    have each (j : ℕ) (hj : j ∈ J X) := (intervalIntegral_tendsto_integral_Ioi 0
      ((hg j hj).integrableOn) lim).const_mul (Y j)
    refine le_of_tendsto (tendsto_finsetSum (J X) each) (Eventually.of_forall fun M => ?_)
    exact (finite_pos hx hc (hv X hx) hg M).trans
      ((mul_le_mul_of_nonneg_left (hw X hx M) (by positivity : 0 ≤ 2*c)).trans_eq (by ring))
  calc
    _ ≤ ∑ j ∈ J X, (Y j * (leftConst / X^2) +
          Y j * (∫ t in Set.Ioi (0:ℝ), G X j t)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← integral_add_compl measurableSet_Iic (hg j hj) (s := Set.Iic (0:ℝ)),
        Set.compl_Iic, mul_add]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (neg_bound hx' (hg j hj)) (ypos j).le) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_mul]
      refine add_le_add ?_ big
      calc
        _ ≤ (2*X) * (leftConst / X^2) :=
          mul_le_mul_of_nonneg_right (sumY hx) (by positivity)
        _ = 2 * leftConst / X := by field_simp
        _ ≤ 2 * leftConst := div_le_self (by positivity) (by linarith)
        _ ≤ 2 * leftConst * (log X)^2 := le_mul_of_one_le_right (by positivity) (lg1 hx)

end WTot
