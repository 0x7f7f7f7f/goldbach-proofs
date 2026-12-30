import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.PiExceptionMass : (by
  classical
  exact
    ∀ (I : Finset ℕ) (m r : ℕ → ℝ) (t : ℝ), 0 < t →
    (∀ i ∈ I, 0 ≤ m i) →
    let E := I.filter fun i => r i < -t
    let V := ∑ i ∈ I, m i * (min (r i) 0)^2
    t^2 * (∑ i ∈ E, m i) ≤ V ∧
    -(t * (∑ i ∈ I, m i)) - V / (4*t) ≤ ∑ i ∈ I, m i * r i) := by
  classical
  intro I m r t ht hm
  dsimp only
  set E := I.filter fun i => r i < -t
  set V := ∑ i ∈ I, m i * (min (r i) 0) ^ 2
  constructor
  · have h1 : t ^ 2 * (∑ i ∈ E, m i) = ∑ i ∈ E, m i * t ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1]
    have h2 : ∑ i ∈ E, m i * t ^ 2 ≤ ∑ i ∈ E, m i * (min (r i) 0) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ∈ I ∧ r i < -t := Finset.mem_filter.mp hi
      have hmi : 0 ≤ m i := hm i hi'.1
      have hmin : min (r i) 0 = r i := min_eq_left (by linarith [hi'.2, ht])
      rw [hmin]
      have hprod : 0 ≤ (-(r i) - t) * (-(r i) + t) :=
        mul_nonneg (by linarith [hi'.2]) (by linarith [hi'.2, ht])
      have hsq : t ^ 2 ≤ (r i) ^ 2 := by
        linarith [hprod, show (-(r i) - t) * (-(r i) + t) = (r i) ^ 2 - t ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hsq hmi
    have h3 : ∑ i ∈ E, m i * (min (r i) 0) ^ 2 ≤ ∑ i ∈ I, m i * (min (r i) 0) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun i hi _ => ?_
      exact mul_nonneg (hm i hi) (sq_nonneg _)
    exact h2.trans h3
  · have h4t : (0 : ℝ) < 4 * t := by linarith [ht]
    have hsum :
        0 ≤ ∑ i ∈ I, m i * (4 * t * r i + 4 * t ^ 2 + (min (r i) 0) ^ 2) := by
      refine Finset.sum_nonneg fun i hi => mul_nonneg (hm i hi) ?_
      rcases le_total (r i) 0 with hr | hr
      · rw [min_eq_left hr]
        have hsq : 4 * t * r i + 4 * t ^ 2 + (r i) ^ 2 = (r i + 2 * t) ^ 2 := by ring
        rw [hsq]
        exact sq_nonneg _
      · rw [min_eq_right hr]
        have h1 : 0 ≤ 4 * t * r i := mul_nonneg (by linarith [ht]) hr
        have h2 : 0 ≤ 4 * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
        linarith [h1, h2]
    have hexpand :
        ∑ i ∈ I, m i * (4 * t * r i + 4 * t ^ 2 + (min (r i) 0) ^ 2) =
          4 * t * (∑ i ∈ I, m i * r i) + 4 * t ^ 2 * (∑ i ∈ I, m i) + V := by
      have hsub :
          ∑ i ∈ I, m i * (4 * t * r i + 4 * t ^ 2 + (min (r i) 0) ^ 2) =
            ∑ i ∈ I, ((4 * t * (m i * r i) + 4 * t ^ 2 * m i) + m i * (min (r i) 0) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsub, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlin : 0 ≤ 4 * t * (∑ i ∈ I, m i * r i) + 4 * t ^ 2 * (∑ i ∈ I, m i) + V := by
      linarith [hsum, hexpand]
    have hV : 4 * t * (V / (4 * t)) = V := mul_div_cancel₀ V (ne_of_gt h4t)
    have hmul :
        4 * t * (-(t * (∑ i ∈ I, m i)) - V / (4 * t)) ≤ 4 * t * (∑ i ∈ I, m i * r i) := by
      have hlhs :
          4 * t * (-(t * (∑ i ∈ I, m i)) - V / (4 * t)) =
            -(4 * t ^ 2 * (∑ i ∈ I, m i)) - 4 * t * (V / (4 * t)) := by
        ring
      linarith [hlin, hV, hlhs]
    exact le_of_mul_le_mul_left hmul h4t
