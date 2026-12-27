import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockPositive

open MeasureTheory Finset

namespace P61.Base

theorem measurable_advance (B : Base) (a : Bool) : Measurable (B.advance a) := by
  unfold advance
  fun_prop

theorem measurable_after (B : Base) (u : List Bool) : Measurable (B.after u) := by
  induction u with
  | nil => exact measurable_id
  | cons a u ih => exact ih.comp (B.measurable_advance a)

namespace BlockKernel

variable {B : Base} (D : B.BlockKernel)

structure Regular : Prop where
  nonneg : ∀ x, 0 ≤ D.v x
  bounded : ∀ x, D.v x ≠ 0 → |x| ≤ 7
  integrable : Integrable D.v
  mass : (∫ x, D.v x) = 1
  meas_p : ∀ a, Measurable (D.p a)
  meas_K : ∀ a u, Measurable (D.K a u)

variable {D} {ω : ℕ → ℝ}

theorem Regular.measurable_F (r : D.Regular) (w : List Bool) : Measurable (D.F w) := by
  induction w using listInduction with
  | step w ih =>
    cases w with
    | nil =>
      change Measurable (fun x => D.F [] x)
      simp only [F]
      exact measurable_const
    | cons a w =>
      change Measurable (fun x => D.F (a :: w) x)
      simp only [F_cons, term]
      apply Measurable.add
      · exact (r.meas_p a).mul ((ih w (by simp)).comp (B.measurable_advance a))
      refine Finset.measurable_fun_sum (f := fun j x => D.term a w x j) (range w.length)
        fun j _ => ?_
      exact (r.meas_K a _).mul ((ih (w.drop (j+1)) (by simp)).comp
        ((B.measurable_after (w.take (j+1))).comp (B.measurable_advance a)))

theorem Deletes.sum_F (h : D.Deletes) (n : ℕ) (x : ℝ) :
    (∑ w : Word n, D.F (List.ofFn w) x) = 1 := by
  induction n with
  | zero => rw [Fintype.sum_unique, List.ofFn_zero, F]
  | succ n ih =>
    rw [Word.sum_snoc]
    have he (w : Word n) (b : Bool) : List.ofFn (w.snoc b) = List.ofFn w ++ [b] := by
      rw [Word.snoc, List.ofFn_succ', List.concat_eq_append]
      simp
    simp only [he, h.right, ih]

theorem F_le_one (h : D.Deletes) (c : D.Controlled ω) {n : ℕ} (w : Word n) (x : ℝ) :
    D.F (List.ofFn w) x ≤ 1 := by
  rw [← h.sum_F n x]
  exact single_le_sum (fun _ _ => c.nonneg_F _ x) (mem_univ w)

theorem integrable_density (r : D.Regular) (h : D.Deletes) (c : D.Controlled ω)
    {n : ℕ} (w : Word n) : Integrable (D.density n w) := by
  refine r.integrable.smul_bdd 1 (r.measurable_F (List.ofFn w)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (c.nonneg_F _ x)]
  exact F_le_one h c w x

theorem consistent (r : D.Regular) (h : D.Deletes) (c : D.Controlled ω) (Q : ℕ) :
    B.Consistent D.density Q where
  nonneg _ _ _ z := mul_nonneg (r.nonneg z) (c.nonneg_F _ z)
  integrable _ _ w := integrable_density r h c w
  bounded z hz := r.bounded z (fun he => hz (by rw [density, he, zero_mul]))
  mass := by simp only [density, List.ofFn_zero, F, mul_one, r.mass]
  right _ _ w z := h.density_right w z
  left _ _ w z := h.density_left w z

end BlockKernel
end P61.Base
