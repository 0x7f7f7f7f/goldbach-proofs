import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockExpansion

open MeasureTheory Finset

namespace P61.Base
noncomputable section

namespace BlockKernel

variable {B : Base} {D : B.BlockKernel} {ω : ℕ → ℝ}

theorem Regular.measurable_firstLong (r : D.Regular) (w : List Bool) (p j : ℕ) :
    Measurable (D.firstLong w p j) := by
  induction w generalizing p with
  | nil => exact measurable_const
  | cons a w ih =>
    cases p with
    | zero =>
      exact (r.meas_K a (w.take (j+1))).mul ((r.measurable_F (w.drop (j+1))).comp
        ((B.measurable_after (w.take (j+1))).comp (B.measurable_advance a)))
    | succ p => exact (r.meas_p a).mul ((ih p).comp (B.measurable_advance a))

theorem integrable_firstLong (r : D.Regular) (h : D.Deletes) (c : D.Controlled ω)
    (w : List Bool) (p j : ℕ) (hj : j < w.length - (p+1)) :
    Integrable (fun x => D.v x * D.firstLong w p j x) := by
  refine r.integrable.smul_bdd 1 (r.measurable_firstLong w p j).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact h.firstLong_le c w p j x hj

def contribution (D : B.BlockKernel) {l : ℕ} (w : Word l) (p j : ℕ)
    (i : ℕ × ℤ) (x : ℝ) : ℂ :=
  (D.v x * D.firstLong (List.ofFn w) p j x) •
    B.phase w.read x 0 l (B.lam i) (B.mu i)

theorem integrable_contribution (r : D.Regular) (h : D.Deletes) (c : D.Controlled ω)
    {l : ℕ} (w : Word l) (p j : ℕ) (i : ℕ × ℤ) (hj : j ∈ range (l - (p+1))) :
    Integrable (D.contribution w p j i) :=
  B.integrable_phase w.read 0 l (B.lam i) (B.mu i)
    (integrable_firstLong r h c (List.ofFn w) p j (by rw [List.length_ofFn]; exact mem_range.mp hj))

def group (D : B.BlockKernel) (l p j : ℕ) (i : ℕ × ℤ) : ℂ :=
  ∑ w : Word l, ∫ x, D.contribution w p j i x

end BlockKernel

theorem SmallBlocks.zero {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    SmallBlocks 0 δ κ 0 where
  meas _ := measurable_const
  support _ _ hn := False.elim (hn rfl)
  majorant _ _ := by simp
  budget _ := by simp; positivity

namespace Initial

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {H : ℕ → ℝ → ℝ}
  {δ κ : ℝ} {A : ℕ → ℝ}

theorem expansion_word (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    {l : ℕ} (w : Word l) (i : ℕ × ℤ) :
    (∫ x, (B.alternating v p H).density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i)) -
      (∫ x, (B.alternating v p 0).density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i)) =
      ∑ k ∈ range l, ∑ j ∈ range (l - (k+1)), ∫ x, (B.alternating v p H).contribution w k j i x := by
  let D := B.alternating v p H
  have hi := h.consistent_of_small s l
  have hi₀ := h.consistent_of_small (SmallBlocks.zero h.δpos h.κpos) l
  rw [← integral_sub (B.integrable_phase _ _ _ _ _ (hi.integrable _ le_rfl w))
    (B.integrable_phase _ _ _ _ _ (hi₀.integrable _ le_rfl w))]
  have c := s.correction B h.δpos h.κpos
  have hint (k j : ℕ) (hj : j ∈ range (l-(k+1))) : Integrable (D.contribution w k j i) :=
    BlockKernel.integrable_contribution (h.regular c) (h.deletes c) (h.controlled c) w k j i hj
  have he (x : ℝ) :
      D.density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i) -
        (B.alternating v p 0).density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i) =
        ∑ k ∈ range l, ∑ j ∈ range (l-(k+1)), D.contribution w k j i x := by
    rw [← sub_smul, BlockKernel.density, BlockKernel.density, B.F_zero_correction v p H]
    change (v x * D.F (List.ofFn w) x - v x * D.path (List.ofFn w) x) • _ = _
    rw [← mul_sub, D.expansion, List.length_ofFn]
    simp only [Finset.mul_sum, Finset.sum_smul, BlockKernel.contribution]
    rfl
  rw [funext he]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (hint k))]
  exact sum_congr rfl fun k _ => integral_finsetSum _ (hint k)

theorem expansion (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (l : ℕ) (i : ℕ × ℤ) :
    B.blockCoeff v p H l i - B.blockCoeff v p 0 l i =
      ∑ k ∈ range l, ∑ j ∈ range (l - (k+1)), (B.alternating v p H).group l k j i := by
  unfold blockCoeff coeff avg BlockKernel.group
  rw [← sum_sub_distrib]
  simp only [h.expansion_word s]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem realize_one (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    {E : Finset (ℕ × ℤ)} {W : ℕ × ℤ → ℝ} {R : ℝ} {l : ℕ} {a : ℕ × ℤ → ℂ}
    (hw : ∀ i ∈ E, 0 ≤ W i)
    (hz : ∀ i ∈ E, ‖B.blockCoeff v p 0 l i‖ * W i ≤ R / 3)
    (hr : ∀ i ∈ E, ‖B.blockCoeff v p H l i - B.blockCoeff v p 0 l i - a i‖ * W i ≤ R / 3) :
    ∃ ρ : WordDensity, (∀ Q, B.Consistent ρ Q) ∧
      ∀ i ∈ E, ‖B.coeff ρ l i - a i‖ * W i ≤ 2 / 3 * R := by
  refine ⟨_, h.consistent_of_small s, fun i hi => ?_⟩
  change ‖B.blockCoeff v p H l i - a i‖ * W i ≤ _
  have he : B.blockCoeff v p H l i - a i =
      (B.blockCoeff v p H l i - B.blockCoeff v p 0 l i - a i) + B.blockCoeff v p 0 l i := by
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw i hi)).trans ?_
  rw [add_mul]
  linarith [hr i hi, hz i hi]

end Initial
end
end P61.Base
