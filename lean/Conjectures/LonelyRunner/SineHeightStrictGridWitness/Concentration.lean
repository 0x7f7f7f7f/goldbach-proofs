import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Defs

open Finset FiniteSpeed
noncomputable section
namespace SGrid

theorem concentrate {n B : ℕ} (v : Fin n → ℕ) (x : Fin n → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (av : ∀ (f : Fin n → ℝ → ℝ) (r : Fin n → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, spec B (f i) (r i)) →
      (Q : ℝ) * ∏ i, r i ≤ ∑ j ∈ range Q, ∏ i, f i (y v x Q j i))
    (t C : ℝ) (hc : (n:ℝ) * (1-C) < 1-t) (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ z, 0 ≤ f z) (hs : spec B f r)
    (ht : spec B (fun z => (Real.cos (2 * Real.pi * z) - C) * f z) 0) :
    ∃ j ∈ range Q, ∀ i, t < Real.cos (2 * Real.pi * y v x Q j i) := by
  let W (j : ℕ) := ∏ i, f (y v x Q j i)
  let d (j : ℕ) (i : Fin n) := Real.cos (2 * Real.pi * y v x Q j i) - C
  have posW : 0 < ∑ j ∈ range Q, W j := by
    have p := av (fun _ => f) (fun _ => r) (fun _ => hr.le) (fun _ => hs)
    exact lt_of_lt_of_le (by positivity) p
  have yes (k : Fin n) : 0 ≤ ∑ j ∈ range Q, d j k * W j := by
    let F : Fin n → ℝ → ℝ := fun i z =>
      (if k = i then Real.cos (2 * Real.pi * z) - C else 1) * f z
    let R : Fin n → ℝ := fun i => if k = i then 0 else r
    have hn : ∀ i, 0 ≤ R i := by
      intro i
      unfold R
      split <;> positivity
    have hp : ∀ i, spec B (F i) (R i) := by
      intro i
      by_cases hi : k = i
      · simpa only [F, R, ite_eq_left hi] using ht
      · simpa only [F, R, ite_eq_right hi, one_mul] using hs
    have h := le_trans (mul_nonneg (Nat.cast_nonneg Q) (prod_nonneg (fun i _ => hn i))) (av F R hn hp)
    simp only [F, prod_mul_distrib] at h
    simpa [W, d] using h
  by_contra! h
  have non : 0 ≤ ∑ j ∈ range Q, (∑ i, d j i) * W j := by
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_nonneg fun k _ => yes k
  have upper : (∑ j ∈ range Q, (∑ i, d j i) * W j) ≤
      ((n:ℝ) * (1-C) - (1-t)) * ∑ j ∈ range Q, W j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (prod_nonneg (fun i _ => hf _))
    obtain ⟨k,hk⟩ := h j hj
    have hsum : 1-t ≤ ∑ i, (1 - Real.cos (2 * Real.pi * y v x Q j i)) := by
      exact le_trans (sub_le_sub_left hk 1) (single_le_sum
        (f := fun i => 1 - Real.cos (2 * Real.pi * y v x Q j i))
        (fun i _ => sub_nonneg.mpr (Real.cos_le_one _)) (mem_univ k))
    simp only [d, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum ⊢
    linarith
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr hc) posW).not_ge (non.trans upper)

end SGrid
