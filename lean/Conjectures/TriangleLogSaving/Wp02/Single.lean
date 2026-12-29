import Conjectures.TriangleLogSaving.Wp02.Weak

noncomputable section
namespace WLo

private lemma singleTerm {L t : ℝ} (hl : 0 ≤ L) (ht : 0 < t)
    (j : ℕ) (hj : t < L^2 / Y j) :
    1 ≤ (3/4:ℝ)^j * (L / Real.sqrt t) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hj.le.trans ?_⟩
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold Y
  rw [← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma sumSingle (s : Finset ℕ) : (∑ j ∈ s, (3/4:ℝ)^j) ≤ 4 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  refine (h.summable.sum_le_tsum s (fun _ _ => by positivity)).trans ?_
  rw [h.tsum_eq]
  norm_num

theorem singleDecay :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 16 ≤ X →
      Wk (Real.log X) (J X) (fun j => (Real.log X)^2 / Y j) C := by
  refine ⟨4, by norm_num, ?_⟩
  intro X hX t ht
  have hl := Real.log_nonneg (show 1 ≤ X by linarith)
  let s := (J X).filter fun j => t < (Real.log X)^2 / Y j
  change (s.card:ℝ) ≤ _
  calc
    _ = ∑ _j ∈ s, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ s, (3/4:ℝ)^j * (Real.log X / Real.sqrt t) :=
      Finset.sum_le_sum fun j hj => singleTerm hl ht j (Finset.mem_filter.mp hj).2
    _ ≤ 4 * (Real.log X / Real.sqrt t) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sumSingle s) (by positivity)
    _ ≤ 4 * D (Real.log X) t :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)

end WLo
