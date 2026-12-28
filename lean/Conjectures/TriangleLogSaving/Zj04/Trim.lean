import Conjectures.TriangleLogSaving.Zj04.Base

noncomputable section
open Finset
namespace ZReg

theorem trim {K : ℕ} (P : Finset (Fin (K+1))) (T : ℝ) (hT : 0 < T)
    (hP : T/8 ≤ P.card) (f : Fin (K+1) → ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ B^2*T = 16 * ∑ p ∈ P, ‖f p‖^2 ∧
      ∃ S ⊆ P, T/16 ≤ S.card ∧ ∀ p ∈ S, ‖f p‖ ≤ B := by
  let B := Real.sqrt (16 * (∑ p ∈ P, ‖f p‖^2) / T)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have he : B^2*T = 16 * ∑ p ∈ P, ‖f p‖^2 := by
    unfold B
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hT.ne']
  let S := P.filter (fun p => ‖f p‖ ≤ B)
  have hs : S ⊆ P := filter_subset _ _
  refine ⟨B,hB,he,S,hs,?_,fun p h => (mem_filter.mp h).2⟩
  by_contra! h
  have hn : T/16 < ((P \ S).card : ℝ) := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    linarith
  have ht : (P \ S).Nonempty := by
    rw [← card_pos]
    exact_mod_cast (show (0:ℝ) < (P \ S).card by linarith)
  have hug : ((P \ S).card:ℝ)* B^2 < ∑ p ∈ P, ‖f p‖^2 := by
    calc
      _ = ∑ _ ∈ P \ S, B^2 := by simp
      _ < ∑ p ∈ P \ S, ‖f p‖^2 := by
        apply sum_lt_sum_of_nonempty ht
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
        have hh : B < ‖f p‖ := lt_of_not_ge (fun h => hp' (mem_filter.mpr ⟨hp,h⟩))
        exact pow_lt_pow_left₀ hh hB (by decide)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg B)]

theorem compress (A M r d B T : ℝ) (ha : 1 ≤ A) (hT : 0 < T)
    (hr : r = 1/(4*A)) (hm : 0 ≤ M)
    (h : M ≤ A * (2 * (2/d)^3 * B + 2 * M * r)) :
    M^2 * T ≤ (4*A*(2/d)^3)^2 * (B^2*T) := by
  have a : 0 < A := by linarith
  have hr' : 4*A*r = 1 := by rw [hr]; field_simp
  have hm' : M ≤ 4*A*(2/d)^3 * B := by
    linarith [congrArg (fun v : ℝ => v * M) hr']
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hm' 2) hT.le
end ZReg
