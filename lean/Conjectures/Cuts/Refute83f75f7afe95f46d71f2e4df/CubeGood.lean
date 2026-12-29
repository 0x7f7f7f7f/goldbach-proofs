import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeStable

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Fix the divisor at the origin and sum over the other three positions. -/
def corr (ρ : ZMod P → ℝ) (t : ℕ) (S : Finset ℕ) (i j : ZMod P) :=
  𝔼 x : ZMod P, face ρ i j x * four (atom t) (combo S) (combo S) (combo S) i j x

theorem corr_expand (ρ : ZMod P → ℝ) (t : ℕ) (S : Finset ℕ) (i j : ZMod P) :
    corr ρ t S i j = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
      𝔼 x : ZMod P, face ρ i j x * aligned t u v w i j x := by
  unfold corr
  simp only [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp only [aligned, four, combo, ← sum_mul, ← mul_sum]

theorem sum3_abs (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) {a : ℝ}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, |f u v w| ≤ a) :
    |∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w| ≤ (S.card:ℝ)^3 * a := by
  calc
    _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, ∑ _ ∈ S, a := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro u hu
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro v hv
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hf u hu v hv))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem corr_good {Y d t : ℕ} {D : Finset ℕ} (h : Family Y d D) (ht : t ∈ D)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (i j : ZMod P) :
    |corr ρ t (good D t) i j| ≤ 408 * Z^5 * (d:ℝ)^7 / P := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hc : ((good D t).card:ℝ) ≤ d := by
    exact_mod_cast (card_le_card (good_sub D t)).trans h.card_le
  rw [corr_expand]
  refine (sum3_abs _ _ (fun _ hu _ hv _ hw => weighted_good h ht hu hv hw hZ hρ hρ' i j)).trans ?_
  calc
    _ ≤ (d:ℝ)^3 * (408 * Z^5 * (d:ℝ)^4 / P) := by gcongr
    _ = _ := by ring

/-- Recover the four copies of the original sum from the fixed-origin pieces. -/
theorem face_sum (ρ : ZMod P → ℝ) (D : Finset ℕ) (i j : ZMod P) :
    (𝔼 x : ZMod P, face (fun y => ρ y * combo D y) i j x) =
      ∑ t ∈ D, corr ρ t D i j := by
  unfold corr
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp only [face, four, ← mul_sum, ← sum_mul, combo]
  ring

end Cube
end EG02
