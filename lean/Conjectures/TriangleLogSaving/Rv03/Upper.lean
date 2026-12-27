import Conjectures.TriangleLogSaving.Rv03.UpperScale
import Conjectures.TriangleLogSaving.Rv03.Char

noncomputable section
namespace TriangleRv03
open Filter MeasureTheory

theorem upper_inverse :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
    ∀ (y τ : ℝ) (φ : ℕ → ℝ) (w : ℂ), y ≠ 0 → |y| ≤ 1 →
      let μ := volume.restrict (Set.Icc (0 : Fin (K+1) → ℝ) 1)
      let f := fun x => ‖w + upperBlock K y τ φ x‖ ^ (-(7/4):ℝ)
      Integrable f μ ∧
      (∫ x, f x ∂μ) ≤ C * Real.log K ^ 3 * |y| ^ (-(7/8):ℝ) := by
  obtain ⟨C,hC,N,he⟩ := upper_char
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hlog.eventually (eventually_ge_atTop 1))
  refine ⟨16 * (Upper.gridCost * C), one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le Upper.gridCost_one hC), max N N₀, ?_⟩
  intro K hk y τ φ w hy hy'
  have hf : Continuous (fun x => w + upperBlock K y τ φ x) := by
    unfold upperBlock
    fun_prop
  exact Upper.scaled hf (hN₀ K (le_of_max_le_right hk)) hC hy hy'
    (he K (le_of_max_le_left hk) y τ φ w hy hy')

end TriangleRv03
end
