import Mathlib

noncomputable section
open Finset Matrix
open scoped Classical
namespace JumpMax

theorem best (p r h : ℕ) [Fact p.Prime] (B : Fin h → Fin r → ℚ_[p]) :
    let w : Fin h ⊕ Fin r → Fin r → ℚ_[p] := Sum.elim B (fun i => Pi.single i 1)
    let mat := fun f : Fin r → Fin h ⊕ Fin r => Matrix.of (w ∘ f)
    ∃ f, (mat f).det ≠ 0 ∧ (∀ g, ‖(mat g).det‖ ≤ ‖(mat f).det‖) ∧
      ∀ i j, ‖((w i) ᵥ* (mat f)⁻¹) j‖ ≤ 1 := by
  intro w mat
  have hid : mat Sum.inr = 1 := by
    ext i j
    change (Pi.single i (1 : ℚ_[p]) : Fin r → ℚ_[p]) j = (1 : Matrix (Fin r) (Fin r) ℚ_[p]) i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  obtain ⟨f, _, hf⟩ := univ.exists_max_image (fun g => ‖(mat g).det‖)
    ⟨Sum.inr, mem_univ _⟩
  have hp : 0 < ‖(mat f).det‖ := by
    apply lt_of_lt_of_le _ (hf Sum.inr (mem_univ _))
    simp [hid]
  have hn := norm_pos_iff.mp hp
  refine ⟨f, hn, fun g => hf g (mem_univ _), ?_⟩
  intro i j
  have hu : mat (Function.update f j i) = (mat f).updateRow j (w i) := by
    ext k l
    by_cases hk : k = j <;> simp [mat, updateRow_apply, hk]
  have hd := det_updateRow_sum (mat f) j (w i ᵥ* (mat f)⁻¹)
  rw [← vecMul_eq_sum, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
    vecMul_one, smul_eq_mul] at hd
  have hle := hf (Function.update f j i) (mem_univ _)
  rw [hu, hd, norm_mul] at hle
  exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [one_mul] using hle)

end JumpMax
