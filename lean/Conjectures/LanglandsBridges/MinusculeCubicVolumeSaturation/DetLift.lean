import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Block
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.OrbitProject

noncomputable section
open scoped Classical
open Matrix
namespace MCV

private theorem lift_character {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : StarAct ι) (x u : ι → ℚ) (h : ℕ)
    (hu : ∀ A : Mat ℚ, u ⬝ᵥ (r.ρ A *ᵥ x) = A.det ^ h) :
    ∃ z : ι → ℚ, z ⬝ᵥ x = 1 ∧ ∀ A : Mat ℚ, A.det ≠ 0 →
      (r.ρ A).transpose *ᵥ z = A.det ^ h • z := by
  obtain ⟨z, hz, hproj⟩ := orbit_split r x u
  have hzA (A : Mat ℚ) (ha : A.det ≠ 0) : z ⬝ᵥ (r.ρ A *ᵥ x) = A.det ^ h :=
    (hproj _ (orb_mul r x (mem_orb r x) A ha)).symm.trans (hu A)
  refine ⟨z, ?_, ?_⟩
  · simpa only [r.one, one_mulVec, det_one, one_pow] using hzA 1 (by simp)
  · intro A ha
    apply orbit_ext r x
    · rw [← r.trans]
      exact orb_mul r x hz A.transpose (by rwa [det_transpose])
    · exact (orb r x).smul_mem _ hz
    · intro B hb
      have hab : (A * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero ha hb
      rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← r.mul, hzA _ hab,
        det_mul, mul_pow, smul_dotProduct, smul_eq_mul, hzA _ hb]

theorem det_lift {c : Cub ℚ} {n h : ℕ} (u : Slots n → ℚ)
    (hu : ∀ A : Mat ℚ, u ⬝ᵥ tower n (push A c) = A.det ^ h) :
    ∃ z : Slots n → ℚ, z ⬝ᵥ tower n c = 1 ∧ ∀ A : Mat ℚ, A.det ≠ 0 →
      (block n A).transpose *ᵥ z = A.det ^ h • z := by
  refine lift_character (blockAct n) (tower n c) u h ?_
  intro A
  change u ⬝ᵥ (block n A *ᵥ tower n c) = _
  rw [block_mul_tower, hu]

end MCV
