import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleSetup

/-! Taking the smallest of the finitely many rescaled radii gives
uniform bounds in both directions for the entrywise neighborhoods. -/

noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

omit [Group G] in
private lemma near_mul (A B : G → M k n) (t : I n → I n → k)
    (ht : ∀ i j, t i j ≠ 0)
    (h : ∀ a i j, (B a - 1) i j = (A a - 1) i j * t i j)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, (∀ i j, ‖(A a - 1) i j‖ < δ) →
      ∀ i j, ‖(B a - 1) i j‖ < ε := by
  let r := fun p : I n × I n => ε / ‖t p.1 p.2‖
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ r
    ⟨(Inert.z, Inert.z), Finset.mem_univ _⟩
  refine ⟨r p, div_pos hε (norm_pos_iff.mpr (ht _ _)), ?_⟩
  intro a ha i j
  rw [h, norm_mul]
  exact (lt_div_iff₀ (norm_pos_iff.mpr (ht i j))).mp
    ((ha i j).trans_le (hp (i,j) (Finset.mem_univ _)))

lemma setup_diff (a : G) (i j : I n) :
    (R.setup.g a - 1) i j = (R.g a - 1) i j * ((R.coeff i)⁻¹ * R.coeff j) := by
  change (R.C (R.g a) - 1) i j = _
  have h : R.C (R.g a - 1) = R.C (R.g a) - 1 := by rw [map_sub, map_one]
  rw [← h, R.C_entry, mul_comm (R.coeff i)⁻¹, mul_assoc]

theorem setup_near' (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, R.near a δ → R.setup.near a ε :=
  near_mul R.g R.setup.g (fun i j => (R.coeff i)⁻¹ * R.coeff j)
    (fun i j => mul_ne_zero (inv_ne_zero (R.coeff_ne i)) (R.coeff_ne j)) R.setup_diff ε hε

theorem setup_near (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, R.setup.near a δ → R.near a ε := by
  have ht (i j) : (R.coeff i)⁻¹ * R.coeff j ≠ 0 :=
    mul_ne_zero (inv_ne_zero (R.coeff_ne i)) (R.coeff_ne j)
  refine near_mul R.setup.g R.g (fun i j => ((R.coeff i)⁻¹ * R.coeff j)⁻¹)
    (fun i j => inv_ne_zero (ht i j)) ?_ ε hε
  intro a i j
  rw [R.setup_diff, mul_assoc, mul_inv_cancel₀ (ht i j), mul_one]

end TJ.Raw
