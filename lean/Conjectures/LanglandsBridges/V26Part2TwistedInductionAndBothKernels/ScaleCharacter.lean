import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleSetup

/-! The original linear form vanishes on all coordinates outside
the three selected entries. Taking the middle projection therefore
has no effect on the character. -/

noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

lemma L_sum (x : Inert.P k n) : R.L x = ∑ i, x i * R.L (std i) := by
  have he : (∑ i, x i • (std i : Inert.P k n)) = x := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul, std_ap]
  calc
    R.L x = R.L (∑ i, x i • std i) := congrArg R.L he.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

lemma L_off (i : I n) (h : grade n n i ≠ n) : R.L (std i) = 0 := by
  have hn := R.hn
  rcases i with i | i | ⟨⟩
  · apply (R.htail i _).1
    rintro rfl
    apply h
    change min (2*n-1) n = n
    omega
  · apply (R.htail i _).2
    rintro rfl
    apply h
    change 2*n - min (2*n-1) n = n
    omega
  · exact (h rfl).elim

lemma L_mid_val (x : Inert.P k n) : R.L (mid x) = R.L x := by
  rw [R.L_sum, R.L_sum x]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : grade n n i = n
  · rw [mid, ite_eq_left h]
  · rw [R.L_off i h, mul_zero, mul_zero]

lemma g₁_column (a : G) (i : J n) :
    (fun j => R.g₁ a j (f i)) = R.Φ (fun j => R.g a j (f i)) := by
  funext j
  rw [R.g₁_apply, R.C_entry, R.Φ_apply]
  exact mul_one _

theorem setup_xi (a : G) : R.setup.xi a = R.ζ a := by
  change Inert.ζ R.hn R.g₁ R.ψ R.L₁ (fun _ => 1) a = _
  unfold Inert.ζ ζ
  rw [R.g₁_column, R.Φ_mid, R.L₁_Φ, R.L_mid_val]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul]
  exact R.setup_entry a _ _

end TJ.Raw
