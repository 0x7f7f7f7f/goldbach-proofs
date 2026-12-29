import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleSpin
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleCharacter
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleNear

/-! The comparison of the given data with their normalization. -/

noncomputable section
namespace TJ.Raw

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

theorem bridge : Bridge R R.setup where
  H := rfl
  q := rfl
  ord := rfl
  α := rfl
  z := rfl
  s := rfl
  par := R.setup_par
  un := R.setup_un
  upper := R.setup_upper
  spin := R.setup_spin
  xi := R.setup_xi
  entry := R.setup_entry
  near := R.setup_near
  near' := R.setup_near'
  iso := R.Φ_isotropic

theorem exists_setup : ∃ D : Setup k G n, Bridge R D := ⟨R.setup, R.bridge⟩

end TJ.Raw
