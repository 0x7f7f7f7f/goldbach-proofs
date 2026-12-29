import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Regular
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Represents
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.OrbitSum

noncomputable section
open scoped Classical
namespace MCV

theorem saturates_of_den {c : Cub ℚ} (hd : DualPower c)
    (q : Func) (hq : q ∈ cubicAlg c) (hne : ∃ A : Mat ℚ, A.det ≠ 0 ∧ q A ≠ 0)
    (ht : ∀ U : Mat ℚ, U.det ≠ 0 →
      (fun A => q (U*A)) ∈ cubicAlg c ∧ Denom c (fun A => q (U*A))) :
    Saturates c := by
  have ho := orbit_sum (represents_of_mem hq) hne
  apply along.one
  change along c (fun _ : (Mat ℚ)ˣ => (1 : ℚ))
  generalize (fun _ : (Mat ℚ)ˣ => (1 : ℚ)) = v at ho ⊢
  induction ho using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, V, hU, hV, rfl⟩ := hf
    exact along.pair hd ((ht U hU).2.bounded (ht U hU).1) (ht V hV).1
  | zero =>
    have hi : (1 : Mat ℚ).det ≠ 0 := by simp
    have h := along.pair hd ((ht 1 hi).2.bounded (ht 1 hi).1) (ht 1 hi).1
    simpa only [zero_smul] using h.smul 0
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact hf.smul a

end MCV
