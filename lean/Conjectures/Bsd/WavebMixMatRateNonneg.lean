import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixMatRateNonneg : (∀ (X Y : Conjectures.Bsd.MegaC14C15.Mold) (A Bm : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y) (D : ℕ), 0 ≤ Conjectures.Bsd.MegaC14C15.Mold.Mat.rate A D ∧ Conjectures.Bsd.MegaC14C15.Mold.Mat.rate (0 : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y) D = 0 ∧ (1 ≤ D → Conjectures.Bsd.MegaC14C15.Mold.Mat.rate A D ≤ ((A D).rank : ℝ)) ∧ ((A D).rank ≤ (Bm D).rank → Conjectures.Bsd.MegaC14C15.Mold.Mat.rate A D ≤ Conjectures.Bsd.MegaC14C15.Mold.Mat.rate Bm D)) := by
  intro X Y A B D
  unfold Conjectures.Bsd.MegaC14C15.Mold.Mat.rate Conjectures.Bsd.MegaC14C15.Budget.dsq
  refine ⟨by positivity, by simp, fun h => ?_, fun h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)⟩
  exact div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast h)))
