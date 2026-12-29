import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ForwardData
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ChartC
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.InputC
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Consequences
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Reconstruction

noncomputable section
open scoped Classical
namespace ETS

theorem chart_left {k : Type} [Field k] [CharP k 2] {a b s : ℕ}
    (ha : b ≤ a) (hs : s ≤ 2*b)
    (hshort : ∀ f : Coord k, f ∈ locus (short a b) ↔ supp (short a b) f ∧
      good a b (coX (short a b) f) (coW (short a b) f) (coZ (short a b) f))
    {f : Coord k} (hf : f ∈ stratum a b s) :
    lo b ≤ s ∧ forward a b s f ∈ target a b s ∧ back a b s (forward a b s f) = f := by
  obtain ⟨hmem, hlead⟩ := (stratum_iff hs f).mp hf
  obtain ⟨hsupp, hgood⟩ := (hshort f).mp hmem
  obtain ⟨hx, hw, hr⟩ := hsupp.valid
  obtain ⟨hxt, hrt, hu, hv, hcomp, hsm, hpi, he, hwt⟩ := recoverC ha hx hw hr hgood
  obtain ⟨hl, hd⟩ := ord_forced ha hu hv hcomp he hs hlead
  obtain ⟨hp, hX, hY, hR, hZ, hH⟩ := forward_spec hs hf hsm hd
  have hC : inC a b s (forward a b s f) = outC a b f := by
    refine inC_unique hs hp ?_ hsm ?_ ?_ hH
    · rw [hX, hY]
      exact hu
    · rw [hX, hY, hR, hZ]
      exact hpi
    · rw [hX, hY, hR, hZ]
      exact he
  refine ⟨hl, hp, ?_⟩
  rw [back, hC, hX, hY, hR, hZ, ← hxt, ← hrt]
  exact (congrArg (fun w => encode (coX (short a b) f) w (coZ (short a b) f))
    hwt.symm).trans (encode_inv hsupp)

end ETS
