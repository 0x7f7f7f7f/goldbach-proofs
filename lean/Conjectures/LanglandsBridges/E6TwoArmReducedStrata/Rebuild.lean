import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Reconstruction
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.InputC
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ChartC
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ForwardData

noncomputable section
open scoped Classical
namespace ETS

theorem chart_right {k : Type} [Field k] [CharP k 2] {a b s : ℕ}
    (ha : b ≤ a) (hl : lo b ≤ s) (hs : s ≤ 2*b)
    (hshort : ∀ f : Coord k, f ∈ locus (short a b) ↔ supp (short a b) f ∧
      good a b (coX (short a b) f) (coW (short a b) f) (coZ (short a b) f))
    {p : Par k} (hp : p ∈ target a b s) :
    back a b s p ∈ stratum a b s ∧ forward a b s (back a b s p) = p := by
  obtain ⟨hu, hv, hcompat, hsm, hpi, he, hshift⟩ := inC_spec ha hl hs hp
  obtain ⟨hx, hw, hr, hg, hc⟩ := constructC ha hu hv hcompat hsm hpi he
  obtain ⟨hX, hW, hR⟩ := encode_read hx hw hr
  have hf : back a b s p ∈ locus (short a b) := by
    refine (hshort _).mpr ⟨encode_supp hx hw hr, ?_⟩
    rw [back, hX, hW, hR]
    exact hg
  have hu' : coX (short a b) (back a b s p) 0 = inX a p := by
    rw [back, hX]
    exact (inX_small a p).trunc_eq
  have hy' : coX (short a b) (back a b s p) 4 = inY a p := by
    rw [back, hX]
    exact (inY_small a p).trunc_eq
  have hv' : coZ (short a b) (back a b s p) 0 = inR a b p := by
    rw [back, hR]
    exact (inR_small a b p).trunc_eq
  have hz' : coZ (short a b) (back a b s p) 4 = inZ a b p := by
    rw [back, hR]
    exact (inZ_small a b p).trunc_eq
  have hc' : outC a b (back a b s p) = inC a b s p := by
    dsimp only [outC]
    rw [hu', hy', hv', hz', back, hW]
    exact hc
  refine forward_eq hs hp hf hu' hy' hv' hz' ?_
  rw [outB, hc']
  exact hshift

end ETS
