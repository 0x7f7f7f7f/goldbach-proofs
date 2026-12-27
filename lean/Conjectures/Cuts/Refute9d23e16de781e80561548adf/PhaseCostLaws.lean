import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseCostFirst
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModPacket

namespace P61.Base.PhaseCost

theorem large_laws (A₀ : ℝ) : ∃ B : Base, A₀ ≤ B.α ∧ B.DensityLaws := by
  apply laws_of_products A₀
  intro P T B j hf ht hH hs hT hM hd hr H₀ A s hh g G i t hg hsu k u b d
  exact Seed.First.packet_product (t := t) hf ht hH hs hT hM hd hr s hh hg hsu u b d

theorem exists_laws : ∃ B : Base, B.DensityLaws := by
  obtain ⟨B, _, h⟩ := large_laws 0
  exact ⟨B, h⟩

end P61.Base.PhaseCost
