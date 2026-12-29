import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Coordinates
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Derivation
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Cells
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Invariant

namespace Loop
open RankOne QME

theorem internal (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    (r₀ : PowerSeries k) (hr : PowerSeries.coeff 1 r₀ ≠ 0) : goal k (ι k r₀) := by
  obtain ⟨s,hs⟩ := splitting r₀ hr
  have hreg : pole k 0 (ι k r₀) := pole0_ι _
  have hp := rep s hreg hs (mid_cells _) (psi_cells _)
  have hfull := pass_iff r₀ hr s
  have hlg := reg_log _ hreg s
  generalize ι k r₀ = r at hp hfull hlg ⊢
  unfold goal
  generalize mid r = mid' at hp ⊢
  refine ⟨hp.1,hp.2,?_⟩
  intro der hd w hw
  have ht := hfull w hw
  exact ⟨ht,fun h => hlg der hd w hw (ht.mp h)⟩

end Loop
