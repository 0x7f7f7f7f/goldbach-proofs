import Conjectures.TriangleLogSaving.Ec03.Plentiful
import Conjectures.TriangleLogSaving.Ec03.Cost

open Finset Real
noncomputable section
namespace EC03

theorem complete :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
      ∀ u v : ℕ → ℝ, δ*n ≤ ∑ e ∈ unitEdges n, cost n u v e := by
  refine ⟨1/16,by norm_num,?_⟩
  intro N
  obtain ⟨n,hn,he,_,hl,A,hd,hr,hc⟩ := plentiful N
  refine ⟨n,hn,he,?_⟩
  intro u v
  refine le_trans ?_ (cost_lower (by omega : 0 < n) hl A hd hr u v)
  linarith only [hc]

end EC03
