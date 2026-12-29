import Conjectures.TriangleLogSaving.Zk03.Dual
import Conjectures.TriangleLogSaving.Zk03.EdgeGrid

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace QuartZ


theorem lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ y ∈ levels T, π^2/8 - ε ≤ y := by
  obtain ⟨L,hL,δ,hδ,hdual⟩ := dual ε hε
  obtain ⟨η,hη,hgrid⟩ := combine L hL δ hδ
  have hlen : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < (L:ℝ) - 1 := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ),high η hη] with T ht hT
  rintro _ ⟨f,hf,rfl⟩
  by_cases hy : Y T f ≤ π^2
  · let t := T/((L:ℝ)-1)
    apply hdual
    have h1 : 1 - 4*Y T f/((L:ℝ)-1)^2 ≤ cf f t := by
      convert cfLow hf t using 1
      unfold t Y
      rw [div_pow]
      ring
    refine h1.trans (hgrid f hf.2.1 t ?_)
    intro k hk
    apply hT f hf hy
    have hkk : (L:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (show L ≤ k+1 by omega)
    rw [show (k:ℝ)*t = k*T/((L:ℝ)-1) by unfold t; ring,le_div_iff₀ hden]
    nlinarith
  · linarith [sq_nonneg π]


end QuartZ
