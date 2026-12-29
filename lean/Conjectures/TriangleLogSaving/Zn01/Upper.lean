import Conjectures.TriangleLogSaving.Zk03.SmScale
import Conjectures.TriangleLogSaving.Zk03.Lift
import Conjectures.TriangleLogSaving.Zn01.Repair
import Conjectures.TriangleLogSaving.Zn01.Spread
import Conjectures.TriangleLogSaving.Zn01.Sizes
/- Quantitative refinement of allezgavin's ZK03. -/
noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
open QuartZ
namespace LogGridSharp

theorem upperU :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    200000 * Real.log T ≤ ε*T →
    ∃ k : ℝ → ℝ, Tail T k ∧ Y T k ≤ π^2/8+ε/2 ∧ ε * (T^4*m4 k) ≤ C := by
  obtain ⟨K₀,hK₀,hs⟩ := smscale
  obtain ⟨_,_,_,_,_,_,hM,_⟩ := mode
  obtain ⟨C,hC,hc⟩ := sizesU _ _ hM hK₀
  obtain ⟨A,hA,ha⟩ := spreadU
  obtain ⟨D,hD,hg⟩ := repairU A hA
  obtain ⟨H,hH,hk⟩ := lift D hD
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), hc H hH,ha,hg] with T hT hcT haT hgT
  intro ε hε hε' hmargin
  obtain ⟨b,d,hb,hd,hbd,h⟩ := hcT ε hε hε' hmargin
  have hT0 : 0 < T := by linarith
  obtain ⟨hf,he,hp,hm,hy,hz⟩ := hs (b*T) (d*T) (by positivity) (by positivity)
  obtain ⟨hm0,h₁,h₂⟩ := h _ hm
  obtain ⟨g,hg₁,hg₂,hg₃,hg₄⟩ := hgT _ hf he (haT _ _ (by positivity) (by positivity) hbd)
  obtain ⟨k,hk₁,hk₂,hk₃⟩ := hk T hT _ g hf he hp hm0 hg₁ hg₂ hg₃ hg₄
  exact ⟨k,hk₁,h₁ _ (hk₂.trans (by gcongr)),h₂ _ (hk₃.trans (by gcongr))⟩

end LogGridSharp
