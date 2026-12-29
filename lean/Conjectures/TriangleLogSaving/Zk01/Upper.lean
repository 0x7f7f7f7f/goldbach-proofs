import Conjectures.TriangleLogSaving.Zk01.Primal
import Conjectures.TriangleLogSaving.Zk01.Scale
import Conjectures.TriangleLogSaving.Zk01.Spread
import Conjectures.TriangleLogSaving.Zk01.Repair
import Conjectures.TriangleLogSaving.Zk01.Lift

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace SharpZ


theorem upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∃ y ∈ levels T, y ≤ π^2/8 + ε := by
  obtain ⟨b,hb,hb',hp⟩ := primal ε hε
  let r := (1+2*b)/2
  have hr : 0 < r := by unfold r; positivity
  have hbr : 2*b < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨C,hC,hs⟩ := spread b r hb hbr hr'
  obtain ⟨D,hD,hd⟩ := repair r hr hr' C hC
  obtain ⟨H,hH,hl⟩ := lift D hD
  have hM : 0 < (∫ x, K x) := mode.2.2.2.2.2.2.1
  filter_upwards [eventually_ge_atTop (2:ℝ),hp (∫ x, K x) H hM hH] with T ht htop
  have ht' : 0 < T := by linarith
  obtain ⟨hf,he,hn,hlo,hup⟩ := scale (b*T) (by positivity)
  obtain ⟨g,hg,hsym,habs,hkill⟩ := hd T ht _ hf he (hs T ht)
  have hpos := (htop _ 0 hlo).1
  obtain ⟨k,hk,hc⟩ := hl T ht _ _ hf he hn hpos hg hsym habs hkill
  exact ⟨Y T k,⟨k,hk,rfl⟩,(htop _ (cost k-1) hlo).2
    (hc.trans (add_le_add_left hup _))⟩

end SharpZ
