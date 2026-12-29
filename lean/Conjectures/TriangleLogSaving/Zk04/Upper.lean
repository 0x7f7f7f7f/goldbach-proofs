import Conjectures.TriangleLogSaving.Zk04.Budget
import Conjectures.TriangleLogSaving.Zk04.Notch
import Conjectures.TriangleLogSaving.Zk04.Suppress
import Conjectures.TriangleLogSaving.Zk04.Inverse
import Conjectures.TriangleLogSaving.Zk04.Saddle
import Conjectures.TriangleLogSaving.Zk04.Buffer
import Conjectures.TriangleLogSaving.Zk04.Normalize

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace Causal


private lemma gen_ok {T : ℝ} (hT : 10 ≤ T) {n : ℕ} {B : ℂ → ℂ}
    (ha : analyticLeft B) (hr : realLeft B) :
    analyticLeft (fun z => (B z - 1)*gen T n z) ∧
      realLeft (fun z => (B z - 1)*gen T n z) := by
  constructor
  · intro z hz
    have hn : (T:ℂ)-z ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith)
    apply ((ha z hz).sub analyticAt_const).mul
    exact (analyticAt_const.div (analyticAt_const.sub analyticAt_id) hn).pow _
  · intro z hz
    simp only [hr z hz]
    simp only [gen,star_mul,star_sub,star_one,star_pow,star_div₀,Complex.star_def,
      Complex.conj_ofReal]
    exact mul_comm _ _

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∃ v ∈ values T, T*v ≤ C*Real.log T := by
  obtain ⟨D,hD,hd⟩ := budget
  obtain ⟨A,hA,h⟩ := suppress D hD
  refine ⟨1000*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (10000:ℝ),hd,h] with T hT hd' h'
  have hT' : 10 ≤ T := by linarith
  obtain ⟨n,hn,hn',hna,hs⟩ := h'
  obtain ⟨B,ha,hr,hzero,hB⟩ := notch T hT' D hD hd'
  obtain ⟨ha',hr'⟩ := gen_ok (n := n) hT' ha hr
  obtain ⟨g,hg,hp,hl,hbound⟩ := inverse T hT' n hn _ ha' hr' (hs B hB)
  obtain ⟨hh,hph,he,hgap,hfront,hq⟩ := saddle T hT n hn hn' g hg hp hbound
  obtain ⟨f,hf,hf',hf₀,hf₁⟩ := buffer T hT n hn hn' _ hh hph he hgap hfront
  obtain ⟨v,hv,hv'⟩ := normalize T hT n hn hn' B ha hzero (fun z hz => (hB z hz).2) f hf hf' hf₀
    (fun z hz => by rw [hf₁ z hz,hq z hz,hl z hz];ring)
  exact ⟨v,hv,hv'.trans (by linarith)⟩

end Causal
