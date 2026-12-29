import Conjectures.TriangleLogSaving.Zk03.SmScale
import Conjectures.TriangleLogSaving.Zk03.SmSpread
import Conjectures.TriangleLogSaving.Zk03.Lift
import Conjectures.TriangleLogSaving.Zk03.Repair

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace QuartZ


theorem upper (sizes : ∀ (M K₀ : ℝ)  , 0 < M → 0 < K₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ 2*b+2*d < 1 ∧ ∀ H : ℝ, 0 < H →
    ∀ᶠ T : ℝ in atTop, ∀ m : ℝ,
      (1 - π^2/(4*(b*T)^2) - π^2*(d*T)^2/(b*T)^2)*(M/(b*T)) ≤ m →
      0 < m ∧
      (∀ y : ℝ, y*m ≤ (π^2/(32*(b*T)^2))*(M/(b*T))+H/T^6 → T^2*y ≤ π^2/8+ε/2) ∧
      (∀ z : ℝ, z*m ≤ K₀/((b*T)^4*(d*T))+H/T^6 → ε*(T^4*z) ≤ C)) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ᶠ T : ℝ in atTop, ∃ k : ℝ → ℝ, Tail T k ∧ Y T k ≤ π^2/8+ε/2 ∧
      ε * (T^4*m4 k) ≤ C := by
  obtain ⟨K₀,hK₀,hs⟩ := smscale
  obtain ⟨_,_,_,_,_,_,hM,_⟩ := mode
  obtain ⟨C,hC,hc⟩ := sizes _ _ hM hK₀
  refine ⟨C,hC,?_⟩
  intro ε hε hε'
  obtain ⟨b,d,hb,hd,hbd,hsize⟩ := hc ε hε hε'
  let r := (1+(2*b+2*d))/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by unfold r; linarith
  have hbr : 2*b+2*d < r := by unfold r; linarith
  obtain ⟨A,hA,ha⟩ := smspread b d r hb hd hbr hr'
  obtain ⟨D,hD,hg⟩ := repair r hr hr' A hA
  obtain ⟨H,hH,hk⟩ := lift D hD
  filter_upwards [eventually_ge_atTop (2:ℝ), hsize H hH] with T hT h
  have hT0 : 0 < T := by linarith
  obtain ⟨hf,he,hp,hm,hy,hz⟩ := hs (b*T) (d*T) (by positivity) (by positivity)
  obtain ⟨hm0,h₁,h₂⟩ := h _ hm
  obtain ⟨g,hg₁,hg₂,hg₃,hg₄⟩ := hg T hT _ hf he (ha T hT)
  obtain ⟨k,hk₁,hk₂,hk₃⟩ := hk T hT _ g hf he hp hm0 hg₁ hg₂ hg₃ hg₄
  exact ⟨k,hk₁,h₁ _ (hk₂.trans (by gcongr)),h₂ _ (hk₃.trans (by gcongr))⟩

end QuartZ
