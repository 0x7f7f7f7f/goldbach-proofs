import Conjectures.TriangleLogSaving.Zk03.Lower
import Conjectures.TriangleLogSaving.Zk03.SharpEdge
import Conjectures.TriangleLogSaving.Zk03.Upper
import Conjectures.TriangleLogSaving.Zk03.Sizes

theorem Conjectures.TriangleLogSaving.Zk03 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let V := fun f : ℝ → ℝ => ∫ x : ℝ, Real.cosh (x/2) * f x
let tail := fun (T : ℝ) f =>
 fast f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kill f s
let Y := fun (T : ℝ) f => T^2*(V f - 1)
let levels := fun T : ℝ => {y : ℝ | ∃ f, tail T f ∧ Y T f = y}
∃ c C ε₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < ε₀ ∧
∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
let Q := {m : ℝ | ∃ f, tail T f ∧ Y T f ≤ b + ε ∧
 m = T^4 * (∫ x : ℝ, x^4 * f x)}
Q.Nonempty ∧ ∃ M : ℝ, IsGLB Q M ∧ c ≤ ε*M ∧ ε*M ≤ C) := by
  classical
  intro zero J kill sym prob fast V tail Y levels
  obtain ⟨C,hC,h⟩ := QuartZ.upper QuartZ.sizes
  refine ⟨1/4096,max C 1,1/1000,by norm_num,
    le_trans (by norm_num) (le_max_right _ _), by norm_num,?_⟩
  intro ε hε hε'
  obtain ⟨T₀,h₀⟩ := Filter.eventually_atTop.1
    (((QuartZ.lower (ε/2) (by positivity)).and
      (QuartZ.sharp_edge ε hε hε')).and (h ε hε (by linarith)))
  refine ⟨max 2 T₀,le_max_left _ _,?_⟩
  intro T hT
  obtain ⟨⟨hl,hs⟩,f,hf,hfy,hfm⟩ := h₀ T ((le_max_right _ _).trans hT)
  let b := sInf (QuartZ.levels T)
  have hy : QuartZ.Y T f ∈ QuartZ.levels T := ⟨f,hf,rfl⟩
  have hn : (QuartZ.levels T).Nonempty := ⟨_,hy⟩
  have hb : IsGLB (QuartZ.levels T) b := isGLB_csInf hn ⟨Real.pi^2/8-ε/2,fun _ ha => hl _ ha⟩
  have hb' : Real.pi^2/8-ε/2 ≤ b := hb.2 (show Real.pi^2/8-ε/2 ∈ lowerBounds (QuartZ.levels T) from fun _ ha => hl _ ha)
  have hb'' : b ≤ Real.pi^2/8+ε/2 := (hb.1 hy).trans hfy
  refine ⟨b,hn,hb,?_⟩
  have hm : T^4 * QuartZ.m4 f ∈ QuartZ.Q T b ε := ⟨f,hf,by linarith,rfl⟩
  have hQ : (QuartZ.Q T b ε).Nonempty := ⟨_,hm⟩
  have hlow : 1/4096/ε ∈ lowerBounds (QuartZ.Q T b ε) := by
    rintro _ ⟨g,hg,hgy,rfl⟩
    rw [div_le_iff₀ hε,mul_comm]
    exact hs g hg (by linarith)
  have hM := isGLB_csInf hQ ⟨_,hlow⟩
  refine ⟨hQ,_,hM,?_,?_⟩
  · have hh := (div_le_iff₀ hε).mp (hM.2 hlow)
    rwa [mul_comm] at hh
  · exact (mul_le_mul_of_nonneg_left (hM.1 hm) hε.le).trans
      (hfm.trans (le_max_left _ _))
