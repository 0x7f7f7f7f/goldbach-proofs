import Conjectures.TriangleLogSaving.Zn01.Upper
import Conjectures.TriangleLogSaving.Zn01.Lower

theorem Conjectures.TriangleLogSaving.Zn01 : (open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ MeasureTheory.Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let V := fun f : ℝ → ℝ => ∫ x : ℝ, Real.cosh (x/2) * f x
let tail := fun (T : ℝ) f =>
 fast f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kill f s
let Y := fun (T : ℝ) f => T^2*(V f - 1)
let levels := fun T : ℝ => {y : ℝ | ∃ f, tail T f ∧ Y T f = y}
∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
|b - Real.pi^2/8| ≤ C*Real.log T/T) := by
  classical
  intro zero J kill sym prob fast V tail Y levels
  obtain ⟨_,_,h⟩ := LogGridSharp.upperU
  obtain ⟨T₀,h₀⟩ := Filter.eventually_atTop.1 (h.and
    ((Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (10^52:ℝ))).and
      (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/200000 by norm_num))))
  refine ⟨100000,by norm_num,max 100 T₀,le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro T hT
  have ht := (le_max_left _ _).trans hT
  have hp : 0 < T := by linarith
  obtain ⟨hup,hl,hb⟩ := h₀ T ((le_max_right _ _).trans hT)
  have hlog : 0 < Real.log T := by linarith
  rw [Real.norm_eq_abs, abs_of_pos hlog, id_eq, Real.norm_eq_abs, abs_of_pos hp] at hb
  have hsmall : 200000 * Real.log T ≤ T := by linarith
  obtain ⟨k,hk,hky,_⟩ := hup (200000*Real.log T/T) (by positivity)
    ((div_le_one hp).mpr hsmall) (by rw [div_mul_cancel₀ _ hp.ne'])
  have hh : QuartZ.Y T k ∈ QuartZ.levels T := ⟨k,hk,rfl⟩
  have hn : (QuartZ.levels T).Nonempty := ⟨_,hh⟩
  have hlow : Real.pi^2/8-100000*Real.log T/T ∈ lowerBounds (QuartZ.levels T) :=
    fun _ hx => LogGrid.lower T ht hl hsmall _ hx
  have hg := isGLB_csInf hn ⟨_,hlow⟩
  refine ⟨_,hn,hg,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [hg.2 hlow]
  · have hz := (hg.1 hh).trans hky
    rw [show 200000*Real.log T/T/2 = 100000*Real.log T/T by ring] at hz
    linarith
