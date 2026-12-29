import Conjectures.TriangleLogSaving.Zk04.Lower
import Conjectures.TriangleLogSaving.Zk04.Upper

theorem Conjectures.TriangleLogSaving.Zk04 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let values := fun T : ℝ => {v : ℝ | ∃ f, fast f ∧ prob f ∧
 (∀ x : ℝ, x < 0 → f x = 0) ∧
 (∀ s, zero s → T < |s.im| → kill f s) ∧
 v = (∫ x : ℝ, Real.exp (x/2) * f x) - 1}
∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
(values T).Nonempty ∧ ∃ d : ℝ, IsGLB (values T) d ∧
 c * Real.log T ≤ T*d ∧ T*d ≤ C * Real.log T) := by
  classical
  intro zero J kill prob fast values
  obtain ⟨c,hc,hl⟩ := Causal.lower
  obtain ⟨C,hC,hu⟩ := Causal.upper
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.1 (hl.and hu)
  refine ⟨c,max c C,hc,le_max_left _ _,max 2 t,le_max_left _ _,?_⟩
  intro T hT
  obtain ⟨h,y,hy,hb⟩ := ht T ((le_max_right _ _).trans hT)
  have hp : 0 < T := by linarith [le_max_left (2:ℝ) t]
  have hn : (Causal.values T).Nonempty := ⟨y,hy⟩
  have ha : c * Real.log T / T ∈ lowerBounds (Causal.values T) := by
    intro v hv
    rw [div_le_iff₀ hp,mul_comm v]
    exact h v hv
  have hm := isGLB_csInf hn ⟨_,ha⟩
  refine ⟨hn,_,hm,?_,?_⟩
  · rw [mul_comm T]
    exact (div_le_iff₀ hp).mp (hm.2 ha)
  · exact (mul_le_mul_of_nonneg_left (hm.1 hy) hp.le).trans
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.log_nonneg (by linarith [le_max_left (2:ℝ) t]))))
