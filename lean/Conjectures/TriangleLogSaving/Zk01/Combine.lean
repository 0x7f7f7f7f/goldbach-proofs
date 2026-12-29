import Conjectures.TriangleLogSaving.Zk01.Grid
import Conjectures.TriangleLogSaving.Zk01.Moment

noncomputable section
open MeasureTheory ZE Finset
open scoped Real
namespace SharpZ

private lemma grid_integral {f : ℝ → ℝ} (hf : prob f) (t c : ℝ)
    (s : Finset ℕ) (a : ℕ → ℝ)
    (h : ∀ θ : ℝ, Real.cos θ ≤ c + ∑ k ∈ s, a k * Real.cos ((k:ℝ)*θ)) :
    cf f t ≤ c + ∑ k ∈ s, a k * cf f (k*t) := by
  let g := fun (k : ℕ) (x : ℝ) => a k * (Real.cos ((k*t)*x) * f x)
  have hg : ∀ k ∈ s, Integrable (g k) := fun k _ => (cfInt hf (k*t)).const_mul (a k)
  have hsum := integrable_finsetSum s hg
  have hc : Integrable (fun x => c * f x) := hf.2.1.const_mul c
  calc
    cf f t ≤ ∫ x, (c * f x + ∑ k ∈ s, g k x) := by
      apply integral_mono (cfInt hf t) (hc.add hsum)
      intro x
      change Real.cos (t*x) * f x ≤ c * f x + ∑ k ∈ s, g k x
      apply (mul_le_mul_of_nonneg_right (h (t*x)) (hf.1 x)).trans
      rw [add_mul, sum_mul]
      simp only [g, mul_assoc]
      exact le_rfl
    _ = _ := by
      rw [integral_add hc hsum, integral_const_mul, hf.2.2, mul_one, integral_finsetSum s hg]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      unfold g cf
      rw [integral_const_mul]

theorem combine : ∀ L : ℕ, 4 ≤ L → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f : ℝ → ℝ, prob f → ∀ t : ℝ, (∀ k : ℕ, L-1 ≤ k → |cf f (k*t)| ≤ δ) →
      cf f t ≤ Real.cos (π / (L:ℝ)) + ε := by
  intro L hL ε hε
  obtain ⟨M, a, ha⟩ := grid L hL (ε/2) (by positivity)
  let s := Icc (L-1) M
  let A := ∑ k ∈ s, |a k|
  have hA : 0 ≤ A := sum_nonneg fun k _ => abs_nonneg _
  let δ := (ε/2) / (A+1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, fun f hf t ht => ?_⟩
  apply (grid_integral hf t _ s a ha).trans
  have he : (∑ k ∈ s, a k * cf f (k*t)) ≤ ε/2 := by
    calc
      _ ≤ ∑ k ∈ s, |a k| * δ := by
        refine sum_le_sum fun k hk => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ht k (mem_Icc.mp hk).1) (abs_nonneg _)
      _ = A * δ := (sum_mul _ _ _).symm
      _ ≤ (A+1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε/2 := mul_div_cancel₀ _ (by positivity)
  linarith

end SharpZ
