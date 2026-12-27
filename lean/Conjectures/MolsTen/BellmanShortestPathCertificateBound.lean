import Mathlib

theorem Conjectures.MolsTen.BellmanShortestPathCertificateBound : ∀ (d w : ℕ → ℝ) (n : ℕ), (∀ i, 0 ≤ w i) → (∀ i, d (i + 1) ≤ d i + w i) → d n ≤ d 0 + ∑ i ∈ Finset.range n, w i ∧ d n - d 0 ≤ ∑ i ∈ Finset.range n, w i ∧ 0 ≤ ∑ i ∈ Finset.range n, w i ∧ ((∀ i, d (i + 1) = d i + w i) → d n = d 0 + ∑ i ∈ Finset.range n, w i) := by
  intro d w n hw hstep
  have hle : ∀ m : ℕ, d m ≤ d 0 + ∑ i ∈ Finset.range m, w i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := hstep m
      linarith
  have heq : (∀ i, d (i + 1) = d i + w i) →
      d n = d 0 + ∑ i ∈ Finset.range n, w i := by
    intro htight
    have hgen : ∀ m : ℕ, d m = d 0 + ∑ i ∈ Finset.range m, w i := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, htight m, ih]
        ring
    exact hgen n
  refine ⟨hle n, by linarith [hle n],
    Finset.sum_nonneg (fun i _ => hw i), heq⟩
