import Mathlib

theorem Conjectures.LanglandsBridges.DanusLeviWordMultiplicity : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [CharZero k] [Fintype J]
      (n : J → ℕ) (A : I → ∀ j, Matrix (Fin (n j)) (Fin (n j)) k)
      (m r : J → ℕ),
      let W := fun w : List I => (w.map A).prod
      (∀ j, n j ≠ 0) →
      (∀ j, (fun l => if j = l then (1 : Matrix (Fin (n l)) (Fin (n l)) k) else 0)
        ∈ Submodule.span k (Set.range W)) →
      (∀ w, (∑ j, (m j : k) * Matrix.trace (W w j)) =
        ∑ j, (r j : k) * Matrix.trace (W w j)) → m = r) := by
  intro k I J _ _ _ n A m r W hn he h
  classical
  have hs : ∀ b ∈ Submodule.span k (Set.range W),
      (∑ j, (m j : k) * Matrix.trace (b j)) =
        ∑ j, (r j : k) * Matrix.trace (b j) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w,rfl⟩ := hb
      exact h w
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, Matrix.trace_add, mul_add,
        Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hx]
  funext j
  have h' := hs _ (he j)
  simp [apply_ite Matrix.trace] at h'
  exact h'.resolve_right (hn j)
