import Mathlib
-- Danus Langlands_function_fields_fact_graph, facts/43b3c6bcc38b20be.md L121, Trace orthogonal normalizer. Source digest f9c7b61403595bc22b6fbf17ff2aeabbb6686f658cd685322e231b25260a4b5a. Related manuscript https://jihaoliu.org/abs/2612.0205v1/

theorem Conjectures.LanglandsBridges.DanusTraceOrthogonalNormalizer : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I]
      (A : Subalgebra k (Matrix I I k)) (x p : Matrix I I k),
      p ∈ A → (∀ y ∈ A, x*y-y*x ∈ A) →
      (∀ y ∈ A, Matrix.trace ((x-p)*y) = 0) →
      (∀ z ∈ A, (∀ y ∈ A, Matrix.trace (z*y) = 0) → z = 0) →
      ∀ y ∈ A, Commute (x-p) y) := by
  intro k I _ _ _ A x p hp hn ho hnd y hy
  change (x - p) * y = y * (x - p)
  apply sub_eq_zero.mp
  apply hnd
  · have hm := A.sub_mem (hn y hy) (A.sub_mem (A.mul_mem hp hy) (A.mul_mem hy hp))
    rw [sub_mul, mul_sub, sub_sub_sub_comm]
    exact hm
  · intro z hz
    rw [sub_mul, Matrix.trace_sub, mul_assoc, mul_assoc,
      Matrix.trace_mul_comm y, mul_assoc, ho _ (A.mul_mem hy hz),
      ho _ (A.mul_mem hz hy), sub_zero]
