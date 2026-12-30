import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-
Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/
Danus Langlands_function_fields_fact_graph, facts/e21e17c9d368ffae.md L79,
Projective Fourier incidence.
SHA256 f1783a90af4524a0fbf843c37bccfde1cb5df571128fb39a24d9990f10d3149c.
-/

theorem Conjectures.LanglandsBridges.DanusFourierProjectiveIncidence : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype k] [Fintype I] [DecidableEq I]
      (v : I → k) (ψ : k → ℂ) (h : I → ℂ) (c : ℂ),
      (∀ x y, ψ (x+y) = ψ x * ψ y) → ψ 0 = 1 → (∃ x, ψ x ≠ 1) →
      c + ∑ i, ∑ _ : kˣ, h i = 0 →
      c + (∑ i, ∑ t : kˣ, h i * ψ (t.val * v i)) =
        -(Fintype.card k : ℂ) * ∑ i ∈ Finset.univ.filter (fun i => v i ≠ 0), h i) := by
  classical
  intro k I _ _ _ _ v ψ h c hψ hzero hnon hc
  obtain ⟨x, hx⟩ := hnon
  have hsum : (∑ t : k, ψ t) = 0 := by
    have he : (ψ x - 1) * (∑ t : k, ψ t) = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
      simp_rw [← hψ]
      exact Equiv.sum_comp (Equiv.addLeft x) ψ
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hx)
  rw [eq_neg_of_add_eq_zero_left hc, neg_add_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : v i = 0
  · simp [hi, hzero]
  have hv : (∑ t : k, ψ (t * v i)) = 0 :=
    (Equiv.sum_comp (Equiv.mulRight₀ (v i) hi) ψ).trans hsum
  have hfull : (∑ t : kˣ, (h i * ψ (t.val * v i) - h i)) =
      ∑ t : k, (h i * ψ (t * v i) - h i) := by
    refine Fintype.sum_of_injective (fun t : kˣ => t.val) Units.val_injective _ _
      (fun z hz => ?_) (fun _ => rfl)
    have hz0 : z = 0 := by
      by_contra hn
      exact hz ⟨Units.mk0 z hn, rfl⟩
    simp [hz0, hzero]
  rw [← Finset.sum_sub_distrib, hfull, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hv, ite_eq_left hi]
  simp [nsmul_eq_mul]
