import Mathlib

theorem Conjectures.EdgePublic.HcWeightLatticeLeftInverse :
(∀ (r n : ℕ) (χ : Fin n → Fin r → ℤ),
    Submodule.span ℤ (Set.range χ) = ⊤ →
    ∃ c : Fin r → Fin n → ℤ, ∀ j u,
      (if u = j then (1 : ℤ) else 0) = ∑ i, c j i * χ i u) := by
  intro r n χ hspan
  have hex : ∀ j : Fin r, ∃ c : Fin n → ℤ, ∑ i, c i • χ i = Pi.single j 1 := by
    intro j
    have hmem : Pi.single j (1 : ℤ) ∈
        LinearMap.range (Finsupp.linearCombination ℤ χ) := by
      rw [Finsupp.range_linearCombination, hspan]
      exact Submodule.mem_top
    obtain ⟨l, hl⟩ := hmem
    refine ⟨fun i => l i, ?_⟩
    have h1 : (∑ i, l i • χ i) = l.sum (fun i a => a • χ i) := by
      rw [Finsupp.sum_fintype]
      intro i
      simp
    rw [h1, ← Finsupp.linearCombination_apply, hl]
  choose c hc using hex
  refine ⟨c, fun j u => ?_⟩
  have h := congrFun (hc j) u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
  exact h.symm
