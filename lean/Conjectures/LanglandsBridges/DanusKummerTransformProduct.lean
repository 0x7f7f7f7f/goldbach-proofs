import Mathlib

theorem Conjectures.LanglandsBridges.DanusKummerTransformProduct : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype k] [Fintype I] (χ ψ : k → ℂ),
      χ 0 = 0 → (∀ x y, χ (x*y) = χ x * χ y) →
      (∀ x, x ≠ 0 → χ x ^ 2 = 1) → (∃ x, x ≠ 0 ∧ χ x ≠ 1) →
      (∀ x y, ψ (x+y) = ψ x * ψ y) → ψ 0 = 1 →
      ∀ u : I → k,
        (∑ z : I → k, (∏ i, χ (z i)) * ψ (∑ i, u i * z i)) =
         χ (∏ i, u i) * (∑ t : k, χ t * ψ t) ^ Fintype.card I) := by
  classical
  intro k I _ _ _ χ ψ h0 hmul hsq hnt hadd hψ0 u
  have hψs : ∀ (s : Finset I) (f : I → k), ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hψ0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
  have h11 : χ 1 = 1 := by
    have h1 := hmul 1 1
    rw [mul_one] at h1
    have h2 := hsq 1 one_ne_zero
    rw [pow_two, ← h1] at h2
    exact h2
  have hχp : ∀ (s : Finset I) (f : I → k), χ (∏ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [h11]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, ih]
  have hsum0 : ∑ z : k, χ z = 0 := by
    obtain ⟨t, ht0, ht⟩ := hnt
    have h1 : χ t * ∑ z, χ z = ∑ z, χ z := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft₀ t ht0) χ)
      exact Finset.sum_congr rfl fun z _ => (hmul t z).symm
    have h2 : (χ t - 1) * ∑ z, χ z = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ht)
  have hone : ∀ a : k, ∑ z : k, χ z * ψ (a * z) = χ a * ∑ t : k, χ t * ψ t := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp only [zero_mul, hψ0, mul_one, h0]
      exact hsum0
    · rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun t => χ a * (χ t * ψ t))]
      refine Finset.sum_congr rfl fun z _ => ?_
      change _ = χ a * (χ (a * z) * ψ (a * z))
      rw [hmul]
      linear_combination (-(χ z * ψ (a * z))) * hsq a ha
  have h1 : ∀ z : I → k, (∏ i, χ (z i)) * ψ (∑ i, u i * z i) = ∏ i, χ (z i) * ψ (u i * z i) := by
    intro z
    rw [hψs, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun z _ => h1 z, ← Fintype.prod_sum (fun i t => χ t * ψ (u i * t))]
  rw [Finset.prod_congr rfl fun i _ => hone (u i), Finset.prod_mul_distrib, ← hχp,
    Finset.prod_const, Finset.card_univ]
