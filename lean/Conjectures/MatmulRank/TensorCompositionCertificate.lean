import Mathlib

theorem Conjectures.MatmulRank.TensorCompositionCertificate : (∀ (R : Type) [CommRing R] (m n p m' n' p' r r' : ℕ),
  (∃ (A : Fin r → Fin m → Fin n → R) (B : Fin r → Fin n → Fin p → R)
      (C : Fin r → Fin m → Fin p → R),
    ∀ i i' j j' k k', (∑ q, A q i j * B q j' k * C q i' k')
      = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
  (∃ (A : Fin r' → Fin m' → Fin n' → R) (B : Fin r' → Fin n' → Fin p' → R)
      (C : Fin r' → Fin m' → Fin p' → R),
    ∀ i i' j j' k k', (∑ q, A q i j * B q j' k * C q i' k')
      = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
  (∃ (A : Fin r × Fin r' → Fin m × Fin m' → Fin n × Fin n' → R)
      (B : Fin r × Fin r' → Fin n × Fin n' → Fin p × Fin p' → R)
      (C : Fin r × Fin r' → Fin m × Fin m' → Fin p × Fin p' → R),
    ∀ i i' j j' k k', (∑ q, A q i j * B q j' k * C q i' k')
      = if i = i' ∧ j = j' ∧ k = k' then 1 else 0)) := by
  rintro R _ m n p m' n' p' r r' ⟨A,B,C,h⟩ ⟨D,E,F,g⟩
  refine ⟨fun q i j => A q.1 i.1 j.1 * D q.2 i.2 j.2,
    fun q j k => B q.1 j.1 k.1 * E q.2 j.2 k.2,
    fun q i k => C q.1 i.1 k.1 * F q.2 i.2 k.2, ?_⟩
  intro i i' j j' k k'
  trans (∑ q, A q i.1 j.1 * B q j'.1 k.1 * C q i'.1 k'.1) *
    (∑ q, D q i.2 j.2 * E q j'.2 k.2 * F q i'.2 k'.2)
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · rw [h,g]
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all only [mul_one,mul_zero,zero_mul,one_mul] <;> grind
