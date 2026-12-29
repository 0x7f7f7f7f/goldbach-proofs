import Mathlib

theorem Conjectures.MatmulRank.ArbitraryChainHomomorphismTransportCertificate : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (m n p r : ℕ),
  (∃ (A : Fin r → Fin m → Fin n → R) (B : Fin r → Fin n → Fin p → R) (C : Fin r → Fin m → Fin p → R),
    ∀ i i' j j' k k', (∑ q, A q i j * B q j' k * C q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
  (∃ (A : Fin r → Fin n → Fin p → S) (B : Fin r → Fin p → Fin m → S) (C : Fin r → Fin n → Fin m → S),
    ∀ i i' j j' k k', (∑ q, A q i j * B q j' k * C q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) := by
  intro R S _ _ f m n p r hdecomp
  obtain ⟨A, B, C, hident⟩ := hdecomp
  refine ⟨fun q i j => f (B q i j), fun q j k => f (C q k j),
    fun q i k => f (A q k i), ?_⟩
  intro i i' j j' k k'
  have hsum : (∑ q : Fin r, f (B q i j) * f (C q k j') * f (A q k' i')) =
      f (∑ q : Fin r, A q k' i' * B q i j * C q k j') := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_mul, map_mul]
    ring
  rw [hsum, hident k' k i' i j j']
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
    simp [hi, hj, hk, eq_comm]
