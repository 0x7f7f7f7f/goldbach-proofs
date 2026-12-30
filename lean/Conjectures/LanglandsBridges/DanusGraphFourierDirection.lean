import Mathlib

theorem Conjectures.LanglandsBridges.DanusGraphFourierDirection : (by
  classical
  exact
    ∀ (k V G : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      [AddCommGroup G] [Fintype G] (B : G → G → k),
      (∀ x y z, B (x+y) z = B x z * B y z) →
      (∀ x y z, B x (y+z) = B x y * B x z) →
      (∀ x, B x 0 = 1) → (∀ x, B 0 x = 1) →
      (∀ x, x ≠ 0 → ∃ y, B x y ≠ 1) →
      ∀ f : G → V,
        ((∀ y, (∑ x, B x y • f x) = f 0) ↔ (∀ x, x ≠ 0 → f x = 0))) := by
  classical
  intro k V G _ _ _ _ _ _ B hleft hright _ hz hsep f
  have orth (a : G) (ha : a ≠ 0) : ∑ y, B a y = 0 := by
    obtain ⟨b, hb⟩ := hsep a ha
    have he : (∑ y, B a y) * B a b = ∑ y, B a y := by
      rw [Finset.sum_mul]
      simp_rw [← hright]
      exact Equiv.sum_comp (Equiv.addRight b) (B a)
    exact (mul_eq_zero.mp (show (∑ y, B a y) * (B a b - 1) = 0 by
      rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hb)
  constructor
  · intro H a ha
    have h : (∑ y, B (-a) y • (∑ x, B x y • f x)) = 0 := by
      simp_rw [H]
      rw [← Finset.sum_smul, orth _ (neg_ne_zero.mpr ha), zero_smul]
    simp_rw [Finset.smul_sum, smul_smul, ← hleft] at h
    rw [Finset.sum_comm] at h
    simp_rw [← Finset.sum_smul] at h
    rw [Finset.sum_eq_single a] at h
    · have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [neg_add_cancel, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at h
      exact (smul_eq_zero.mp h).resolve_left hcard
    · intro x _ hx
      rw [orth _ (by rw [ne_eq, neg_add_eq_zero]; exact Ne.symm hx), zero_smul]
    · simp
  · intro H y
    rw [Finset.sum_eq_single 0]
    · rw [hz, one_smul]
    · intro x _ hx
      rw [H x hx, smul_zero]
    · simp
