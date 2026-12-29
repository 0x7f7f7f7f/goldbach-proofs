import Mathlib

theorem Conjectures.Liuxiv.BinaryTraceScale : (∀ (F : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (a : F), a ≠ 0 →
  ∃! c : Fˣ, a * (c : F) ^ 2 = 1 ∧
    ∀ w : F, Algebra.trace (ZMod 2) F (a * ((c : F) * w) ^ 2 + w) =
      Algebra.trace (ZMod 2) F (w ^ 2 + w) ∧
      Algebra.trace (ZMod 2) F (w ^ 2 + w) = 0) := by
  intro F _ _ _ _ a ha
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  have he (x : F) : e x = x ^ 2 := by
    rw [show (e : F → F) = _ from FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F,
      ZMod.card]
  obtain ⟨b, hb⟩ := e.surjective a⁻¹
  have hs : a * b^2 = 1 := by rw [← he, hb, mul_inv_cancel₀ ha]
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hs
  refine ⟨Units.mk0 b hb0, ⟨hs, ?_⟩, ?_⟩
  · intro w
    change Algebra.trace (ZMod 2) F (a * (b * w) ^ 2 + w) = _ ∧ _
    rw [mul_pow, ← mul_assoc, hs, one_mul]
    refine ⟨rfl, ?_⟩
    rw [map_add, ← he, Algebra.trace_eq_of_algEquiv, CharTwo.add_self_eq_zero]
  · rintro c ⟨h, -⟩
    apply Units.ext
    apply e.injective
    rw [he, he]
    exact mul_left_cancel₀ ha (h.trans hs.symm)
