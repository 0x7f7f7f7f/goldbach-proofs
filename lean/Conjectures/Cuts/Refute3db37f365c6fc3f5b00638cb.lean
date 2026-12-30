import Mathlib

theorem Conjectures.Cuts.Refute3db37f365c6fc3f5b00638cb : ¬ (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n m r : ℕ)
      (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin r) (Fin m) ℚ)
      (p h : ℕ), h < p →
      A * A.transpose - B.transpose * B =
        ((h : ℚ) - p) • (1 : Matrix (Fin m) (Fin m) ℚ) →
      Function.Injective ((A.transpose.map (algebraMap ℚ k)).mulVec)) := by
  intro h
  have hi := h ℚ 0 1 1 0 1 1 0 (by decide) (by simp)
  have he : (0 : Fin 1 → ℚ) = 1 := hi (Subsingleton.elim _ _)
  exact zero_ne_one he
