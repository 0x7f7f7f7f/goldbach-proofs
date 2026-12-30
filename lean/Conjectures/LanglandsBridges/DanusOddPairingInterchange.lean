import Mathlib

theorem Conjectures.LanglandsBridges.DanusOddPairingInterchange : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (B : Matrix (Fin n) (Fin n) k),
      Odd n → B.det ≠ 0 → (∃ c : k, B.transpose = c • B) →
      B.transpose = B ∧
      ∀ A : Matrix (Fin n) (Fin n) k,
        let σ := fun X : Matrix (Fin n) (Fin n) k => B⁻¹ * X.transpose * B
        σ (σ A) = A ∧ Matrix.trace (σ A) = Matrix.trace A) := by
  classical
  intro k _ _ n B hn hd hp
  obtain ⟨c, hc⟩ := hp
  have hdet := congrArg Matrix.det hc
  rw [Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hdet
  have hpow : c ^ n = 1 := by
    apply mul_right_cancel₀ hd
    rw [one_mul]
    exact hdet.symm
  have htwo : c ^ 2 • B = B := by
    rw [pow_two, mul_smul, ← hc, ← Matrix.transpose_smul, ← hc,
      Matrix.transpose_transpose]
  have hev (j : ℕ) : c ^ (2 * j) • B = B := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, mul_smul, htwo, ih]
  have hs : B.transpose = B := by
    obtain ⟨j, hj⟩ := hn
    rw [hj, pow_succ'] at hpow
    calc
      B.transpose = c • B := hc
      _ = (c * c ^ (2 * j)) • B := by rw [mul_smul, hev]
      _ = B := by rw [hpow, one_smul]
  refine ⟨hs, ?_⟩
  intro A
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hd
  dsimp only
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hs, Matrix.nonsing_inv_mul_cancel_left _ _ hu,
      Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  · rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv B hu, one_mul,
      Matrix.trace_transpose]
