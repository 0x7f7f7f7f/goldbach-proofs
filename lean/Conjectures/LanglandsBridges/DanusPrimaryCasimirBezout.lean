import Mathlib

theorem Conjectures.LanglandsBridges.DanusPrimaryCasimirBezout : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (A : Module.End k V) (q : Polynomial k) (m : ℕ),
      q.eval 0 = 0 → q.eval 96 ≠ 0 →
      (A - 96)^m * Polynomial.aeval A q = 0 →
      ∃ p : Polynomial k, p.eval 0 = 0 ∧
        let P := Polynomial.aeval A p
        P * P = P ∧ LinearMap.range P = LinearMap.ker ((A - 96)^m) ∧
        LinearMap.ker P = LinearMap.ker (Polynomial.aeval A q)) := by
  intro k V _ _ _ _ A q m h0 h96 hzero
  have e96 : (A - 96) = Polynomial.aeval A (Polynomial.X - Polynomial.C (96:k)) := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat]
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C (96:k))^m) q := by
    refine IsCoprime.pow_left ?_
    refine ((Polynomial.irreducible_X_sub_C (96:k)).coprime_iff_not_dvd).mpr ?_
    rw [Polynomial.dvd_iff_isRoot]
    exact h96
  obtain ⟨u, v, huv⟩ := hcop
  have hM : (A - 96)^m = Polynomial.aeval A ((Polynomial.X - Polynomial.C (96:k))^m) := by
    rw [e96, map_pow]
  have hz : Polynomial.aeval A ((Polynomial.X - Polynomial.C (96:k))^m * q) = 0 := by
    rw [map_mul, ← hM]
    exact hzero
  have hap : ∀ (f g : Polynomial k) x, Polynomial.aeval A (f * g) x =
      Polynomial.aeval A f (Polynomial.aeval A g x) := by
    intro f g x
    rw [map_mul]
    rfl
  have hone : ∀ x, x = Polynomial.aeval A (u * (Polynomial.X - Polynomial.C (96:k))^m) x +
      Polynomial.aeval A (v * q) x := by
    intro x
    rw [← LinearMap.add_apply, ← map_add, huv, map_one]
    rfl
  have hPM : ∀ x, Polynomial.aeval A ((Polynomial.X - Polynomial.C (96:k))^m)
      (Polynomial.aeval A (v * q) x) = 0 := by
    intro x
    rw [← hap, show (Polynomial.X - Polynomial.C (96:k))^m * (v * q) =
      v * ((Polynomial.X - Polynomial.C (96:k))^m * q) by ring, hap, hz, LinearMap.zero_apply, map_zero]
  have hfix : ∀ x, Polynomial.aeval A ((Polynomial.X - Polynomial.C (96:k))^m) x = 0 →
      Polynomial.aeval A (v * q) x = x := by
    intro x hx
    have h1 := hone x
    rw [hap, hx, map_zero, zero_add] at h1
    exact h1.symm
  refine ⟨v * q, by rw [Polynomial.eval_mul, h0, mul_zero], ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    exact hfix _ (hPM x)
  · rw [hM]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hPM x
    · intro x hx
      exact ⟨x, hfix x hx⟩
  · apply le_antisymm
    · intro x hx
      have h1 : Polynomial.aeval A (v * q) x = 0 := hx
      have h2 := hone x
      rw [h1, add_zero] at h2
      change Polynomial.aeval A q x = 0
      rw [h2, ← hap, show q * (u * (Polynomial.X - Polynomial.C (96:k))^m) =
        u * ((Polynomial.X - Polynomial.C (96:k))^m * q) by ring, hap, hz, LinearMap.zero_apply, map_zero]
    · intro x hx
      have h1 : Polynomial.aeval A q x = 0 := hx
      change Polynomial.aeval A (v * q) x = 0
      rw [hap, h1, map_zero]
