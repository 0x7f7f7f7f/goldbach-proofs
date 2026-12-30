import Mathlib

theorem Conjectures.LanglandsBridges.V221Part4ResidueTranslation : (by
  classical
  exact
    ∀ (F E : Type) [Field F] [Field E] [Finite F] [Algebra F E] [FiniteDimensional F E]
      (p : ℕ) [Fact p.Prime] [CharP F p] (d : ℕ) (b : F) (w : E),
      0 < d → b ≠ 0 →
      let q := (Nat.card F)^d
      w^q - w = algebraMap F E b →
      (∀ n : ℕ, w^(q^n) = w + (n:E) * algebraMap F E b) ∧
      (∀ n : ℕ, (w^(q^n) = w ↔ p ∣ n)) ∧
      p ∣ Module.finrank F E ∧
      ∀ χ : Multiplicative ℤ →* Multiplicative (ZMod p),
        χ (Multiplicative.ofAdd (Module.finrank F E : ℤ)) = 1) := by
  classical
  intro F E _ _ _ _ _ p _ _ d b w hd hb q hw
  let _ := Fintype.ofFinite F
  have : CharP E p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff F p, ← (algebraMap F E).injective.eq_iff, map_natCast,map_zero]⟩
  let φ := FiniteField.frobeniusAlgHom F E ^ d
  have act (x : E) : φ x = x ^ q := by
    simp only [φ, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, q,
      Nat.card_eq_fintype_card]
  have h (n : ℕ) : w ^ (q ^ n) = w + (n:E) * algebraMap F E b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih, ← act, map_add, map_mul, map_natCast, AlgHom.commutes, act, Nat.cast_succ]
      linear_combination hw
  have iff' (n : ℕ) : w ^ (q ^ n) = w ↔ p ∣ n := by
    rw [h,add_eq_left,mul_eq_zero,CharP.cast_eq_zero_iff E p]
    simp [hb]
  have dv : p ∣ Module.finrank F E := by
    apply (iff' _).mp
    have eq : q ^ Module.finrank F E = (Nat.card F ^ Module.finrank F E) ^ d := by
      unfold q
      rw [← pow_mul, Nat.mul_comm,pow_mul]
    rw [eq]
    have : Finite E := Module.finite_of_finite F
    let _ := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank (K := F) (V := E)]
    exact FiniteField.pow_card_pow d w
  refine ⟨h,iff',dv,?_⟩
  intro χ
  obtain ⟨k,hk⟩ := dv
  rw [hk, Nat.cast_mul, show Multiplicative.ofAdd ((p:ℤ)*k) =
    Multiplicative.ofAdd (k:ℤ) ^ p by apply Multiplicative.toAdd.injective; simp [mul_comm], map_pow]
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]
