import Mathlib

theorem Conjectures.LanglandsBridges.DanusSiteSquareCriterion : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (U G : Polynomial k) (δ : k),
      (∀ x : k, ∃ y : k, y^2 = x) → δ ≠ 0 →
      (((G^2 + Polynomial.C (δ^2)*U) * (Polynomial.derivative U)^2 = 0) ↔
        ∃! Y : Polynomial k, Y^2 = U)) := by
  intro k _ _ U G δ hs hδ
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : Polynomial k) = 0 := by exact_mod_cast CharP.cast_eq_zero (Polynomial k) 2
  have huniq : ∀ Y Z : Polynomial k, Y^2 = Z^2 → Y = Z := by
    intro Y Z h
    have h1 : (Y - Z)^2 = 0 := by linear_combination h + (Z^2 - Y*Z) * h2
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
  constructor
  · intro h
    have hex : ∃ Y : Polynomial k, Y^2 = U := by
      rcases mul_eq_zero.mp h with h1 | h1
      · refine ⟨Polynomial.C δ⁻¹ * G, ?_⟩
        have hc : (Polynomial.C δ⁻¹)^2 * Polynomial.C (δ^2) = 1 := by
          rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one]
        linear_combination (Polynomial.C δ⁻¹)^2 * h1 - U * hc - U * h2
      · have hd : Polynomial.derivative U = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
        have hsurj : Function.Surjective (frobenius k 2) := fun x => by
          obtain ⟨y, hy⟩ := hs x
          exact ⟨y, by rw [frobenius_def]; exact hy⟩
        obtain ⟨g, hg⟩ := Polynomial.map_surjective _ hsurj (Polynomial.contract 2 U)
        refine ⟨g, ?_⟩
        rw [← Polynomial.map_frobenius_expand (R := k) (p := 2) g, Polynomial.map_expand, hg,
          Polynomial.expand_contract (p := 2) hd two_ne_zero]
    obtain ⟨Y, hY⟩ := hex
    exact ⟨Y, hY, fun Z hZ => huniq Z Y (hZ.trans hY.symm)⟩
  · rintro ⟨Y, hY, _⟩
    have hd : Polynomial.derivative U = 0 := by
      rw [← hY, sq, Polynomial.derivative_mul]
      linear_combination (Y * Polynomial.derivative Y) * h2
    rw [hd]
    ring
