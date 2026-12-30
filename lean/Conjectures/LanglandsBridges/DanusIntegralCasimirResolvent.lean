import Mathlib

theorem Conjectures.LanglandsBridges.DanusIntegralCasimirResolvent : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (Ω : Module.End k V) (M : ℤ) (p : Polynomial k),
      ¬ 3 ∣ M → p ≠ 0 → p.Splits →
      (∀ x : k, p.eval x = 0 → ∃ n : ℤ, x = n) →
      Polynomial.aeval Ω p = 0 →
      ∃ q : Polynomial k,
        ((2 * (M : k)) • (1 : Module.End k V) - 3 * Ω) * Polynomial.aeval Ω q = 1 ∧
        Polynomial.aeval Ω q * ((2 * (M : k)) • (1 : Module.End k V) - 3 * Ω) = 1) := by
  intro k V _ _ _ _ Ω M p h3 _ _ roots hp
  let x : k := 2 * (M : k) / 3
  have hnr : ¬ p.IsRoot x := by
    intro h
    obtain ⟨a,ha⟩ := roots x h
    have he : 2*(M:k) = (a:k)*3 := (div_eq_iff (by norm_num : (3:k) ≠ 0)).mp ha
    have hi : 2*M = a*3 := by exact_mod_cast he
    omega
  have hcop : IsCoprime (Polynomial.X - Polynomial.C x) p :=
    (Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
      (fun h => hnr (Polynomial.dvd_iff_isRoot.mp h))
  have hc : IsCoprime (Polynomial.C (-3:k)) p := by
    refine ⟨Polynomial.C ((-3:k)⁻¹),0,?_⟩
    rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  let a : Polynomial k := Polynomial.C (2 * (M:k)) - 3 * Polynomial.X
  have hab : Polynomial.C (-3:k) * (Polynomial.X - Polynomial.C x) = a := by
    rw [mul_sub, ← map_mul, show (-3:k)*x = -(2*(M:k)) by unfold x; ring]
    simp only [a,map_neg,map_ofNat]
    ring
  have h := hc.mul_left hcop
  rw [hab] at h
  obtain ⟨q,r,hr⟩ := h
  have ev : Polynomial.aeval Ω a = ((2 * (M : k)) • (1 : Module.End k V) - 3 * Ω) := by
    unfold a
    rw [map_sub,Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,
      map_mul, map_ofNat, Polynomial.aeval_X]
  have eq : Polynomial.aeval Ω (q*a) = 1 := by
    have he := congrArg (Polynomial.aeval Ω) hr
    rw [map_add, map_mul _ r, hp, mul_zero, add_zero, map_one] at he
    exact he
  refine ⟨q,?_,?_⟩
  · rw [← ev, ← map_mul, mul_comm]; exact eq
  · rw [← ev, ← map_mul]; exact eq
