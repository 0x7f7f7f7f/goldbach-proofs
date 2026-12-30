import Mathlib

theorem Conjectures.LanglandsBridges.DanusNonzeroPrimarySupportedPolynomial : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (t : Module.End k V),
      let n := Module.finrank k V
      ∃ Q : Polynomial k, Q.eval 0 = 0 ∧
        let p := Polynomial.aeval t Q
        p * p = p ∧ LinearMap.range p = LinearMap.range (t^n) ∧
          LinearMap.ker p = LinearMap.ker (t^n)) := by
  intro k V _ _ _ _ t n
  have hn : n = Module.finrank k V := rfl
  clear_value n
  have hc0 : t.charpoly ≠ 0 := t.charpoly_monic.ne_zero
  obtain ⟨g, hg, hg'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd t.charpoly hc0 0
  rw [Polynomial.C_0, sub_zero] at hg hg'
  obtain ⟨m, hm⟩ : ∃ m, m = Polynomial.rootMultiplicity 0 t.charpoly := ⟨_, rfl⟩
  rw [← hm] at hg
  have hmn : m ≤ n := by
    have hg0 : g ≠ 0 := fun h => hg' (by rw [h]; exact dvd_zero _)
    have h1 := LinearMap.charpoly_natDegree t
    rw [hg, Polynomial.natDegree_mul (pow_ne_zero m Polynomial.X_ne_zero) hg0, Polynomial.natDegree_X_pow, ← hn] at h1
    omega
  have hvan : ∀ j, m ≤ j → Polynomial.aeval t (Polynomial.X^j * g) = 0 := by
    intro j hj
    have h1 : Polynomial.X^j * g = Polynomial.X^(j-m) * t.charpoly := by
      rw [hg, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    rw [h1, map_mul, LinearMap.aeval_self_charpoly, mul_zero]
  have hcop : IsCoprime (Polynomial.X^(n+1)) g :=
    IsCoprime.pow_left ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hg')
  obtain ⟨a, b, hab⟩ := hcop
  have hp : (Polynomial.aeval t (a * Polynomial.X^(n+1))) = 1 - Polynomial.aeval t (b*g) := by
    rw [eq_sub_iff_add_eq, ← map_add, hab, map_one]
  have hl : Polynomial.aeval t (a * Polynomial.X^(n+1)) * t^n = t^n := by
    rw [hp, sub_mul, one_mul, sub_eq_self]
    have h1 := hvan n hmn
    calc Polynomial.aeval t (b*g) * t^n = Polynomial.aeval t (b*g) * Polynomial.aeval t (Polynomial.X^n) := by
          rw [Polynomial.aeval_X_pow (R := k) t]
      _ = Polynomial.aeval t (b * (Polynomial.X^n * g)) := by rw [← map_mul]; congr 1; ring
      _ = 0 := by rw [map_mul, h1, mul_zero]
  have hr : ∀ q : Polynomial k, Polynomial.aeval t q * t^n = t^n * Polynomial.aeval t q := by
    intro q
    rw [← Polynomial.aeval_X_pow (R := k) t, ← map_mul, ← map_mul, mul_comm]
  have hfac : Polynomial.aeval t (a * Polynomial.X^(n+1)) = Polynomial.aeval t (a * Polynomial.X) * t^n := by
    rw [← Polynomial.aeval_X_pow (R := k) t, ← map_mul]
    congr 1
    ring
  refine ⟨a * Polynomial.X^(n+1), by simp, ?_⟩
  change Polynomial.aeval t (a * Polynomial.X^(n+1)) * Polynomial.aeval t (a * Polynomial.X^(n+1)) = Polynomial.aeval t (a * Polynomial.X^(n+1)) ∧
    LinearMap.range (Polynomial.aeval t (a * Polynomial.X^(n+1))) = LinearMap.range (t^n) ∧
    LinearMap.ker (Polynomial.aeval t (a * Polynomial.X^(n+1))) = LinearMap.ker (t^n)
  generalize Polynomial.aeval t (a * Polynomial.X^(n+1)) = P at *
  generalize hG : Polynomial.aeval t (a * Polynomial.X) = G at *
  have hG' : G * t^n = t^n * G := by rw [← hG]; exact hr _
  have hPt : t^n * P = t^n := by
    rw [hfac, ← mul_assoc, ← hG', ← hfac]
    exact hl
  refine ⟨?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · calc P * P = G * (t^n * P) := by rw [← mul_assoc, ← hfac]
      _ = P := by rw [hPt, ← hfac]
  · rintro _ ⟨x, rfl⟩
    exact ⟨G x, by rw [hfac, hG']; rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(t^n) x, LinearMap.congr_fun hl x⟩
  · intro x hx
    have h1 : (t^n) (P x) = (t^n) x := LinearMap.congr_fun hPt x
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← h1, hx, map_zero]
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hfac]
    change G ((t^n) x) = 0
    rw [hx, map_zero]
