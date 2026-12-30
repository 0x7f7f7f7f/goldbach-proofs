import Mathlib

theorem Conjectures.LanglandsBridges.DanusCompactImageRadicalDetection : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] [AddCommGroup W] [Module k W]
      (A : Subalgebra k (Module.End k V)) (F : A →ₐ[k] Module.End k W),
      (∀ e : A, e * e = e → F e = 0 → e = 0) →
      ∀ x : A, F x = 0 → ∀ y : A,
        (y * x) ^ (Module.finrank k V) = 0 ∧ LinearMap.trace k V (y.val * x.val) = 0) := by
  intro k V W _ _ _ _ _ _ A F hF x hx y
  have key : ∀ t : Module.End k V, ∃ Q : Polynomial k, Q.eval 0 = 0 ∧
      Polynomial.aeval t Q * Polynomial.aeval t Q = Polynomial.aeval t Q ∧
      LinearMap.range (Polynomial.aeval t Q) = LinearMap.range (t^(Module.finrank k V)) ∧
      LinearMap.ker (Polynomial.aeval t Q) = LinearMap.ker (t^(Module.finrank k V)) := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank k V := ⟨_, rfl⟩
    rw [← hn]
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
  obtain ⟨Q, hQ0, hQ1, _, hQ3⟩ := key (y*x).val
  have hv : ∀ q : Polynomial k, (Polynomial.aeval (y*x) q).val = Polynomial.aeval (y*x).val q := by
    intro q
    exact (Polynomial.aeval_algHom_apply A.val (y*x) q).symm
  have hF0 : F (Polynomial.aeval (y*x) Q) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, map_mul, hx, mul_zero]
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (show Q.coeff 0 = 0 by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hQ0)
    rw [hq, map_mul, Polynomial.aeval_X, zero_mul]
  have hp0 : Polynomial.aeval (y*x) Q = 0 := hF _ (Subtype.ext (by
    change (Polynomial.aeval (y*x) Q).val * (Polynomial.aeval (y*x) Q).val = (Polynomial.aeval (y*x) Q).val
    rw [hv]
    exact hQ1)) hF0
  have h1 : (y*x).val^(Module.finrank k V) = 0 := by
    rw [← hv, hp0] at hQ3
    refine LinearMap.ext fun w => ?_
    have h2 : w ∈ LinearMap.ker ((y*x).val^(Module.finrank k V)) := by
      rw [← hQ3]
      rfl
    exact h2
  refine ⟨Subtype.ext h1, ?_⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent ⟨_, h1⟩).eq_zero
