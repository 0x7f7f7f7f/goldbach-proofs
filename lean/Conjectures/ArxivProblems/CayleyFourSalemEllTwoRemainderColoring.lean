import Mathlib
import Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction

theorem Conjectures.ArxivProblems.CayleyFourSalemEllTwoRemainderColoring : ∀ α : ℂ, IsIntegral ℤ α → ∀ A B : ℤ, ∀ q : Polynomial ℤ, minpoly ℤ α = (Polynomial.X ^ 2 + Polynomial.X + 1) * q + Polynomial.C B * Polynomial.X + Polynomial.C A → 8 ∣ A ^ 2 - A * B + B ^ 2 → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro α hα A B q hf hdiv
  have key : ∀ m : ℕ, ∀ s : ℕ → ZMod m, (∀ j : ℕ, s (j + 2) + s (j + 1) + s j = 0) →
      (∀ j : ℕ, (A : ZMod m) * s j + (B : ZMod m) * s (j + 1) = 0) →
      ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m,
        ∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
          Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = s n := by
    intro m s hs3 hrem
    apply Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction α hα m s
    let T : (ℕ → ZMod m) →ₗ[ℤ] (ℕ → ZMod m) :=
      { toFun := fun t j => t (j + 1)
        map_add' := fun t u => rfl
        map_smul' := fun a t => rfl }
    have hTpow : ∀ (n : ℕ) (t : ℕ → ZMod m) (j : ℕ), ((T ^ n) t) j = t (j + n) := by
      intro n
      induction n with
      | zero => intro t j; simp
      | succ n ih =>
        intro t j
        rw [pow_succ', Module.End.mul_apply]
        show ((T ^ n) t) (j + 1) = t (j + (n + 1))
        rw [ih]
        show t (j + 1 + n) = t (j + (n + 1))
        congr 1
        omega
    have hkill : Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 + Polynomial.X + 1) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 + Polynomial.X + 1) s) j =
          s (j + 2) + s (j + 1) + s j := by
        simp only [map_add, map_pow, Polynomial.aeval_X, map_one, LinearMap.add_apply,
          Module.End.one_apply, Pi.add_apply, pow_one]
        rw [hTpow 2 s j, show T s j = s (j + 1) from rfl]
      rw [h1]
      exact hs3 j
    have hrem0 : Polynomial.aeval T (Polynomial.C B * Polynomial.X + Polynomial.C A) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T (Polynomial.C B * Polynomial.X + Polynomial.C A) s) j =
          (B : ZMod m) * s (j + 1) + (A : ZMod m) * s j := by
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.add_apply,
          LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
          Module.End.intCast_apply, Pi.add_apply, Pi.mul_apply, Pi.intCast_apply,
          Pi.smul_apply,
          zsmul_eq_mul]
        rw [show T s j = s (j + 1) from rfl]
      rw [h1, add_comm]
      exact hrem j
    have hprod : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 + Polynomial.X + 1) * q) s = 0 := by
      have hcomm : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 + Polynomial.X + 1) * q) s =
          Polynomial.aeval T q (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 + Polynomial.X + 1) s) := by
        rw [mul_comm, map_mul, Module.End.mul_apply]
      rw [hcomm, hkill, map_zero]
    have hfs : Polynomial.aeval T (minpoly ℤ α) s = 0 := by
      rw [hf, show (Polynomial.X ^ 2 + Polynomial.X + 1) * q + Polynomial.C B * Polynomial.X +
            Polynomial.C A = ((Polynomial.X ^ 2 + Polynomial.X + 1) * q) +
            (Polynomial.C B * Polynomial.X + Polynomial.C A) from by ring,
        map_add, LinearMap.add_apply, hprod, hrem0, add_zero]
    intro j
    have hj := congrFun hfs j
    rw [Polynomial.aeval_eq_sum_range] at hj
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] at hj
    rw [← hj]
    apply Finset.sum_congr rfl
    intro i _
    rw [hTpow i s j, zsmul_eq_mul, add_comm j i]
  have h8 : (A : ZMod 8) ^ 2 - (A : ZMod 8) * (B : ZMod 8) + (B : ZMod 8) ^ 2 = 0 := by
    have h0 : ((A ^ 2 - A * B + B ^ 2 : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hdiv)
    push_cast at h0
    exact h0
  have h4dvd : (4 : ZMod 8) ∣ (A : ZMod 8) ∧ (4 : ZMod 8) ∣ (B : ZMod 8) := by
    have hgen : ∀ a b : ZMod 8, a ^ 2 - a * b + b ^ 2 = 0 →
        (4 : ZMod 8) ∣ a ∧ (4 : ZMod 8) ∣ b := by
      decide
    exact hgen _ _ h8
  have h4 : ∀ X : ℤ, (4 : ZMod 8) ∣ (X : ZMod 8) → (X : ZMod 4) = 0 := by
    intro X hX
    obtain ⟨c, hc⟩ := hX
    obtain ⟨C, hC⟩ : ∃ C : ℤ, (C : ZMod 8) = c :=
      ⟨(c.val : ℤ), by push_cast; simp⟩
    have hX0 : ((X - 4 * C : ℤ) : ZMod 8) = 0 := by
      push_cast
      rw [hc, ← hC]
      ring
    have hdvd : (8 : ℤ) ∣ X - 4 * C := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hX0
    have h4dvdX : (4 : ℤ) ∣ X := by
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨2 * k + C, by linarith⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd X 4).mpr (by exact_mod_cast h4dvdX)
  obtain ⟨ψ, hψ⟩ := key 4 (fun n => if n % 3 = 2 then (2 : ZMod 4) else 1) (by
    intro j
    have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
      have hlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
      omega
    rcases hj with h | h | h <;>
      simp [h, show (j + 1) % 3 = (j % 3 + 1) % 3 by omega,
        show (j + 2) % 3 = (j % 3 + 2) % 3 by omega] <;> decide) (by
    intro j
    rw [h4 A h4dvd.1, h4 B h4dvd.2]
    simp)
  refine ⟨fun x => if ψ x = 0 then 0 else if ψ x = 1 then 1 else if ψ x = 2 then 2 else 3, ?_⟩
  intro x y hxy
  obtain ⟨n, hn | hn⟩ := hxy
  · have hy : y = x + (⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
        Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n := by
      apply Subtype.ext
      simp
      linear_combination hn
    have hstep : ψ y = ψ x + (if n % 3 = 2 then (2 : ZMod 4) else 1) := by
      rw [hy, map_add, hψ]
    have hne : ψ x ≠ ψ y := by
      intro heq
      rw [hstep] at heq
      have hs0 : (if n % 3 = 2 then (2 : ZMod 4) else 1) = 0 := by
        have h := congrArg (fun t => t - ψ x) heq.symm
        simp at h
        exact h
      split at hs0 <;> revert hs0 <;> decide
    have hcol : ∀ u v : ZMod 4, u ≠ v →
        (if u = 0 then (0 : Fin 4) else if u = 1 then 1 else if u = 2 then 2 else 3) ≠
        (if v = 0 then (0 : Fin 4) else if v = 1 then 1 else if v = 2 then 2 else 3) := by
      decide
    exact hcol _ _ hne
  · have hy : y = x - (⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
        Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n := by
      apply Subtype.ext
      simp
      linear_combination hn
    have hstep : ψ y = ψ x - (if n % 3 = 2 then (2 : ZMod 4) else 1) := by
      rw [hy, map_sub, hψ]
    have hne : ψ x ≠ ψ y := by
      intro heq
      rw [hstep] at heq
      have hs0 : (if n % 3 = 2 then (2 : ZMod 4) else 1) = 0 := by
        have h := congrArg (fun t => ψ x - t) heq
        simp at h
        exact h.symm
      split at hs0 <;> revert hs0 <;> decide
    have hcol : ∀ u v : ZMod 4, u ≠ v →
        (if u = 0 then (0 : Fin 4) else if u = 1 then 1 else if u = 2 then 2 else 3) ≠
        (if v = 0 then (0 : Fin 4) else if v = 1 then 1 else if v = 2 then 2 else 3) := by
      decide
    exact hcol _ _ hne
