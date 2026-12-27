import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction : ∀ α : ℂ, IsIntegral ℤ α → ∀ m : ℕ, ∀ s : ℕ → ZMod m, (∀ j : ℕ, ∑ i ∈ Finset.range ((minpoly ℤ α).natDegree + 1), ((minpoly ℤ α).coeff i : ZMod m) * s (i + j) = 0) → ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m, ∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ : Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = s n := by
  intro α hα m s hs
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
  have hfs : Polynomial.aeval T (minpoly ℤ α) s = 0 := by
    funext j
    rw [Polynomial.aeval_eq_sum_range]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    rw [← hs j]
    apply Finset.sum_congr rfl
    intro i _
    rw [hTpow i s j, zsmul_eq_mul, add_comm j i]
  have hLmul : ∀ r : Polynomial ℤ, Polynomial.aeval T (minpoly ℤ α * r) s = 0 := by
    intro r
    have hcomm : Polynomial.aeval T (minpoly ℤ α * r) s =
        Polynomial.aeval T r (Polynomial.aeval T (minpoly ℤ α) s) := by
      rw [mul_comm (minpoly ℤ α) r, map_mul, Module.End.mul_apply]
    rw [hcomm, hfs, map_zero]
  have hL : ∀ p q : Polynomial ℤ, Polynomial.aeval α p = Polynomial.aeval α q →
      (Polynomial.aeval T p s) 0 = (Polynomial.aeval T q s) 0 := by
    intro p q hpq
    have hdvd : minpoly ℤ α ∣ p - q := by
      letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
      apply minpoly.isIntegrallyClosed_dvd hα
      rw [map_sub, hpq, sub_self]
    obtain ⟨r, hr⟩ := hdvd
    have h1 : Polynomial.aeval T (p - q) s = 0 := by
      rw [hr]
      exact hLmul r
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [h1]
  have hex : ∀ x : Algebra.adjoin ℤ ({α} : Set ℂ), ∃ p : Polynomial ℤ,
      Polynomial.aeval α p = (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ (Polynomial.aeval (R := ℤ) α).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ α]
      exact x.2
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, hp⟩
  choose rep hrep using hex
  refine ⟨{ toFun := fun x => (Polynomial.aeval T (rep x) s) 0
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · have h0 : Polynomial.aeval α (rep 0) = Polynomial.aeval α (0 : Polynomial ℤ) := by
      rw [hrep 0]
      simp
    rw [hL (rep 0) 0 h0]
    simp
  · intro x y
    have hxy : Polynomial.aeval α (rep (x + y)) = Polynomial.aeval α (rep x + rep y) := by
      rw [hrep (x + y), map_add, hrep x, hrep y]
      simp
    rw [hL (rep (x + y)) (rep x + rep y) hxy, map_add, LinearMap.add_apply, Pi.add_apply]
  · intro n
    have hn : Polynomial.aeval α (rep ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
        Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n)) =
        Polynomial.aeval α ((Polynomial.X : Polynomial ℤ) ^ n) := by
      rw [hrep, map_pow, Polynomial.aeval_X]
      simp
    show (Polynomial.aeval T (rep ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
        Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n)) s) 0 = s n
    rw [hL _ _ hn, map_pow, Polynomial.aeval_X, hTpow n s 0]
    simp
