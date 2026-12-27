import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion : (∀ α : ℂ, ∀ f : Polynomial ℤ, f.Monic → Polynomial.aeval α f = 0 → (minpoly ℤ α).natDegree = f.natDegree → ∀ m k : ℕ, 0 < k → ∀ w : ℕ → ZMod m, (∀ n : ℕ, w (n + k) = w n) → (∀ n : ℕ, w (n + f.natDegree) = -∑ i ∈ Finset.range f.natDegree, f.coeff i • w (n + i)) → ∀ col : ZMod m → Fin 4, (∀ t : ZMod m, ∀ i : ℕ, i < k → col (t + w i) ≠ col t ∧ col (t - w i) ≠ col t) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  intro α f hfmonic hfroot hdeg m k hk w hper hrec col hcol
  have hint : IsIntegral ℤ α := ⟨f, hfmonic, hfroot⟩
  set pb := Algebra.adjoin.powerBasis' hint with hpb
  have hdim : pb.dim = f.natDegree := by
    rw [hpb, Algebra.adjoin.powerBasis'_dim]
    exact hdeg
  set a : Algebra.adjoin ℤ ({α} : Set ℂ) := pb.gen with ha
  have hacoe : (a : ℂ) = α := by
    rw [ha, hpb, Algebra.adjoin.powerBasis'_gen]
  set ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →ₗ[ℤ] ZMod m :=
    pb.basis.constr ℤ (fun i => w (i : ℕ)) with hψ
  have ha' : a = ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ := by
    rw [ha, hpb, Algebra.adjoin.powerBasis'_gen]
  have hroot : Polynomial.aeval a f = 0 := by
    apply Subtype.ext
    show ((Polynomial.aeval a f : Algebra.adjoin ℤ ({α} : Set ℂ)) : ℂ) = 0
    rw [ha']
    simp [hfroot]
  have hpow : ∀ n : ℕ, a ^ (n + f.natDegree) =
      -∑ i ∈ Finset.range f.natDegree, f.coeff i • a ^ (n + i) := by
    intro n
    have h0 : (∑ i ∈ Finset.range f.natDegree, f.coeff i • a ^ i) +
        a ^ f.natDegree = 0 := by
      have hexp := hroot
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
        hfmonic.coeff_natDegree, one_smul] at hexp
      exact hexp
    have hd : a ^ f.natDegree =
        -∑ i ∈ Finset.range f.natDegree, f.coeff i • a ^ i :=
      eq_neg_of_add_eq_zero_right h0
    calc a ^ (n + f.natDegree) = a ^ n * a ^ f.natDegree := pow_add a n _
      _ = a ^ n * (-∑ i ∈ Finset.range f.natDegree, f.coeff i • a ^ i) := by
          rw [hd]
      _ = -∑ i ∈ Finset.range f.natDegree, f.coeff i • a ^ (n + i) := by
          rw [mul_neg, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_smul_comm, ← pow_add]
  have hsw : ∀ n : ℕ, ψ (a ^ n) = w n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < f.natDegree
      · have hbasis : a ^ n = pb.basis ⟨n, hdim ▸ hn⟩ := by
          rw [pb.basis_eq_pow]
        rw [hbasis, hψ, Module.Basis.constr_basis]
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + f.natDegree :=
          ⟨n - f.natDegree, by omega⟩
        rw [hpow, map_neg, map_sum, hrec n']
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [map_smul, ih (n' + i) (by omega)]
  have hshift : ∀ q r : ℕ, w (r + k * q) = w r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have : r + k * (q + 1) = (r + k * q) + k := by ring
      rw [this, hper, ih]
  have hwmod : ∀ n : ℕ, w n = w (n % k) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n k]
    rw [Nat.add_comm (k * (n / k)) (n % k)]
    exact hshift (n / k) (n % k)
  refine ⟨fun x => col (ψ x), ?_⟩
  intro x y h
  obtain ⟨n, hn | hn⟩ := h
  · have hyx : y = x + a ^ n := by
      apply Subtype.ext
      show (y : ℂ) = ((x + a ^ n : Algebra.adjoin ℤ ({α} : Set ℂ)) : ℂ)
      push_cast
      rw [hacoe]
      linear_combination hn
    have hψy : ψ y = ψ x + w (n % k) := by
      rw [hyx, map_add, hsw, hwmod]
    show col (ψ x) ≠ col (ψ y)
    rw [hψy]
    exact (hcol (ψ x) (n % k) (Nat.mod_lt n hk)).1.symm
  · have hyx : y = x - a ^ n := by
      apply Subtype.ext
      show (y : ℂ) = ((x - a ^ n : Algebra.adjoin ℤ ({α} : Set ℂ)) : ℂ)
      push_cast
      rw [hacoe]
      linear_combination hn
    have hψy : ψ y = ψ x - w (n % k) := by
      rw [hyx, map_sub, hsw, hwmod]
    show col (ψ x) ≠ col (ψ y)
    rw [hψy]
    exact (hcol (ψ x) (n % k) (Nat.mod_lt n hk)).2.symm
