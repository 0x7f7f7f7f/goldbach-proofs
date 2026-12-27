import Mathlib
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional
import Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring

theorem Conjectures.ArxivProblems.CayleyFourCyclotomicPrimePowersPrimitiveRootColoring : ∀ p q a b : ℕ, p.Prime → q.Prime → q < p → p % 4 = 3 → q % 4 = 3 → 1 ≤ a → 1 ≤ b → ∀ α : ℂ, IsPrimitiveRoot α (p ^ a * q ^ b) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro p q a b hp hq hqp hp4 hq4 ha hb α hα
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := hq.ne_zero
  have hppos : 0 < p := hp.pos
  have hqpos : 0 < q := hq.pos
  have hpqne : p ≠ q := ne_of_gt hqp
  haveI : NeZero (p * q) := ⟨mul_ne_zero hp0 hq0⟩
  haveI : NeZero (p ^ a * q ^ b) := ⟨mul_ne_zero (pow_ne_zero a hp0) (pow_ne_zero b hq0)⟩
  set d : ℕ := p ^ (a - 1) * q ^ (b - 1) with hd
  have hdpos : 0 < d := by
    rw [hd]
    positivity
  have hd0 : d ≠ 0 := ne_of_gt hdpos
  have hpa : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [pow_succ]
  have hqb : q ^ b = q ^ (b - 1) * q := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [pow_succ]
  have hN : p ^ a * q ^ b = d * (p * q) := by
    rw [hd, hpa, hqb]
    ring
  have hβ : IsPrimitiveRoot (α ^ d) (p * q) := by
    have h := hα.pow_of_dvd hd0 ⟨p * q, hN⟩
    have hdiv : p ^ a * q ^ b / d = p * q := by
      rw [hN, Nat.mul_div_cancel_left _ hdpos]
    rwa [hdiv] at h
  obtain ⟨ψ, hψ⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional p q hp hq hpqne (α ^ d) hβ
  obtain ⟨col, hcol⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring p q hqp hp4 hq4
  set g : Polynomial ℤ := Polynomial.cyclotomic (p * q) ℤ with hg
  set f : Polynomial ℤ := g.comp (Polynomial.X ^ d) with hf
  set D : ℕ := g.natDegree with hD
  set w : ℕ → ZMod p := fun k => ψ ⟨(α ^ d) ^ (k / d), pow_mem (Algebra.self_mem_adjoin_singleton ℤ (α ^ d)) (k / d)⟩ with hw
  have hgmonic : g.Monic := Polynomial.cyclotomic.monic _ _
  have hgaevel : Polynomial.aeval (α ^ d) g = 0 := by
    rw [hg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact IsPrimitiveRoot.isRoot_cyclotomic (by positivity) hβ
  have hDval : D = (p - 1) * (q - 1) := by
    rw [hD, hg, Polynomial.natDegree_cyclotomic, Nat.totient_mul (by
      exact (Nat.coprime_primes hp hq).mpr hpqne), Nat.totient_prime hp, Nat.totient_prime hq]
  have hfdeg : f.natDegree = D * d := by
    rw [hf, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hD]
  have hmindeg : (minpoly ℤ α).natDegree = f.natDegree := by
    have hint : IsIntegral ℤ α := by
      refine ⟨Polynomial.X ^ (p ^ a * q ^ b) - 1, ?_, ?_⟩
      · simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (show p ^ a * q ^ b ≠ 0 by positivity)
      · simp [hα.pow_eq_one]
    have hmap : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ α := by
      simpa using (minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hint).symm
    have hminQ : minpoly ℚ α = Polynomial.cyclotomic (p ^ a * q ^ b) ℚ :=
      (hα.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (by positivity))).symm
    have hdeg1 : (minpoly ℤ α).natDegree = (p ^ a * q ^ b).totient := by
      have h1 := congrArg Polynomial.natDegree hmap
      rw [hminQ, Polynomial.natDegree_cyclotomic] at h1
      rwa [(minpoly.monic hint).natDegree_map _] at h1
    rw [hdeg1, hfdeg, hDval, Nat.totient_mul (by
      exact ((Nat.coprime_primes hp hq).mpr hpqne).pow a b),
      Nat.totient_prime_pow hp ha, Nat.totient_prime_pow hq hb, hd]
    ring
  refine Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion α f
    (hgmonic.comp (Polynomial.monic_X_pow d) (by simp [hd0])) ?_ hmindeg p (p ^ a * q ^ b)
    (by positivity) w ?_ ?_ col ?_
  · rw [hf, Polynomial.aeval_comp]
    simp [hgaevel]
  · intro n
    have hdiv : (n + p ^ a * q ^ b) / d = n / d + p * q := by
      rw [hN, Nat.add_mul_div_left n (p * q) hdpos]
    show ψ ⟨(α ^ d) ^ ((n + p ^ a * q ^ b) / d), _⟩ = ψ ⟨(α ^ d) ^ (n / d), _⟩
    congr 1
    apply Subtype.ext
    show (α ^ d) ^ ((n + p ^ a * q ^ b) / d) = (α ^ d) ^ (n / d)
    rw [hdiv, pow_add, hβ.pow_eq_one, mul_one]
  · intro n
    have hsum0 : ∑ j ∈ Finset.range (D + 1), g.coeff j • w (n + d * j) = 0 := by
      have hterm : ∀ j : ℕ, g.coeff j • w (n + d * j)
          = ψ (g.coeff j • ⟨(α ^ d) ^ (n / d + j),
              pow_mem (Algebra.self_mem_adjoin_singleton ℤ (α ^ d)) (n / d + j)⟩) := by
        intro j
        have hdiv : (n + d * j) / d = n / d + j := Nat.add_mul_div_left n j hdpos
        show g.coeff j • ψ ⟨(α ^ d) ^ ((n + d * j) / d), _⟩ = _
        rw [hdiv, ← AddMonoidHom.map_zsmul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← map_sum]
      have hzero : (∑ j ∈ Finset.range (D + 1), g.coeff j •
          ⟨(α ^ d) ^ (n / d + j),
            pow_mem (Algebra.self_mem_adjoin_singleton ℤ (α ^ d)) (n / d + j)⟩ :
          Algebra.adjoin ℤ ({α ^ d} : Set ℂ)) = 0 := by
        apply Subtype.ext
        show ((∑ j ∈ Finset.range (D + 1), g.coeff j •
          ⟨(α ^ d) ^ (n / d + j),
            pow_mem (Algebra.self_mem_adjoin_singleton ℤ (α ^ d)) (n / d + j)⟩ :
          Algebra.adjoin ℤ ({α ^ d} : Set ℂ)) : ℂ) = ((0 :
          Algebra.adjoin ℤ ({α ^ d} : Set ℂ)) : ℂ)
        simp only [ZeroMemClass.coe_zero]
        show (Algebra.adjoin ℤ ({α ^ d} : Set ℂ)).subtype _ = 0
        rw [map_sum]
        have hcoe : ∀ j : ℕ, (Algebra.adjoin ℤ ({α ^ d} : Set ℂ)).subtype ((g.coeff j •
            ⟨(α ^ d) ^ (n / d + j),
              pow_mem (Algebra.self_mem_adjoin_singleton ℤ (α ^ d)) (n / d + j)⟩ :
            Algebra.adjoin ℤ ({α ^ d} : Set ℂ)))
            = (α ^ d) ^ (n / d) * (g.coeff j • (α ^ d) ^ j) := by
          intro j
          show ((g.coeff j •
            ⟨(α ^ d) ^ (n / d + j),
              pow_mem (Algebra.self_mem_adjoin_singleton ℤ (α ^ d)) (n / d + j)⟩ :
            Algebra.adjoin ℤ ({α ^ d} : Set ℂ)) : ℂ)
            = (α ^ d) ^ (n / d) * (g.coeff j • (α ^ d) ^ j)
          simp [pow_add, zsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl (fun j _ => hcoe j), ← Finset.mul_sum]
        have h2 : ∑ j ∈ Finset.range (D + 1), g.coeff j • (α ^ d) ^ j = 0 := by
          rw [← Polynomial.aeval_eq_sum_range]
          exact hgaevel
        rw [h2, mul_zero]
      rw [hzero, map_zero]
    have hcoeff : ∀ i : ℕ, f.coeff i
        = ∑ j ∈ Finset.range (D + 1), if i = d * j then g.coeff j else 0 := by
      intro i
      have hfexp : f = ∑ j ∈ Finset.range (D + 1),
          Polynomial.C (g.coeff j) * Polynomial.X ^ (d * j) := by
        conv_lhs => rw [hf, hg]
        rw [Polynomial.as_sum_range_C_mul_X_pow (Polynomial.cyclotomic (p * q) ℤ)]
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.X_comp, ← pow_mul, hg]
      rw [hfexp]
      have hcs := map_sum (Polynomial.lcoeff ℤ i)
        (fun j => Polynomial.C (g.coeff j) * Polynomial.X ^ (d * j)) (Finset.range (D + 1))
      simp only [Polynomial.lcoeff_apply] at hcs
      rw [hcs]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Polynomial.coeff_C_mul_X_pow]
    have hsumrange : ∑ i ∈ Finset.range f.natDegree, f.coeff i • w (n + i)
        = ∑ j ∈ Finset.range D, g.coeff j • w (n + d * j) := by
      rw [hfdeg]
      have step1 : ∀ i : ℕ, f.coeff i • w (n + i)
          = ∑ j ∈ Finset.range (D + 1),
            if i = d * j then g.coeff j • w (n + i) else 0 := by
        intro i
        rw [hcoeff i, Finset.sum_smul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : i = d * j
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, zero_smul]
      rw [Finset.sum_congr rfl (fun i _ => step1 i), Finset.sum_comm]
      rw [Finset.sum_range_succ]
      have hlast : (∑ i ∈ Finset.range (D * d),
          if i = d * D then g.coeff D • w (n + i) else 0) = 0 := by
        rw [Finset.sum_ite_eq' (Finset.range (D * d)) (d * D)
          (fun i => g.coeff D • w (n + i))]
        rw [if_neg]
        simp only [Finset.mem_range, not_lt]
        rw [mul_comm D d]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [Finset.sum_ite_eq' (Finset.range (D * d)) (d * j)
        (fun i => g.coeff j • w (n + i))]
      rw [if_pos]
      simp only [Finset.mem_range]
      have : d * j < d * D := by
        exact (Nat.mul_lt_mul_left hdpos).mpr hj
      rwa [mul_comm D d]
    rw [hsumrange]
    have htop : w (n + f.natDegree) = w (n + d * D) := by
      rw [hfdeg, mul_comm D d]
    rw [htop]
    rw [Finset.sum_range_succ] at hsum0
    have hcoeffD : g.coeff D = 1 := hgmonic.coeff_natDegree
    rw [hcoeffD, one_smul] at hsum0
    exact eq_neg_of_add_eq_zero_right hsum0
  · intro t i _
    have hwi : w i = if q ∣ i / d then 1 - (q : ZMod p) else 1 := hψ (i / d)
    rw [hwi]
    by_cases h : q ∣ i / d
    · rw [if_pos h]
      exact ⟨(hcol t).2.2.1, (hcol t).2.2.2⟩
    · rw [if_neg h]
      exact ⟨(hcol t).1, (hcol t).2.1⟩
