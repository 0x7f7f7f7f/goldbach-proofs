import Mathlib
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional
import Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantQOneModFourColoring

theorem Conjectures.ArxivProblems.CayleyFourCyclotomicTwoPrimePowerPrimitiveRootColoring : ∀ p a e : ℕ, p.Prime → p % 2 = 1 → 1 ≤ a → 1 ≤ e → ∀ α : ℂ, IsPrimitiveRoot α (2 ^ e * p ^ a) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro p a e hp hp2 ha he α hα
  have hppos : 0 < p := hp.pos
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpne2 : p ≠ 2 := by
    intro h
    rw [h] at hp2
    norm_num at hp2
  obtain ⟨col, hcol⟩ : ∃ col : ZMod p → Fin 4, ∀ t : ZMod p, col (t + 1) ≠ col t ∧ col (t - 1) ≠ col t := by
    by_cases hp3 : p = 3
    · subst hp3
      exact ⟨fun t : ZMod 3 => if t = 0 then 0 else if t = 1 then 1 else 2, by decide⟩
    · by_cases hp5 : p = 5
      · subst hp5
        exact ⟨fun t : ZMod 5 => if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 0 else if t = 3 then 1 else 2, by decide⟩
      · have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hpmod with hp1 | hp3mod
        · obtain ⟨col, hcol⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantQOneModFourColoring p 5 (by norm_num) (by have h2 := hp.two_le; omega) (Or.inl hp1) (by norm_num)
          exact ⟨col, fun t => ⟨(hcol t).1, (hcol t).2.1⟩⟩
        · obtain ⟨col, hcol⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring p 3 (by have h2 := hp.two_le; omega) hp3mod (by norm_num)
          exact ⟨col, fun t => ⟨(hcol t).1, (hcol t).2.1⟩⟩
  haveI : NeZero p := ⟨hp0⟩
  haveI : NeZero (2 ^ e * p ^ a) := ⟨by positivity⟩
  set d : ℕ := 2 ^ (e - 1) * p ^ (a - 1) with hd
  have hdpos : 0 < d := by
    rw [hd]
    positivity
  have hd0 : d ≠ 0 := ne_of_gt hdpos
  have hpa : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [pow_succ]
  have h2e : 2 ^ e = 2 ^ (e - 1) * 2 := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    rw [pow_succ]
  have hN : 2 ^ e * p ^ a = d * (2 * p) := by
    rw [hd, h2e, hpa]
    ring
  have hβ : IsPrimitiveRoot (α ^ d) (2 * p) := by
    have h := hα.pow_of_dvd hd0 ⟨2 * p, hN⟩
    have hdiv : 2 ^ e * p ^ a / d = 2 * p := by
      rw [hN, Nat.mul_div_cancel_left _ hdpos]
    rwa [hdiv] at h
  have hβ' : IsPrimitiveRoot (α ^ d) (p * 2) := by
    rw [mul_comm]
    exact hβ
  obtain ⟨ψ, hψ⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional p 2 hp (by norm_num) hpne2 (α ^ d) hβ'
  have hβmem : α ^ d ∈ Algebra.adjoin ℤ ({α ^ d} : Set ℂ) :=
    Algebra.self_mem_adjoin_singleton ℤ (α ^ d)
  set g : Polynomial ℤ := Polynomial.cyclotomic (2 * p) ℤ with hg
  set f : Polynomial ℤ := g.comp (Polynomial.X ^ d) with hf
  set D : ℕ := g.natDegree with hD
  set w : ℕ → ZMod p := fun k => ψ ⟨(α ^ d) ^ (k / d), pow_mem hβmem (k / d)⟩ with hw
  have hgmonic : g.Monic := Polynomial.cyclotomic.monic _ _
  have hgaevel : Polynomial.aeval (α ^ d) g = 0 := by
    rw [hg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact IsPrimitiveRoot.isRoot_cyclotomic (by positivity) hβ
  have hcop2p : Nat.Coprime 2 p :=
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have hDval : D = p - 1 := by
    rw [hD, hg, Polynomial.natDegree_cyclotomic, Nat.totient_mul hcop2p,
      Nat.totient_prime hp]
    norm_num
  have hfdeg : f.natDegree = D * d := by
    rw [hf, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hD]
  have hmindeg : (minpoly ℤ α).natDegree = f.natDegree := by
    have hint : IsIntegral ℤ α := by
      refine ⟨Polynomial.X ^ (2 ^ e * p ^ a) - 1, ?_, ?_⟩
      · simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (show 2 ^ e * p ^ a ≠ 0 by positivity)
      · simp [hα.pow_eq_one]
    have hmap : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ α := by
      simpa using (minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hint).symm
    have hminQ : minpoly ℚ α = Polynomial.cyclotomic (2 ^ e * p ^ a) ℚ :=
      (hα.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (by positivity))).symm
    have hdeg1 : (minpoly ℤ α).natDegree = (2 ^ e * p ^ a).totient := by
      have h1 := congrArg Polynomial.natDegree hmap
      rw [hminQ, Polynomial.natDegree_cyclotomic] at h1
      rwa [(minpoly.monic hint).natDegree_map _] at h1
    rw [hdeg1, hfdeg, hDval, Nat.totient_mul (hcop2p.pow e a),
      Nat.totient_prime_pow (by norm_num) he, Nat.totient_prime_pow hp ha, hd]
    ring
  refine Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion α f
    (hgmonic.comp (Polynomial.monic_X_pow d) (by simp [hd0])) ?_ hmindeg p (2 ^ e * p ^ a)
    (by positivity) w ?_ ?_ col ?_
  · rw [hf, Polynomial.aeval_comp]
    simp [hgaevel]
  · intro n
    have hdiv : (n + 2 ^ e * p ^ a) / d = n / d + 2 * p := by
      rw [hN, Nat.add_mul_div_left n (2 * p) hdpos]
    show ψ ⟨(α ^ d) ^ ((n + 2 ^ e * p ^ a) / d), _⟩ = ψ ⟨(α ^ d) ^ (n / d), _⟩
    congr 1
    apply Subtype.ext
    show (α ^ d) ^ ((n + 2 ^ e * p ^ a) / d) = (α ^ d) ^ (n / d)
    rw [hdiv, pow_add, hβ.pow_eq_one, mul_one]
  · intro n
    have hsum0 : ∑ j ∈ Finset.range (D + 1), g.coeff j • w (n + d * j) = 0 := by
      have hterm : ∀ j : ℕ, g.coeff j • w (n + d * j)
          = ψ (g.coeff j • ⟨(α ^ d) ^ (n / d + j),
              pow_mem hβmem (n / d + j)⟩) := by
        intro j
        have hdiv : (n + d * j) / d = n / d + j := Nat.add_mul_div_left n j hdpos
        show g.coeff j • ψ ⟨(α ^ d) ^ ((n + d * j) / d), _⟩ = _
        rw [hdiv, ← AddMonoidHom.map_zsmul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← map_sum]
      have hzero : (∑ j ∈ Finset.range (D + 1), g.coeff j •
          ⟨(α ^ d) ^ (n / d + j),
            pow_mem hβmem (n / d + j)⟩ :
          Algebra.adjoin ℤ ({α ^ d} : Set ℂ)) = 0 := by
        apply Subtype.ext
        show ((∑ j ∈ Finset.range (D + 1), g.coeff j •
          ⟨(α ^ d) ^ (n / d + j),
            pow_mem hβmem (n / d + j)⟩ :
          Algebra.adjoin ℤ ({α ^ d} : Set ℂ)) : ℂ) = ((0 :
          Algebra.adjoin ℤ ({α ^ d} : Set ℂ)) : ℂ)
        simp only [ZeroMemClass.coe_zero]
        show (Algebra.adjoin ℤ ({α ^ d} : Set ℂ)).subtype _ = 0
        rw [map_sum]
        have hcoe : ∀ j : ℕ, (Algebra.adjoin ℤ ({α ^ d} : Set ℂ)).subtype ((g.coeff j •
            ⟨(α ^ d) ^ (n / d + j),
              pow_mem hβmem (n / d + j)⟩ :
            Algebra.adjoin ℤ ({α ^ d} : Set ℂ)))
            = (α ^ d) ^ (n / d) * (g.coeff j • (α ^ d) ^ j) := by
          intro j
          show ((g.coeff j •
            ⟨(α ^ d) ^ (n / d + j),
              pow_mem hβmem (n / d + j)⟩ :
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
        rw [Polynomial.as_sum_range_C_mul_X_pow (Polynomial.cyclotomic (2 * p) ℤ)]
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
    have hwval : w i = 1 ∨ w i = -1 := by
      show ψ ⟨(α ^ d) ^ (i / d), _⟩ = 1 ∨ ψ ⟨(α ^ d) ^ (i / d), _⟩ = -1
      rw [hψ (i / d)]
      by_cases hdvd : 2 ∣ i / d
      · rw [if_pos hdvd]
        right
        push_cast
        ring
      · rw [if_neg hdvd]
        exact Or.inl rfl
    rcases hwval with h | h <;> rw [h]
    · exact ⟨(hcol t).1, (hcol t).2⟩
    · constructor
      · simpa [sub_eq_add_neg] using (hcol t).2
      · simpa [sub_eq_add_neg] using (hcol t).1
