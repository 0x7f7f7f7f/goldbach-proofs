import Mathlib
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional
import Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantOneThreeModFourColoring
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantQOneModFourColoring

theorem Conjectures.ArxivProblems.CayleyFourCyclotomicTwoPrimePowersPrimitiveRootColoring : ∀ p q a b e : ℕ, p.Prime → q.Prime → q < p → p % 2 = 1 → q % 2 = 1 → 1 ≤ a → 1 ≤ b → 1 ≤ e → ∀ α : ℂ, IsPrimitiveRoot α (2 ^ e * p ^ a * q ^ b) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro p q a b e hp hq hqp hp2 hq2 ha hb he α hα
  have key : ∀ P Q A B E : ℕ, P.Prime → Q.Prime → P ≠ Q → P % 2 = 1 → Q % 2 = 1 → 1 ≤ A → 1 ≤ B → 1 ≤ E → (∃ col : ZMod P → Fin 4, ∀ t : ZMod P, col (t + 1) ≠ col t ∧ col (t - 1) ≠ col t ∧ col (t + (1 - (Q : ZMod P))) ≠ col t ∧ col (t - (1 - (Q : ZMod P))) ≠ col t) → ∀ α : ℂ, IsPrimitiveRoot α (2 ^ E * P ^ A * Q ^ B) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
    intro P Q A B E hP hQ hPQ hP2 hQ2 hA hB hE hcol α hα
    have hP0 : P ≠ 0 := hP.ne_zero
    have hQ0 : Q ≠ 0 := hQ.ne_zero
    have hPpos : 0 < P := hP.pos
    have hQpos : 0 < Q := hQ.pos
    haveI : NeZero (P * Q) := ⟨mul_ne_zero hP0 hQ0⟩
    haveI : NeZero (2 ^ E * P ^ A * Q ^ B) := ⟨by positivity⟩
    set d : ℕ := 2 ^ (E - 1) * P ^ (A - 1) * Q ^ (B - 1) with hd
    have hdpos : 0 < d := by
      rw [hd]
      positivity
    have hd0 : d ≠ 0 := ne_of_gt hdpos
    have hPA : P ^ A = P ^ (A - 1) * P := by
      conv_lhs => rw [show A = (A - 1) + 1 by omega]
      rw [pow_succ]
    have hQB : Q ^ B = Q ^ (B - 1) * Q := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega]
      rw [pow_succ]
    have h2E : 2 ^ E = 2 ^ (E - 1) * 2 := by
      conv_lhs => rw [show E = (E - 1) + 1 by omega]
      rw [pow_succ]
    have hN : 2 ^ E * P ^ A * Q ^ B = d * (2 * P * Q) := by
      rw [hd, h2E, hPA, hQB]
      ring
    have hβ : IsPrimitiveRoot (α ^ d) (2 * P * Q) := by
      have h := hα.pow_of_dvd hd0 ⟨2 * P * Q, hN⟩
      have hdiv : 2 ^ E * P ^ A * Q ^ B / d = 2 * P * Q := by
        rw [hN, Nat.mul_div_cancel_left _ hdpos]
      rwa [hdiv] at h
    have hPQodd : Odd (P * Q) := (Nat.odd_iff.mpr hP2).mul (Nat.odd_iff.mpr hQ2)
    have hβhalf : (α ^ d) ^ (P * Q) = -1 := by
      have hsq : ((α ^ d) ^ (P * Q)) ^ 2 = 1 := by
        rw [← pow_mul]
        have h := hβ.pow_eq_one
        rwa [show P * Q * 2 = 2 * P * Q by ring] 
      have hne : (α ^ d) ^ (P * Q) ≠ 1 := by
        intro h
        have hdvd := hβ.dvd_of_pow_eq_one _ h
        have hle := Nat.le_of_dvd (by positivity) hdvd
        have hPQpos : 0 < P * Q := Nat.mul_pos hPpos hQpos
        rw [show 2 * P * Q = 2 * (P * Q) by ring] at hle
        omega
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact absurd h hne
      · exact h
    have hγ : IsPrimitiveRoot (-(α ^ d)) (P * Q) := by
      refine ⟨?_, ?_⟩
      · rw [hPQodd.neg_pow, hβhalf, neg_neg]
      · intro l hl
        have h2l : (α ^ d) ^ (2 * l) = 1 := by
          have h := congrArg (fun z : ℂ => z ^ 2) hl
          simp only [one_pow] at h
          rw [← pow_mul] at h
          rwa [show l * 2 = 2 * l by ring, neg_pow, Even.neg_one_pow ⟨l, by ring⟩, one_mul] at h
        have hdvd := hβ.dvd_of_pow_eq_one _ h2l
        have hdvd2 : 2 * (P * Q) ∣ 2 * l := by
          rwa [show 2 * P * Q = 2 * (P * Q) by ring] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd2
    obtain ⟨ψ, hψ⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional P Q hP hQ hPQ (-(α ^ d)) hγ
    have hβmem : α ^ d ∈ Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ) := by
      have h1 := neg_mem (Algebra.self_mem_adjoin_singleton ℤ (-(α ^ d)))
      simpa using h1
    obtain ⟨col, hcol⟩ := hcol
    set g : Polynomial ℤ := Polynomial.cyclotomic (2 * P * Q) ℤ with hg
    set f : Polynomial ℤ := g.comp (Polynomial.X ^ d) with hf
    set D : ℕ := g.natDegree with hD
    set w : ℕ → ZMod P := fun k => ψ ⟨(α ^ d) ^ (k / d), pow_mem hβmem (k / d)⟩ with hw
    have hgmonic : g.Monic := Polynomial.cyclotomic.monic _ _
    have hgaevel : Polynomial.aeval (α ^ d) g = 0 := by
      rw [hg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact IsPrimitiveRoot.isRoot_cyclotomic (by positivity) hβ
    have hDval : D = (P - 1) * (Q - 1) := by
      have hcop2 : Nat.Coprime 2 (P * Q) :=
        Nat.Coprime.mul_right ((Nat.coprime_primes (by norm_num) hP).mpr (by omega))
          ((Nat.coprime_primes (by norm_num) hQ).mpr (by omega))
      rw [hD, hg, Polynomial.natDegree_cyclotomic,
        show 2 * P * Q = 2 * (P * Q) by ring, Nat.totient_mul hcop2,
        Nat.totient_mul ((Nat.coprime_primes hP hQ).mpr hPQ),
        Nat.totient_prime hP, Nat.totient_prime hQ]
      norm_num
    have hfdeg : f.natDegree = D * d := by
      rw [hf, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hD]
    have hmindeg : (minpoly ℤ α).natDegree = f.natDegree := by
      have hint : IsIntegral ℤ α := by
        refine ⟨Polynomial.X ^ (2 ^ E * P ^ A * Q ^ B) - 1, ?_, ?_⟩
        · simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (show 2 ^ E * P ^ A * Q ^ B ≠ 0 by positivity)
        · simp [hα.pow_eq_one]
      have hmap : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ α := by
        simpa using (minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hint).symm
      have hminQ : minpoly ℚ α = Polynomial.cyclotomic (2 ^ E * P ^ A * Q ^ B) ℚ :=
        (hα.minpoly_eq_cyclotomic_of_irreducible
          (Polynomial.cyclotomic.irreducible_rat (by positivity))).symm
      have hdeg1 : (minpoly ℤ α).natDegree = (2 ^ E * P ^ A * Q ^ B).totient := by
        have h1 := congrArg Polynomial.natDegree hmap
        rw [hminQ, Polynomial.natDegree_cyclotomic] at h1
        rwa [(minpoly.monic hint).natDegree_map _] at h1
      have hcopPQ : Nat.Coprime (2 ^ E * P ^ A) (Q ^ B) :=
        Nat.Coprime.mul_left
          (((Nat.coprime_primes (by norm_num) hQ).mpr (by omega)).pow E B)
          (((Nat.coprime_primes hP hQ).mpr hPQ).pow A B)
      have hcop2P : Nat.Coprime (2 ^ E) (P ^ A) :=
        ((Nat.coprime_primes (by norm_num) hP).mpr (by omega)).pow E A
      rw [hdeg1, hfdeg, hDval, Nat.totient_mul hcopPQ, Nat.totient_mul hcop2P,
        Nat.totient_prime_pow (by norm_num) hE, Nat.totient_prime_pow hP hA,
        Nat.totient_prime_pow hQ hB, hd]
      ring
    refine Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion α f
      (hgmonic.comp (Polynomial.monic_X_pow d) (by simp [hd0])) ?_ hmindeg P (2 ^ E * P ^ A * Q ^ B)
      (by positivity) w ?_ ?_ col ?_
    · rw [hf, Polynomial.aeval_comp]
      simp [hgaevel]
    · intro n
      have hdiv : (n + 2 ^ E * P ^ A * Q ^ B) / d = n / d + 2 * P * Q := by
        rw [hN, Nat.add_mul_div_left n (2 * P * Q) hdpos]
      show ψ ⟨(α ^ d) ^ ((n + 2 ^ E * P ^ A * Q ^ B) / d), _⟩ = ψ ⟨(α ^ d) ^ (n / d), _⟩
      congr 1
      apply Subtype.ext
      show (α ^ d) ^ ((n + 2 ^ E * P ^ A * Q ^ B) / d) = (α ^ d) ^ (n / d)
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
            Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ)) = 0 := by
          apply Subtype.ext
          show ((∑ j ∈ Finset.range (D + 1), g.coeff j •
            ⟨(α ^ d) ^ (n / d + j),
              pow_mem hβmem (n / d + j)⟩ :
            Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ)) : ℂ) = ((0 :
            Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ)) : ℂ)
          simp only [ZeroMemClass.coe_zero]
          show (Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ)).subtype _ = 0
          rw [map_sum]
          have hcoe : ∀ j : ℕ, (Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ)).subtype ((g.coeff j •
              ⟨(α ^ d) ^ (n / d + j),
                pow_mem hβmem (n / d + j)⟩ :
              Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ)))
              = (α ^ d) ^ (n / d) * (g.coeff j • (α ^ d) ^ j) := by
            intro j
            show ((g.coeff j •
              ⟨(α ^ d) ^ (n / d + j),
                pow_mem hβmem (n / d + j)⟩ :
              Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ)) : ℂ)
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
          rw [Polynomial.as_sum_range_C_mul_X_pow (Polynomial.cyclotomic (2 * P * Q) ℤ)]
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
      have hwval : w i = 1 ∨ w i = -1 ∨ w i = 1 - (Q : ZMod P)
          ∨ w i = -(1 - (Q : ZMod P)) := by
        by_cases hev : Even (i / d)
        · have h1 : w i = ψ ⟨(-(α ^ d)) ^ (i / d),
              pow_mem (Algebra.self_mem_adjoin_singleton ℤ (-(α ^ d))) (i / d)⟩ := by
            show ψ ⟨(α ^ d) ^ (i / d), _⟩ = _
            congr 1
            apply Subtype.ext
            show (α ^ d) ^ (i / d) = (-(α ^ d)) ^ (i / d)
            rw [hev.neg_pow]
          rw [h1, hψ (i / d)]
          by_cases hdvd : Q ∣ i / d
          · rw [if_pos hdvd]
            exact Or.inr (Or.inr (Or.inl rfl))
          · rw [if_neg hdvd]
            exact Or.inl rfl
        · have hodd : Odd (i / d) := Nat.not_even_iff_odd.mp hev
          have h1 : w i = -ψ ⟨(-(α ^ d)) ^ (i / d),
              pow_mem (Algebra.self_mem_adjoin_singleton ℤ (-(α ^ d))) (i / d)⟩ := by
            show ψ ⟨(α ^ d) ^ (i / d), _⟩ = _
            have helem : (⟨(α ^ d) ^ (i / d), pow_mem hβmem (i / d)⟩ :
                Algebra.adjoin ℤ ({-(α ^ d)} : Set ℂ))
                = -⟨(-(α ^ d)) ^ (i / d),
                  pow_mem (Algebra.self_mem_adjoin_singleton ℤ (-(α ^ d))) (i / d)⟩ := by
              apply Subtype.ext
              show (α ^ d) ^ (i / d) = -((-(α ^ d)) ^ (i / d))
              rw [hodd.neg_pow, neg_neg]
            rw [helem, map_neg]
          rw [h1, hψ (i / d)]
          by_cases hdvd : Q ∣ i / d
          · rw [if_pos hdvd]
            exact Or.inr (Or.inr (Or.inr rfl))
          · rw [if_neg hdvd]
            exact Or.inr (Or.inl rfl)
      rcases hwval with h | h | h | h <;> rw [h]
      · exact ⟨(hcol t).1, (hcol t).2.1⟩
      · constructor
        · simpa [sub_eq_add_neg] using (hcol t).2.1
        · simpa [sub_eq_add_neg] using (hcol t).1
      · exact ⟨(hcol t).2.2.1, (hcol t).2.2.2⟩
      · constructor
        · simpa [sub_eq_add_neg] using (hcol t).2.2.2
        · simpa [sub_eq_add_neg] using (hcol t).2.2.1
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hqmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hq1 : 1 < q := by
    have h2 := hq.two_le
    omega
  by_cases hq4 : q % 4 = 1
  · exact key p q a b e hp hq (ne_of_gt hqp) hp2 hq2 ha hb he
      (Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantQOneModFourColoring p q hq1 hqp hpmod hq4) α hα
  · have hq3 : q % 4 = 3 := by omega
    rcases hpmod with hp1 | hp3
    · by_cases hp5 : 5 < p
      · exact key p q a b e hp hq (ne_of_gt hqp) hp2 hq2 ha hb he
          (Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantOneThreeModFourColoring p q hqp hp5 hp1 hq3) α hα
      · have hpeq : p = 5 := by
          have h2 := hq.two_le
          omega
        have hqeq : q = 3 := by omega
        subst hpeq
        subst hqeq
        rw [show 2 ^ e * 5 ^ a * 3 ^ b = 2 ^ e * 3 ^ b * 5 ^ a by ring] at hα
        exact key 3 5 b a e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb ha he
          ⟨fun t : ZMod 3 => if t = 0 then 0 else if t = 1 then 1 else 2, by decide⟩ α hα
    · exact key p q a b e hp hq (ne_of_gt hqp) hp2 hq2 ha hb he
        (Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring p q hqp hp3 hq3) α hα
