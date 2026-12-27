import Mathlib
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional
import Conjectures.ArxivProblems.CayleyFourPolynomialWeightsRecurrenceColoringCriterion
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring


import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring
-- Adapted from CayleyFourCyclotomicPqTraceFunctional and CayleyFourAdditiveZmodStepColoringCriterion.

open Polynomial

private def wgt (p q j : ℕ) : ZMod p :=
  if q ∣ j then 1 - (q : ZMod p) else 1

private def Lfun (p q : ℕ) (f : Polynomial (ZMod p)) : ZMod p :=
  f.sum fun j c => c * wgt p q j

private lemma Lfun_add (p q : ℕ) (f g : Polynomial (ZMod p)) :
    Lfun p q (f + g) = Lfun p q f + Lfun p q g := by
  unfold Lfun
  rw [Polynomial.sum_add_index]
  · intro i; simp
  · intro i a b; ring

private lemma Lfun_zero (p q : ℕ) : Lfun p q 0 = 0 := by
  unfold Lfun; simp

private def Lhom (p q : ℕ) : Polynomial (ZMod p) →+ ZMod p where
  toFun := Lfun p q
  map_zero' := Lfun_zero p q
  map_add' := Lfun_add p q

private lemma L_monomial (p q k : ℕ) (c : ZMod p) :
    Lhom p q (monomial k c) = c * wgt p q k := by
  show Lfun p q (monomial k c) = _
  unfold Lfun
  rw [Polynomial.sum_monomial_index]
  simp

private lemma L_C_mul_X_pow (p q k : ℕ) (c : ZMod p) :
    Lhom p q (C c * X ^ k) = c * wgt p q k := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact L_monomial p q k c

private lemma L_X_pow (p q k : ℕ) :
    Lhom p q (X ^ k : Polynomial (ZMod p)) = wgt p q k := by
  have h := L_C_mul_X_pow p q k 1
  simpa using h

private lemma L_C_mul (p q : ℕ) (c : ZMod p) (f : Polynomial (ZMod p)) :
    Lhom p q (C c * f) = c * Lhom p q f := by
  have hf := Polynomial.as_sum_range_C_mul_X_pow f
  calc Lhom p q (C c * f)
      = ∑ i ∈ Finset.range (f.natDegree + 1),
          c * (f.coeff i * wgt p q i) := by
        conv_lhs => rw [hf, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hterm : C c * (C (f.coeff i) * X ^ i)
            = C (c * f.coeff i) * X ^ i := by
          rw [← mul_assoc, ← C_mul]
        rw [hterm, L_C_mul_X_pow]
        ring
    _ = c * Lhom p q f := by
        rw [← Finset.mul_sum]
        congr 1
        conv_rhs => rw [hf, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [L_C_mul_X_pow]

private lemma sum_wgt_range (p q j : ℕ) (hq : 0 < q) :
    ∑ i ∈ Finset.range q, wgt p q (i + j) = 0 := by
  haveI : NeZero q := ⟨by omega⟩
  set i0 : ℕ := (-(j : ZMod q)).val with hi0def
  have hi0lt : i0 < q := ZMod.val_lt _
  have hcast : (i0 : ZMod q) = -(j : ZMod q) := by
    rw [hi0def, ZMod.natCast_val, ZMod.cast_id]
  have hiff : ∀ i : ℕ, q ∣ i + j ↔ (i : ZMod q) = -(j : ZMod q) := by
    intro i
    have h1 : q ∣ i + j ↔ ((i + j : ℕ) : ZMod q) = 0 :=
      Iff.symm (ZMod.natCast_eq_zero_iff _ _)
    rw [h1]
    push_cast
    constructor
    · intro h
      exact eq_neg_of_add_eq_zero_left h
    · intro h
      rw [h, neg_add_cancel]
  have hind : ∑ i ∈ Finset.range q,
      (if q ∣ i + j then (1 : ZMod p) else 0) = 1 := by
    rw [Finset.sum_eq_single i0]
    · rw [if_pos ((hiff i0).mpr hcast)]
    · intro i hi hine
      rw [Finset.mem_range] at hi
      rw [if_neg]
      intro hdvd
      apply hine
      have hci : (i : ZMod q) = (i0 : ZMod q) := by
        rw [(hiff i).mp hdvd, hcast]
      have hvi : (i : ZMod q).val = i := ZMod.val_natCast_of_lt hi
      have hv0 : (i0 : ZMod q).val = i0 := ZMod.val_natCast_of_lt hi0lt
      rw [hci, hv0] at hvi
      exact hvi.symm
    · intro hcon
      rw [Finset.mem_range] at hcon
      exact absurd hi0lt hcon
  have hw : ∀ t : ℕ, wgt p q t
      = 1 - (q : ZMod p) * (if q ∣ t then (1 : ZMod p) else 0) := by
    intro t
    unfold wgt
    split_ifs with h
    · simp
    · simp
  calc ∑ i ∈ Finset.range q, wgt p q (i + j)
      = ∑ i ∈ Finset.range q,
          (1 - (q : ZMod p) * (if q ∣ i + j then (1 : ZMod p) else 0)) :=
        Finset.sum_congr rfl fun i _ => hw (i + j)
    _ = (∑ _i ∈ Finset.range q, (1 : ZMod p))
          - (q : ZMod p) * ∑ i ∈ Finset.range q,
              (if q ∣ i + j then (1 : ZMod p) else 0) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 0 := by
        rw [hind, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, sub_self]

private lemma L_geom_mul (p q : ℕ) (hq : 0 < q) (f : Polynomial (ZMod p)) :
    Lhom p q ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) * f) = 0 := by
  have hf := Polynomial.as_sum_range_C_mul_X_pow f
  calc Lhom p q ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) * f)
      = ∑ j ∈ Finset.range (f.natDegree + 1),
          f.coeff j * Lhom p q
            ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) * X ^ j) := by
        conv_lhs => rw [hf, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hterm : (∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i)
            * (C (f.coeff j) * X ^ j)
            = C (f.coeff j)
              * ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) * X ^ j) := by
          ring
        rw [hterm, L_C_mul]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hN : Lhom p q
            ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) * X ^ j) = 0 := by
          rw [Finset.sum_mul, map_sum]
          calc ∑ i ∈ Finset.range q,
                Lhom p q ((X : Polynomial (ZMod p)) ^ i * X ^ j)
              = ∑ i ∈ Finset.range q, wgt p q (i + j) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [← pow_add, L_X_pow]
            _ = 0 := sum_wgt_range p q j hq
        rw [hN, mul_zero]

private lemma minpoly_int_dvd {α : ℂ} (hα : IsIntegral ℤ α)
    {f : Polynomial ℤ} (hf : Polynomial.aeval α f = 0) :
    minpoly ℤ α ∣ f := by
  have hmonic : (minpoly ℤ α).Monic := minpoly.monic hα
  have hdiv : f %ₘ minpoly ℤ α + minpoly ℤ α * (f /ₘ minpoly ℤ α) = f :=
    Polynomial.modByMonic_add_div f (minpoly ℤ α)
  have hr0 : f %ₘ minpoly ℤ α = 0 := by
    by_contra hr
    have hf1 : minpoly ℤ α ≠ 1 := by
      intro h0
      have h1 := minpoly.aeval ℤ α
      rw [h0] at h1
      simp at h1
    have hdeg : (f %ₘ minpoly ℤ α).natDegree < (minpoly ℤ α).natDegree :=
      Polynomial.natDegree_modByMonic_lt f hmonic hf1
    have haevalr : Polynomial.aeval α (f %ₘ minpoly ℤ α) = 0 := by
      have h1 : Polynomial.aeval α (f %ₘ minpoly ℤ α)
          + Polynomial.aeval α (minpoly ℤ α)
            * Polynomial.aeval α (f /ₘ minpoly ℤ α) = 0 := by
        have h2 := congrArg (Polynomial.aeval α) hdiv
        simpa [map_add, map_mul, hf] using h2
      rw [minpoly.aeval] at h1
      simpa using h1
    have hdvdq : minpoly ℚ α ∣ (f %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ) := by
      apply minpoly.dvd
      rw [Polynomial.aeval_map_algebraMap]
      exact haevalr
    have hmapne : (f %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ) ≠ 0 := by
      intro h0
      apply hr
      have hinj : Function.Injective (algebraMap ℤ ℚ) := by
        rw [algebraMap_int_eq]
        exact Int.cast_injective
      have h2 := Polynomial.map_injective (algebraMap ℤ ℚ) hinj
      apply h2
      rw [h0]
      simp
    have hdegq : (minpoly ℚ α).natDegree
        ≤ ((f %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvdq hmapne
    have hdegf : (minpoly ℚ α).natDegree = (minpoly ℤ α).natDegree := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα]
      exact hmonic.natDegree_map (algebraMap ℤ ℚ)
    have hdegmap : ((f %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ)).natDegree
        ≤ (f %ₘ minpoly ℤ α).natDegree :=
      Polynomial.natDegree_map_le
    omega
  refine ⟨f /ₘ minpoly ℤ α, ?_⟩
  rw [hr0, zero_add] at hdiv
  exact hdiv.symm

private theorem trace517 : (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α : ℂ, IsPrimitiveRoot α (p ^ 2 * q) → ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod p, ∀ n : ℕ, ψ ⟨α ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩ = if q ∣ n then 1 - (q : ZMod p) else 1) := by
  intro p q hp hq hpq α hα
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hqpos : 0 < q := hq.pos
  have hpdvdq : ¬ p ∣ q := by
    intro h
    rcases hq.eq_one_or_self_of_dvd p h with h1 | h1
    · exact hp.ne_one h1
    · exact hpq h1
  have hn0 : p ^ 2 * q ≠ 0 := by positivity
  have hαint : IsIntegral ℤ α := hα.isIntegral (by positivity)
  haveI : NeZero ((p ^ 2 * q : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hn0⟩
  have hminq : minpoly ℚ α = cyclotomic (p ^ 2 * q) ℚ :=
    (hα.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by positivity))).symm
  have hmin : minpoly ℤ α = cyclotomic (p ^ 2 * q) ℤ := by
    have hinj : Function.Injective (algebraMap ℤ ℚ) := by
      rw [algebraMap_int_eq]
      exact Int.cast_injective
    apply Polynomial.map_injective _ hinj
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hαint, hminq,
      Polynomial.map_cyclotomic]
  have hrep : ∀ x : Algebra.adjoin ℤ ({α} : Set ℂ),
      ∃ f : Polynomial ℤ, Polynomial.aeval α f = (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ (Polynomial.aeval α : Polynomial ℤ →ₐ[ℤ] ℂ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ α]
      exact x.2
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, hf⟩
  choose rep hrep using hrep
  have hvanish : ∀ f : Polynomial ℤ, Polynomial.aeval α f = 0 →
      Lhom p q (f.map (Int.castRingHom (ZMod p))) = 0 := by
    intro f hf
    have hdvd : minpoly ℤ α ∣ f := minpoly_int_dvd hαint hf
    rw [hmin] at hdvd
    obtain ⟨h, rfl⟩ := hdvd
    rw [Polynomial.map_mul]
    have hmap : (cyclotomic (p ^ 2 * q) ℤ).map (Int.castRingHom (ZMod p))
        = (∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i)
          * ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) ^ ((p - 1)*p - 1)) := by
      rw [Polynomial.map_cyclotomic_int, show p ^ 2 * q = q * p * p by ring,
        Polynomial.cyclotomic_mul_prime_dvd_eq_pow (ZMod p) (dvd_mul_left p q),
        Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) hpdvdq,
        Polynomial.cyclotomic_prime]
      have hpos : 0 < (p - 1)*p := Nat.mul_pos (by omega) hp.pos
      conv_lhs => rw [← pow_mul, show (p-1)*p = ((p-1)*p-1)+1 by omega, pow_succ]
      ring
    rw [hmap]
    have hterm : ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i)
        * ((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) ^ ((p - 1)*p - 1)))
        * h.map (Int.castRingHom (ZMod p))
        = (∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i)
          * (((∑ i ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ i) ^ ((p - 1)*p - 1))
            * h.map (Int.castRingHom (ZMod p))) := by ring
    rw [hterm]
    exact L_geom_mul p q hqpos _
  have hadd : ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
      Lhom p q ((rep (x + y)).map (Int.castRingHom (ZMod p)))
        = Lhom p q ((rep x).map (Int.castRingHom (ZMod p)))
          + Lhom p q ((rep y).map (Int.castRingHom (ZMod p))) := by
    intro x y
    have hzero : Polynomial.aeval α (rep (x + y) - rep x - rep y) = 0 := by
      have h1 : Polynomial.aeval α (rep (x + y) - rep x - rep y)
          = ((x + y : Algebra.adjoin ℤ ({α} : Set ℂ)) : ℂ) - x - y := by
        simp [map_sub, hrep (x + y), hrep x, hrep y]
      rw [h1]
      push_cast
      ring
    have hL := hvanish _ hzero
    rw [Polynomial.map_sub, Polynomial.map_sub, map_sub, map_sub] at hL
    linear_combination hL
  refine ⟨AddMonoidHom.mk' (fun x =>
    Lhom p q ((rep x).map (Int.castRingHom (ZMod p)))) hadd, ?_⟩
  intro n
  show Lhom p q ((rep ⟨α ^ n,
    pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩).map
      (Int.castRingHom (ZMod p))) = _
  have hzero : Polynomial.aeval α
      (rep ⟨α ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩
        - X ^ n) = 0 := by
    have h1 : Polynomial.aeval α
        (rep ⟨α ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩
          - X ^ n)
        = α ^ n - α ^ n := by
      simp [map_sub, hrep ⟨α ^ n,
        pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩]
    rw [h1, sub_self]
  have hL := hvanish _ hzero
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    map_sub, L_X_pow] at hL
  have hw : wgt p q n = if q ∣ n then 1 - (q : ZMod p) else 1 := rfl
  rw [hw] at hL
  linear_combination hL



private theorem add517 : (∀ α : ℂ,
      (∃ m : ℕ, ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m,
        ∃ S : Finset (ZMod m), ∃ col : ZMod m → Fin 4,
          (∀ n : ℕ,
            ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) ∈ S ∧
            -(ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n)) ∈ S) ∧
          ∀ t : ZMod m, ∀ s ∈ S, col (t + s) ≠ col t) →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) →
            c x ≠ c y) := by
  rintro a ⟨m,f,S,c,h,t⟩
  let b : Algebra.adjoin ℤ ({a} : Set ℂ) := ⟨a,Algebra.self_mem_adjoin_singleton ℤ a⟩
  refine ⟨fun x => c (f x),?_⟩
  rintro x y ⟨n,e⟩
  have u : f (y-x) ∈ S := by
    rcases e with e|e
    · rw [show y-x = b^n from Subtype.ext (by simpa [b] using e)]
      exact (h n).1
    · rw [show y-x = -(b^n) from Subtype.ext (by simpa [b] using e),map_neg]
      exact (h n).2
  simpa [map_sub] using (t (f x) _ u).symm


theorem Conjectures.ArxivProblems.CayleyFourCyclotomicPSquaredQPrimitiveRootColoring : (∀ p q : ℕ, p.Prime → q.Prime → q < p → p % 4 = 3 → q % 4 = 3 → ∀ α : ℂ, IsPrimitiveRoot α (p ^ 2 * q) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  intro P Q hP hQ hQP hP4 hQ4 α hα
  obtain ⟨ψ,hψ⟩ := trace517 P Q hP hQ (ne_of_gt hQP) α hα
  obtain ⟨col,hcol⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring P Q hQP hP4 hQ4
  apply add517 α
  refine ⟨P, ψ, {1, -1, 1 - (Q : ZMod P), -(1 - (Q : ZMod P))}, col, ?_, ?_⟩
  · intro n
    have hval : ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
        Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) =
        if Q ∣ n then 1 - (Q : ZMod P) else 1 := by
      have e : (⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
          Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n =
          ⟨α ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩ := by
        ext
        simp
      rw [e]
      exact hψ n
    rw [hval]
    by_cases hn : Q ∣ n <;> simp [hn]
  · intro t s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact (hcol t).1
    · rw [show t + -1 = t - 1 by ring]
      exact (hcol t).2.1
    · exact (hcol t).2.2.1
    · rw [show t + -(1 - (Q : ZMod P)) = t - (1 - (Q : ZMod P)) by ring]
      exact (hcol t).2.2.2

