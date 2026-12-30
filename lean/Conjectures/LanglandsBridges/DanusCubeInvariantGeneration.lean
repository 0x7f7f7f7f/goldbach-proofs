import Mathlib

theorem Conjectures.LanglandsBridges.DanusCubeInvariantGeneration : (∀ (k : Type) [Field k] (w : k), IsPrimitiveRoot w 3 →
    ∀ p : MvPolynomial (Fin 2) k,
    MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.C (w ^ (i.val + 1)) * MvPolynomial.X i) p = p →
    p ∈ Algebra.adjoin k ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 3,
      MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k))) := by
  intro k _ w hw p hp
  let σ := MvPolynomial.eval₂ (MvPolynomial.C (R := k) (σ := Fin 2))
    (fun i => MvPolynomial.C (w ^ (i.val + 1)) * MvPolynomial.X i)
  have hmon : ∀ (d : Fin 2 →₀ ℕ) (c : k),
      σ (MvPolynomial.monomial d c) = MvPolynomial.monomial d (c * w ^ (d 0 + 2 * d 1)) := by
    intro d c
    rw [show σ = MvPolynomial.eval₂ MvPolynomial.C
      (fun i => MvPolynomial.C (w ^ (i.val + 1)) * MvPolynomial.X i) from rfl]
    rw [MvPolynomial.eval₂_monomial]
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => by simp)]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, mul_pow, ← map_pow]
    rw [show (MvPolynomial.C c : MvPolynomial (Fin 2) k) *
        (MvPolynomial.C ((w ^ 1) ^ d 0) * MvPolynomial.X 0 ^ d 0 *
        (MvPolynomial.C ((w ^ 2) ^ d 1) * MvPolynomial.X 1 ^ d 1)) =
        MvPolynomial.C (c * w ^ (d 0 + 2 * d 1)) *
        (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) by
      simp only [pow_one, ← pow_mul, pow_add, map_mul]
      ring]
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => by simp),
      Fin.prod_univ_two]
  have hcoeff : ∀ d : Fin 2 →₀ ℕ,
      (σ p).coeff d = p.coeff d * w ^ (d 0 + 2 * d 1) := by
    intro d
    conv_lhs => rw [p.as_sum]
    have hsum : σ (∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e)) =
        ∑ e ∈ p.support, σ (MvPolynomial.monomial e (p.coeff e)) :=
      MvPolynomial.eval₂_sum _ _ _ _
    rw [hsum, MvPolynomial.coeff_sum]
    simp only [hmon, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ p.support
    · simp [hd]
    · simp [hd, MvPolynomial.notMem_support_iff.mp hd]
  have hdvd : ∀ d ∈ p.support, 3 ∣ d 0 + 2 * d 1 := by
    intro d hd
    have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have heq : p.coeff d * w ^ (d 0 + 2 * d 1) = p.coeff d := by
      rw [← hcoeff d, show σ p = p from hp]
    have hpow : w ^ (d 0 + 2 * d 1) = 1 :=
      mul_left_cancel₀ hne (by simpa using heq)
    exact hw.dvd_of_pow_eq_one (d 0 + 2 * d 1) hpow
  let A : Subalgebra k (MvPolynomial (Fin 2) k) :=
    Algebra.adjoin k ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 3,
      MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k))
  have hx0 : (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) k) ∈ A :=
    Algebra.subset_adjoin (by simp)
  have hx1 : (MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 2) k) ∈ A :=
    Algebra.subset_adjoin (by simp)
  have hx01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ A :=
    Algebra.subset_adjoin (by simp)
  rw [p.as_sum]
  refine A.sum_mem fun d hd => ?_
  have hmod : d 0 % 3 = d 1 % 3 := by
    obtain ⟨m, hm⟩ := hdvd d hd
    omega
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => by simp),
    Fin.prod_univ_two]
  have hc : (MvPolynomial.C (p.coeff d) : MvPolynomial (Fin 2) k) ∈ A :=
    A.algebraMap_mem (p.coeff d)
  have hmon_eq : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 * MvPolynomial.X 1 ^ d 1 =
      (MvPolynomial.X 0 ^ 3) ^ (d 0 / 3) * (MvPolynomial.X 1 ^ 3) ^ (d 1 / 3) *
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ (d 0 % 3) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h0 : d 0 = 3 * (d 0 / 3) + d 0 % 3 := by omega
    have h1 : d 1 = 3 * (d 1 / 3) + d 0 % 3 := by omega
    conv_lhs => rw [h0, h1]
    rw [pow_add, pow_add]
    ring
  rw [hmon_eq]
  exact A.mul_mem hc (A.mul_mem (A.mul_mem (A.pow_mem hx0 _) (A.pow_mem hx1 _)) (A.pow_mem hx01 _))
