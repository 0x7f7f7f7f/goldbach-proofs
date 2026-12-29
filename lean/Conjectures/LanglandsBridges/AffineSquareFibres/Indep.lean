import Mathlib

namespace SqAff
open MvPolynomial

theorem indep {k : Type*} [Field k] [CharP k 2] [IsAlgClosed k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (b : Fin n → k) (red : ∀ d : Finset (Fin n) → k, ∃ r : (Fin n →₀ ℕ) → k,
      (∀ u, (∀ i, u i ≤ 1) → r u = d u.support) ∧
      ∀ u i, r (u + Finsupp.single i 2) = b i * r u + ∑ j, A i j * r (u + Finsupp.single j 1)) :
      let X : Fin n → MvPolynomial (Fin n) k := MvPolynomial.X
      let f := fun i : Fin n =>
        X i ^ 2 - (MvPolynomial.C (b i) + ∑ j : Fin n, MvPolynomial.C (A i j) * X j)
      let I := Ideal.span (Set.range f)
      let B := fun s : Finset (Fin n) => Ideal.Quotient.mk I (∏ i ∈ s, X i)
      LinearIndependent k B := by
  classical
  intro X f I B
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  let d := fun t : Finset (Fin n) => if t = s then (1 : k) else 0
  obtain ⟨r, hr, hrec⟩ := red d
  let φ : MvPolynomial (Fin n) k →ₗ[k] k := (basisMonomials (Fin n) k).constr k r
  have hφ (u : Fin n →₀ ℕ) (a : k) : φ (monomial u a) = a * r u := by
    have h := (basisMonomials (Fin n) k).constr_basis k r u
    rw [coe_basisMonomials] at h
    have hm : monomial u a = a • (monomial u (1 : k)) := by
      rw [smul_eq_C_mul, C_mul_monomial, mul_one]
    rw [hm, map_smul, smul_eq_mul, show φ (monomial u 1) = r u from h]
  have kill (i : Fin n) (p : MvPolynomial (Fin n) k) : φ (p * f i) = 0 := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | monomial u a =>
      unfold f X
      rw [mul_sub, mul_add, Finset.mul_sum, map_sub, map_add, map_sum,
        X_pow_eq_monomial, monomial_mul_monomial, mul_one, hφ, hrec,
        mul_comm _ (C _), C_mul_monomial, hφ, mul_add, Finset.mul_sum]
      apply sub_eq_zero.mpr
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc (monomial u a), mul_comm _ (C _), C_mul_monomial, MvPolynomial.X,
          monomial_mul_monomial, mul_one, hφ]
        ring
  have vanish (z : MvPolynomial (Fin n) k) (hz : z ∈ I) :
      ∀ p : MvPolynomial (Fin n) k, φ (p * z) = 0 := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact kill i
    | zero => simp
    | add x y _ _ hx hy =>
      intro p
      rw [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      intro p
      rw [smul_eq_mul, ← mul_assoc, hx]
  have mon (t : Finset (Fin n)) : φ (∏ i ∈ t, X i) = d t := by
    let u := ∑ i ∈ t, Finsupp.single i (1 : ℕ)
    have hu (i : Fin n) : u i = if i ∈ t then 1 else 0 := by
      simp [u, Finsupp.single_apply]
    have hs : u.support = t := by
      ext i
      simp [Finsupp.mem_support_iff, hu]
    have hm : (∏ i ∈ t, X i) = monomial u (1 : k) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod, hs]
      exact Finset.prod_congr rfl fun i hi => by rw [hu, ite_eq_left hi, pow_one]
    rw [hm, hφ, one_mul, hr u (fun i => by rw [hu]; split <;> simp), hs]
  let z := ∑ t : Finset (Fin n), g t • (∏ i ∈ t, X i)
  have hz : z ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ k I z = 0
    simp only [z, map_sum, map_smul]
    exact hg
  have h := vanish z hz 1
  simp only [one_mul, z, map_sum, map_smul, mon, smul_eq_mul] at h
  simpa [d] using h

end SqAff
