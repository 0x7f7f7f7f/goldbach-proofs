import Mathlib

namespace SqAff

private theorem reduced_of_squares {R : Type*} [CommRing R] [IsNoetherianRing R]
    (hs : ∀ x : R, ∃ y : R, y ^ 2 = x) : IsReduced R := by
  have hall (m : ℕ) (x : R) : ∃ y : R, y ^ (2 ^ m : ℕ) = x := by
    induction m generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ m ih =>
      obtain ⟨z, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := ih z
      exact ⟨y, by rw [pow_succ, pow_mul]⟩
  obtain ⟨m, hm⟩ := IsNoetherianRing.isNilpotent_nilradical R
  constructor
  intro x hx
  obtain ⟨y, rfl⟩ := hall m x
  have hy := Ideal.pow_mem_pow (mem_nilradical.mpr (IsNilpotent.of_pow hx)) m
  rw [hm] at hy
  exact pow_eq_zero_of_le (Nat.lt_two_pow_self.le) (show y ^ m = 0 from hy)

private theorem square_gen {k R : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
    [CommRing R] [IsNoetherianRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) k)
    (b : Fin n → k) (ha : A.det ≠ 0) (q : MvPolynomial (Fin n) k →+* R)
    (hq : Function.Surjective q)
    (he : ∀ i : Fin n, q (MvPolynomial.X i) ^ 2 =
      q (MvPolynomial.C (b i)) + ∑ j, q (MvPolynomial.C (A i j)) * q (MvPolynomial.X j)) :
    IsReduced R := by
  nontriviality R
  let c : k →+* R := q.comp MvPolynomial.C
  let _ : CharP R 2 := CharP.of_ringHom_of_ne_zero c 2 (by decide)
  let T := (frobenius R 2).range
  have hc (z : k) : c z ∈ T := by
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
    exact ⟨c a, (map_pow c a 2).symm⟩
  let v : Fin n → R := fun i => q (MvPolynomial.X i)
  have hAv (i : Fin n) : (c.mapMatrix A).mulVec v i ∈ T := by
    have h : v i ^ 2 = c (b i) + (c.mapMatrix A).mulVec v i := he i
    rw [eq_sub_of_add_eq' h.symm]
    exact T.sub_mem ⟨v i, rfl⟩ (hc _)
  have hv (i : Fin n) : v i ∈ T := by
    have h : (c.mapMatrix A⁻¹).mulVec ((c.mapMatrix A).mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, ← map_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha),
        map_one, Matrix.one_mulVec]
    rw [← h]
    change (∑ j : Fin n, c (A⁻¹ i j) * (c.mapMatrix A).mulVec v j) ∈ T
    exact T.sum_mem fun j _ => T.mul_mem (hc (A⁻¹ i j)) (hAv j)
  apply reduced_of_squares
  intro x
  obtain ⟨p, rfl⟩ := hq x
  change q p ∈ T
  induction p using MvPolynomial.induction_on with
  | C a => exact hc a
  | add p r hp hr => rw [map_add]; exact T.add_mem hp hr
  | mul_X p i hp => rw [map_mul]; exact T.mul_mem hp (hv i)

theorem reduced {k : Type*} [Field k] [CharP k 2] [IsAlgClosed k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (b : Fin n → k) :
      let X : Fin n → MvPolynomial (Fin n) k := MvPolynomial.X
      let f := fun i : Fin n =>
        X i ^ 2 - (MvPolynomial.C (b i) + ∑ j : Fin n, MvPolynomial.C (A i j) * X j)
      let I := Ideal.span (Set.range f)
      FiniteDimensional k (MvPolynomial (Fin n) k ⧸ I) → A.det ≠ 0 → IsReduced (MvPolynomial (Fin n) k ⧸ I) := by

  intro X f I hfin ha
  let _ := IsNoetherianRing.of_finite k (MvPolynomial (Fin n) k ⧸ I)
  apply square_gen A b ha (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  intro i
  have h : Ideal.Quotient.mk I (f i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  dsimp only [f, X] at h
  rw [map_sub, map_pow, map_add, map_sum, sub_eq_zero] at h
  simpa only [map_mul] using h

end SqAff
