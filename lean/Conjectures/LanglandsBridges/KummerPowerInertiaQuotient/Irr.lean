import Mathlib

namespace InQuot
open Polynomial AdjoinRoot

-- Adapt the norm argument of Andrew Yang's Mathlib.FieldTheory.KummerPolynomial
-- to arbitrary positive exponents by applying the given homomorphism.
theorem irr {K : Type*} [Field K] (v : Kˣ →* Multiplicative ℤ) (t : Kˣ)
    (ht : Multiplicative.toAdd (v t) = 1) (d : ℕ) (hd : 0 < d) :
    Irreducible ((Polynomial.X : Polynomial K) ^ d - Polynomial.C (t : K)) := by
  have hu : ¬ IsUnit (X ^ d - C (t : K)) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hd, Nat.cast_eq_zero]
    exact hd.ne'
  have hn := X_pow_sub_C_ne_zero hd (t : K)
  obtain ⟨g, hg, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  have key : (Algebra.norm K (AdjoinRoot.root g)) ^ d = (t : K) ^ g.natDegree := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdiv (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at h
    rw [← map_pow, h, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (powerBasis hg.ne_zero).finrank, powerBasis_dim hg.ne_zero]
  have hne : Algebra.norm K (AdjoinRoot.root g) ≠ 0 := by
    intro h
    rw [h, zero_pow hd.ne'] at key
    exact pow_ne_zero _ t.ne_zero key.symm
  let u := Units.mk0 _ hne
  have he : u ^ d = t ^ g.natDegree := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact key
  have hv := congrArg (fun a => Multiplicative.toAdd (v a)) he
  simp only [map_pow, toAdd_pow, ht, nsmul_eq_mul, mul_one] at hv
  have hdvd : (d : ℤ) ∣ (g.natDegree : ℤ) := ⟨_, hv.symm⟩
  have hgd : d ∣ g.natDegree := by exact_mod_cast hdvd
  have hle := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hg)) hgd
  exact (associated_of_dvd_of_natDegree_le hdiv hn
    ((natDegree_X_pow_sub_C (t : K)).le.trans hle)).irreducible hg

end InQuot
