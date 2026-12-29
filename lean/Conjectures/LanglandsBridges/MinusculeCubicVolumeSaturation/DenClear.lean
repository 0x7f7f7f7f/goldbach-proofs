import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Descent

noncomputable section
open scoped Classical
namespace MCV

private theorem degree_mem {L : Type} [Field L] [Algebra ℚ L] (f : P →ₐ[ℚ] L)
    (D : Subring L) {s : L} (hs : s ∈ D)
    (hc : ∀ r : ℚ, f (MvPolynomial.C r) ∈ D)
    (hx : ∀ i : I × I, s * f (MvPolynomial.X i) ∈ D)
    (n : ℕ) (p : P) (hp : p.totalDegree ≤ n) : s ^ n * f p ∈ D := by
  rw [p.as_sum, map_sum, Finset.mul_sum]
  refine D.sum_mem fun e he => ?_
  have hdeg : (∑ i ∈ e.support, e i) ≤ n := (MvPolynomial.le_totalDegree he).trans hp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdeg
  have hm : (∏ i ∈ e.support, (s * f (MvPolynomial.X i)) ^ e i) ∈ D :=
    D.prod_mem fun i _ => D.pow_mem (hx i) _
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, pow_add]
  simp only [map_pow]
  convert D.mul_mem (D.mul_mem (hc (p.coeff e)) (D.pow_mem hs r)) hm using 1
  ring

private theorem scalar_entry {K L ι : Type} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (S : Subring K)
    (i₀ : ι) (z : K) :
    algebraMap K L z ∈ S.matrix.comap (Algebra.leftMulMatrix b).toRingHom ↔ z ∈ S := by
  let M := Algebra.leftMulMatrix b
  change (∀ i j, M (algebraMap K L z) i j ∈ S) ↔ z ∈ S
  have he : M (algebraMap K L z) = z • (1 : Matrix ι ι K) := by
    rw [← map_one M, ← map_smul, Algebra.smul_def, mul_one]
  rw [he]
  constructor
  · intro h
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h i₀ i₀
  · intro hz i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split
    · simpa only [mul_one] using hz
    · rw [mul_zero]
      exact S.zero_mem

theorem den_clear (S K : Type) [CommRing S] [IsDomain S] [Algebra ℚ S]
    [Field K] [Algebra S K] [IsFractionRing S K]
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra ℚ L]
    (f : P →ₐ[ℚ] L) :
    ∃ q : S, q ≠ 0 ∧ ∀ (n : ℕ) (p : P), p.totalDegree ≤ n →
      ∀ z : K, f p = algebraMap K L z →
        ∃ r : S, algebraMap S K r = algebraMap S K q ^ n * z := by
  let ι := Fin (Module.finrank K L)
  let i₀ : ι := ⟨0, Module.finrank_pos⟩
  let b : Module.Basis ι K L := Module.finBasis K L
  let M := Algebra.leftMulMatrix b
  let D : Subring L := (algebraMap S K).range.matrix.comap M.toRingHom
  let ρ := (algebraMap K L).comp (algebraMap S K)
  have hs (z : K) : algebraMap K L z ∈ D ↔ z ∈ (algebraMap S K).range :=
    scalar_entry b _ i₀ z
  have hρ (r : S) : ρ r ∈ D := (hs _).mpr ⟨r, rfl⟩
  have hc (r : ℚ) : f (MvPolynomial.C r) ∈ D := by
    rw [MvPolynomial.C_eq_algebraMap, f.commutes, ← ρ.map_rat_algebraMap]
    exact hρ _
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S)
    (fun u : (I × I) × ι × ι => M (f (MvPolynomial.X u.1)) u.2.1 u.2.2)
  have hx (i : I × I) : ρ q * f (MvPolynomial.X i) ∈ D := by
    change ∀ j l : ι, M (algebraMap K L (algebraMap S K q) * f (MvPolynomial.X i)) j l ∈
      (algebraMap S K).range
    intro j l
    rw [← Algebra.smul_def, map_smul, Matrix.smul_apply, smul_eq_mul]
    have h := hq (i,j,l)
    rw [Algebra.smul_def] at h
    exact h
  refine ⟨q, nonZeroDivisors.coe_ne_zero q, ?_⟩
  intro n p hp z hz
  apply RingHom.mem_range.mp
  apply (hs _).mp
  rw [map_mul, map_pow, ← hz]
  exact degree_mem f D (hρ q) hc hx n p hp

end MCV
