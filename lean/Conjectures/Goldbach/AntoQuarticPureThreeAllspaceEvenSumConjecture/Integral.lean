import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.Arithmetic

-- SPDX-License-Identifier: Apache-2.0
-- Includes changes from the Apache-2.0 quartic-2 development (gb_agoc_zfourth2_acct1).
-- Power-basis setup adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.

/-!
# The full ring of integers of ℚ(⁴√3)

The power basis has discriminant -2^8 * 3^3.  Apply the Eisenstein index
criterion at 3 with t, then at 2 with t-1.
-/

open Polynomial NumberField Module
open scoped Classical nonZeroDivisors

noncomputable section

namespace Quartic3.Field

def f : ℤ[X] := X^4 - C 3
def fq : ℚ[X] := f.map (algebraMap ℤ ℚ)

lemma f_monic : f.Monic := monic_X_pow_sub_C 3 (by decide)
lemma degree_f : f.natDegree = 4 := natDegree_X_pow_sub_C 3
lemma fq_monic : fq.Monic := f_monic.map _
lemma degree_fq : fq.natDegree = 4 := by rw [fq, f_monic.natDegree_map, degree_f]

lemma eisenstein_f : f.IsEisensteinAt (Ideal.span {(3:ℤ)}) := by
  constructor
  · rw [f_monic.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [degree_f] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [f,coeff_X_pow,coeff_C]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [f,coeff_X_pow,coeff_C]

lemma irreducible_f : Irreducible f :=
  eisenstein_f.irreducible ((Ideal.span_singleton_prime (by decide)).mpr Int.prime_three)
    f_monic.isPrimitive (by rw [degree_f]; decide)

instance : Fact (Irreducible fq) :=
  ⟨(f_monic.irreducible_iff_irreducible_map_fraction_map).mp irreducible_f⟩

abbrev K := AdjoinRoot fq
abbrev O := 𝓞 K
def t : K := AdjoinRoot.root fq

def B : PowerBasis ℚ K := AdjoinRoot.powerBasis fq_monic.ne_zero
lemma B_gen : B.gen = t := rfl
lemma B_dim : B.dim = 4 := degree_fq

theorem rank : finrank ℚ K = 4 := B.finrank.trans B_dim

lemma minpoly_t : minpoly ℚ t = fq := by
  erw [t, AdjoinRoot.minpoly_root fq_monic.ne_zero, fq_monic.leadingCoeff, inv_one, map_one, mul_one]

lemma fq_def : fq = X^4 - C 3 := by rw [fq,f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,map_ofNat]

theorem quart : t^4 = 3 := by
  have h : aeval t fq = 0 := by rw [aeval_def]; exact AdjoinRoot.eval₂_root _
  simpa [fq_def,sub_eq_zero] using h

lemma t_int : IsIntegral ℤ t := ⟨f,f_monic,by simp [f, quart]⟩

lemma minpoly_t_int : minpoly ℤ t = f := by
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t_int, minpoly_t]
  rfl

def root : O := ⟨t, t_int⟩

theorem root_quart : root^4 = 3 := by
  apply FaithfulSMul.algebraMap_injective O K
  rw [map_pow,map_ofNat]
  exact quart

lemma norm_t : Algebra.norm ℚ t = -3 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B
  rw [B_gen, B_dim, minpoly_t] at h
  simp only [fq_def] at h
  norm_num [coeff_X_pow] at h
  exact h

lemma discr_B : Algebra.discr ℚ B.basis = -6912 := by
  erw [Algebra.discr_powerBasis_eq_norm ℚ B, B_gen, minpoly_t, rank]
  simp only [fq_def]
  have hn : Algebra.norm ℚ (4:K) = 4^4 := by
    simpa only [map_ofNat,rank] using Algebra.norm_algebraMap (S := K) (4:ℚ)
  norm_num [derivative_X_pow, norm_t, hn]

lemma adjoin_sub_one (R : Type) [CommRing R] [Algebra R K] :
    Algebra.adjoin R ({t-1}: Set K) = Algebra.adjoin R ({t}: Set K) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact sub_mem (Algebra.subset_adjoin (Set.mem_singleton t)) (one_mem _)
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    have h := add_mem (Algebra.subset_adjoin (R := R) (Set.mem_singleton (t-1))) (one_mem _)
    rwa [sub_add_cancel] at h

def shifted : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (t-1))
  ((adjoin_sub_one ℚ).trans B.adjoin_gen_eq_top)

lemma shifted_gen : shifted.gen = t-1 := rfl

def fs : ℤ[X] := X^4 + C 4 * X^3 + C 6 * X^2 + C 4 * X - C 2

lemma fs_min : minpoly ℤ shifted.gen = fs := by
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [shifted_gen, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (t_int.sub isIntegral_one)]
  have h := minpoly.sub_algebraMap t (1 : ℚ)
  rw [map_one,minpoly_t] at h
  conv_rhs at h => rw [fq_def]
  simp only [h, fs,sub_comp,pow_comp,X_comp,C_comp,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    ]
  simp only [map_one,map_ofNat]
  ring

lemma fs_eisenstein : (minpoly ℤ shifted.gen).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  have hmon := minpoly.monic (show IsIntegral ℤ shifted.gen from t_int.sub isIntegral_one)
  have hd : (minpoly ℤ shifted.gen).natDegree = 4 := by rw [fs_min, fs]; compute_degree!
  constructor
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [hd] at hn
    rw [Ideal.mem_span_singleton,fs_min]
    interval_cases n <;> norm_num [fs,coeff_X_pow,coeff_C,coeff_X]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,fs_min]
    norm_num [fs,coeff_X_pow,coeff_C,coeff_X]

lemma integral_mem {x : K} (hx : IsIntegral ℤ x) :
    x ∈ Algebra.adjoin ℤ ({t} : Set K) := by
  have hint : IsIntegral ℤ B.gen := t_int
  have hm : (minpoly ℤ B.gen).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
    rw [B_gen,minpoly_t_int]
    exact eisenstein_f
  rw [← adjoin_sub_one]
  apply mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B := shifted)
    (n := 8) Int.prime_two (t_int.sub isIntegral_one) hx _ fs_eisenstein
  rw [shifted_gen, adjoin_sub_one]
  apply mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B := B)
    (n := 3) Int.prime_three hint (hx.smul ((2 : ℤ)^8)) _ hm
  have H := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint hx
  erw [discr_B, neg_smul] at H
  rw [neg_mem_iff] at H
  rw [← mul_smul]
  simpa [Algebra.smul_def] using H

lemma adjoin_root : Algebra.adjoin ℤ ({root} : Set O) = ⊤ := by
  apply top_unique
  intro x _
  have hx := integral_mem (x.property)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
  obtain ⟨p,hp⟩ := hx
  refine ⟨p, ?_⟩
  apply FaithfulSMul.algebraMap_injective O K
  erw [← aeval_algebraMap_apply K root p]
  exact hp

lemma root_int : IsIntegral ℤ root := ⟨f,f_monic,by simp [f,root_quart]⟩

def BZ : PowerBasis ℤ O := PowerBasis.ofAdjoinEqTop' root_int adjoin_root
lemma BZ_gen : BZ.gen = root := PowerBasis.ofAdjoinEqTop'_gen _ _
lemma BZ_dim : BZ.dim = 4 := by rw [← BZ.finrank, RingOfIntegers.rank, rank]

def integral : Basis (Fin 4) ℤ O := BZ.basis.reindex (finCongr BZ_dim)
lemma integral_apply (i : Fin 4) : integral i = root^(i:ℕ) := by
  rw [integral, Basis.reindex_apply, PowerBasis.basis_eq_pow, BZ_gen]
  rfl

def basisQ : Basis (Fin 4) ℚ K := B.basis.reindex (finCongr B_dim)
lemma basisQ_apply (i : Fin 4) : basisQ i = t^(i:ℕ) := by
  rw [basisQ, Basis.reindex_apply, PowerBasis.basis_eq_pow, B_gen]
  rfl

theorem discr : NumberField.discr K = -6912 := by
  apply Int.cast_injective (α := ℚ)
  rw [← NumberField.discr_eq_discr K integral]
  change algebraMap ℤ ℚ (Algebra.discr ℤ integral) = _
  erw [
    ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  have he : (integral.localizationLocalization ℚ (nonZeroDivisors ℤ) K :
      Fin 4 → K) = basisQ := by
    funext i
    rw [Basis.localizationLocalization_apply, integral_apply, basisQ_apply, map_pow]
    rfl
  rw [he, basisQ, Basis.coe_reindex, Algebra.discr_reindex, discr_B]
  norm_num

lemma complex_count : InfinitePlace.nrComplexPlaces K = 1 := by
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hs := NumberField.sign_discr K
  rw [discr] at hs
  rw [rank] at hc
  have h : InfinitePlace.nrComplexPlaces K ≤ 2 := by omega
  rw [show Int.sign (-6912) = -1 by decide] at hs
  interval_cases InfinitePlace.nrComplexPlaces K <;> norm_num at *

end Quartic3.Field

end
