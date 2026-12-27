import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Arithmetic
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Power-basis setup adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.

/-!
# Discriminant and an integral generator of the quadratic subfield

Eisenstein at five first removes all denominators away from two. The
remaining saturation at two is proved separately by the relative norm.
-/

open Polynomial NumberField Module
open scoped Classical nonZeroDivisors

noncomputable section

namespace Quartic5.Field

def f : ℤ[X] := X^4 - C 5
def fq : ℚ[X] := f.map (algebraMap ℤ ℚ)

lemma f_monic : f.Monic := monic_X_pow_sub_C 5 (by decide)
lemma degree_f : f.natDegree = 4 := natDegree_X_pow_sub_C 5
lemma fq_monic : fq.Monic := f_monic.map _
lemma degree_fq : fq.natDegree = 4 := by rw [fq, f_monic.natDegree_map, degree_f]

lemma eisenstein_f : f.IsEisensteinAt (Ideal.span {(5:ℤ)}) := by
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
  eisenstein_f.irreducible ((Ideal.span_singleton_prime (by decide)).mpr (by norm_num : Prime (5:ℤ)))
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

lemma fq_def : fq = X^4 - C 5 := by rw [fq,f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,map_ofNat]

theorem quart : t^4 = 5 := by
  have h : aeval t fq = 0 := by rw [aeval_def]; exact AdjoinRoot.eval₂_root _
  simpa [fq_def,sub_eq_zero] using h

lemma t_int : IsIntegral ℤ t := ⟨f,f_monic,by simp [f, quart]⟩

lemma minpoly_t_int : minpoly ℤ t = f := by
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t_int, minpoly_t]
  rfl

def root : O := ⟨t, t_int⟩

theorem root_quart : root^4 = 5 := by
  apply FaithfulSMul.algebraMap_injective O K
  rw [map_pow,map_ofNat]
  exact quart

lemma norm_t : Algebra.norm ℚ t = -5 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B
  rw [B_gen, B_dim, minpoly_t] at h
  simp only [fq_def] at h
  norm_num [coeff_X_pow] at h
  exact h

lemma discr_B : Algebra.discr ℚ B.basis = -32000 := by
  erw [Algebra.discr_powerBasis_eq_norm ℚ B, B_gen, minpoly_t, rank]
  simp only [fq_def]
  have hn : Algebra.norm ℚ (4:K) = 4^4 := by
    simpa only [map_ofNat,rank] using Algebra.norm_algebraMap (S := K) (4:ℚ)
  norm_num [derivative_X_pow, norm_t, hn]

def basisQ : Basis (Fin 4) ℚ K := B.basis.reindex (finCongr B_dim)
lemma basisQ_apply (i : Fin 4) : basisQ i = t^(i:ℕ) := by
  rw [basisQ, Basis.reindex_apply, PowerBasis.basis_eq_pow, B_gen]
  rfl


lemma integral_mul {x : K} (hx : IsIntegral ℤ x) :
    (2:ℤ)^8 • x ∈ Algebra.adjoin ℤ ({t} : Set K) := by
  have hint : IsIntegral ℤ B.gen := t_int
  have hm : (minpoly ℤ B.gen).IsEisensteinAt (Ideal.span {(5 : ℤ)}) := by
    rw [B_gen,minpoly_t_int]
    exact eisenstein_f
  apply mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (n := 3) (by norm_num : Prime (5:ℤ)) hint (hx.smul ((2:ℤ)^8)) _ hm
  have H := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint hx
  erw [discr_B,neg_smul] at H
  rw [neg_mem_iff] at H
  rw [smul_smul]
  simpa [Algebra.smul_def,B_gen] using H

def phi : K := (1+t^2)/2

lemma phi_relation : phi^2 = 1 + phi := by
  unfold phi
  linear_combination quart / 4

lemma phi_int : IsIntegral ℤ phi := by
  refine ⟨X^2 - X - 1,?_,?_⟩
  · rw [sub_sub]
    apply monic_X_pow_sub
    exact lt_of_le_of_lt (degree_add_le _ _) (by norm_num)
  · simp [phi_relation]

def golden : O := ⟨phi,phi_int⟩

lemma golden_rel : golden^2 = 1 + golden := by
  apply FaithfulSMul.algebraMap_injective O K
  rw [map_pow,map_add,map_one]
  exact phi_relation

lemma root_sq : root^2 = 2*golden-1 := by
  apply FaithfulSMul.algebraMap_injective O K
  rw [map_pow,map_sub,map_mul,map_ofNat,map_one]
  change t^2 = 2*phi-1
  unfold phi
  ring

end Quartic5.Field
end
