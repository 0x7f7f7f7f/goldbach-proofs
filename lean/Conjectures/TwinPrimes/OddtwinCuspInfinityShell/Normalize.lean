import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Symmetry

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open scoped nonZeroDivisors

variable {I : Type} [Fintype I]

lemma denominators (A : I → Mat (RatFunc K)) :
    ∃ μ : RatFunc K, μ ≠ 0 ∧ ∃ P : I → Arr K[X], ∀ i, rational (P i) = μ • A i := by
  let f : I × Fin 2 × Fin 2 → RatFunc K := fun u => A u.1 u.2.1 u.2.2
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples (K[X])⁰ univ f
  have h (i : I) (j k : Fin 2) : ∃ p : K[X], rat p = rat t.val * A i j k := by
    obtain ⟨p,hp⟩ := ht (i,j,k) (mem_univ _)
    exact ⟨p, hp.trans (Algebra.smul_def _ _)⟩
  choose g hg using h
  let P := fun i => array.symm (Matrix.of (g i))
  refine ⟨rat t.val,CGU.ed_rat_ne _ (mem_nonZeroDivisors_iff_ne_zero.mp t.property),P,?_⟩
  intro i
  rw [rational,show array (P i) = Matrix.of (g i) from array.apply_symm_apply _]
  ext j k
  exact hg i j k

lemma rational_constant (H : Arr K) :
    rational (H.map C) = constantMat (array H) := by
  have ha (x : K) : rat (C x) = RatFunc.C x := RatFunc.algebraMap_C x
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha H.a
  · exact ha H.b
  · exact ha H.c
  · exact ha H.d

def stretch (a : K) : Mat K := array (Arr.dil a)

@[simp] lemma stretch_det (a : K) : (stretch a).det = a := by
  rw [stretch,array_det,Arr.det_dil]

theorem normalize (A : I → Mat (RatFunc K)) {b : RatFunc K} (hb : b ≠ 0)
    (hd : ∀ i, (A i).det = b) :
    ∃ (μ : RatFunc K) (a : K) (B : I → Arr K[X]) (d : K[X]), μ ≠ 0 ∧ a ≠ 0 ∧ d.Monic ∧
      (∀ i, (B i).det = d) ∧
      ∀ i, rational (B i) = (μ • A i) * constantMat (stretch a) := by
  obtain ⟨μ,hμ,P,hP⟩ := denominators A
  have he (i : I) : rat (P i).det = μ^2 * b := by
    rw [← rational_det,hP,Matrix.det_smul,hd,Fintype.card_fin]
  have hh : ∃ e : K[X], e ≠ 0 ∧ ∀ i, (P i).det = e := by
    cases isEmpty_or_nonempty I with
    | inl hi => exact ⟨1,one_ne_zero,fun i => isEmptyElim i⟩
    | inr hi =>
      obtain ⟨i⟩ := hi
      refine ⟨(P i).det,fun hz => ?_,fun j => RatFunc.algebraMap_injective K ((he j).trans (he i).symm)⟩
      have h := he i
      rw [hz,map_zero] at h
      exact (mul_ne_zero (pow_ne_zero _ hμ) hb) h.symm
  obtain ⟨e,h0,h⟩ := hh
  let a := e.leadingCoeff⁻¹
  exact ⟨μ,a,fun i => P i * (Arr.dil a).map C, e*C a, hμ,
    inv_ne_zero (leadingCoeff_ne_zero.mpr h0), monic_mul_leadingCoeff_inv h0,
    fun i => by rw [Arr.det_mul,h,Arr.det_map,Arr.det_dil],
    fun i => by rw [rational_mul,rational_constant,hP,stretch]⟩

lemma gram_normalize (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ)
    {μ : RatFunc K} {a : K} {B : I → Arr K[X]} (hμ : μ ≠ 0) (ha : a ≠ 0)
    (hB : ∀ i, rational (B i) = (μ • A i) * constantMat (stretch a)) :
    gram Q (fun i => rational (B i)) z = gram Q A z := by
  simp only [hB]
  rw [gram_const Q (fun i => μ • A i) z _ (by simpa using ha),gram_smul _ _ _ _ hμ]

end Shell
