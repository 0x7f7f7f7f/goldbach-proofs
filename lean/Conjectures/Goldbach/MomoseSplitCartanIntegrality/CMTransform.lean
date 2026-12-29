import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CMTests
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.Ramification

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CMTransform in the Goldbach archive (Apache-2.0).

section PrimeTransform

/-!
Prime transforms of monic integral polynomials. Eliminate Y with A(Y)
first and Φ_q(Y,X) second. This orientation gives monicity and the
forward root correspondence directly, retaining all multiplicities.
-/

open Polynomial PhiPrime
open scoped Polynomial.Bivariate

noncomputable section

namespace MazurQuotient

/-- The integral polynomial whose factors over a splitting field are Φ_q(a,X)
for the roots a of A, counted with their multiplicities. -/
def primeTransform (q : ℕ) [Fact q.Prime] (A : ℤ[X]) : ℤ[X] :=
  resultant (A.map C) (Bivariate.swap (Φ q)) A.natDegree (Bivariate.swap (Φ q)).natDegree

namespace PrimeTransform

/-- Specialize the outer variable to a scalar after coefficient change. -/
theorem eval_C_baseChange {R : Type*} [CommRing R] (P : ℤ[X][Y]) (a : R) :
    (P.map (mapRingHom (Int.castRingHom R))).eval (C a) =
      (Bivariate.swap P).map (intEval a) := by
  rw [Polynomial.eval_map]
  exact Bivariate.aeval_eq_map_swap a P

variable (q : ℕ) [Fact q.Prime] {A : ℤ[X]}

/-- The determinant sizes are kept over ℤ, so base change works even when
a leading coefficient becomes zero. -/
theorem map_resultant (R : Type*) [CommRing R] (A : ℤ[X]) :
    (primeTransform q A).map (Int.castRingHom R) =
      resultant ((A.map (Int.castRingHom R)).map C)
        ((Bivariate.swap (Φ q)).map (mapRingHom (Int.castRingHom R)))
        A.natDegree (Bivariate.swap (Φ q)).natDegree := by
  have h := (resultant_map_map (A.map C) (Bivariate.swap (Φ q)) A.natDegree
    (Bivariate.swap (Φ q)).natDegree (mapRingHom (Int.castRingHom R))).symm
  rw [Polynomial.map_map, mapRingHom_comp_C, ← Polynomial.map_map] at h
  exact h

theorem map_eq_prod_of_splits {K : Type*} [Field K] (hA : A.Monic)
    (hs : (A.map (Int.castRingHom K)).Splits) :
    (primeTransform q A).map (Int.castRingHom K) =
      ((A.map (Int.castRingHom K)).roots.map fun a => (Φ q).map (intEval a)).prod := by
  have hm := hA.map (Int.castRingHom K)
  have h := resultant_eq_prod_eval ((A.map (Int.castRingHom K)).map C)
    ((Bivariate.swap (Φ q)).map (mapRingHom (Int.castRingHom K)))
    (Bivariate.swap (Φ q)).natDegree natDegree_map_le (hs.map C)
  rw [hm.natDegree_map, hA.natDegree_map, (hm.map C).leadingCoeff, one_pow, one_mul,
    hs.roots_map, Multiset.map_map] at h
  refine (map_resultant q K A).trans (h.trans ?_)
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Function.comp_apply, eval_C_baseChange, Bivariate.swap_swap_apply]

theorem map_eq_prod (K : Type*) [Field K] [IsAlgClosed K] (hA : A.Monic) :
    (primeTransform q A).map (Int.castRingHom K) =
      ((A.map (Int.castRingHom K)).roots.map fun a => (Φ q).map (intEval a)).prod :=
  map_eq_prod_of_splits q hA (IsAlgClosed.splits _)

/-- The same product in the order Φ_q(X,a). -/
theorem map_eq_prod_swap (K : Type*) [Field K] [IsAlgClosed K] (hA : A.Monic)
    (hswap : Bivariate.swap (Φ q) = Φ q) :
    (primeTransform q A).map (Int.castRingHom K) =
      ((A.map (Int.castRingHom K)).roots.map fun a =>
        ((Φ q).map (mapRingHom (Int.castRingHom K))).eval (C a)).prod := by
  rw [map_eq_prod q K hA]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [eval_C_baseChange, hswap]

private theorem product_shape {K : Type*} [Field K] (s : Multiset K) :
    (s.map fun a => (Φ q).map (intEval a)).prod.Monic ∧
      (s.map fun a => (Φ q).map (intEval a)).prod.natDegree = (q + 1) * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hm := (Φ_monic q).map (intEval a)
    refine ⟨hm.mul ih.1, ?_⟩
    rw [hm.natDegree_mul ih.1, (Φ_monic q).natDegree_map, Φ_natDegree, ih.2,
      Nat.mul_succ, Nat.add_comm]

private theorem integral_shape (hA : A.Monic) :
    (primeTransform q A).Monic ∧ (primeTransform q A).natDegree = (q + 1) * A.natDegree := by
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hs := IsAlgClosed.splits (A.map (Int.castRingHom ℂ))
  have h := product_shape q (A.map (Int.castRingHom ℂ)).roots
  rw [← map_eq_prod q ℂ hA, ← hs.natDegree_eq_card_roots, hA.natDegree_map,
    natDegree_map_eq_of_injective hi] at h
  exact ⟨Polynomial.monic_of_injective hi h.1, h.2⟩

theorem monic (hA : A.Monic) : (primeTransform q A).Monic :=
  (integral_shape q hA).1

theorem natDegree (hA : A.Monic) :
    (primeTransform q A).natDegree = (q + 1) * A.natDegree :=
  (integral_shape q hA).2

theorem map_monic (R : Type*) [CommRing R] (hA : A.Monic) :
    ((primeTransform q A).map (Int.castRingHom R)).Monic :=
  (monic q hA).map _

theorem map_natDegree (R : Type*) [CommRing R] [Nontrivial R] (hA : A.Monic) :
    ((primeTransform q A).map (Int.castRingHom R)).natDegree = (q + 1) * A.natDegree :=
  ((monic q hA).natDegree_map _).trans (natDegree q hA)

variable {K : Type*} [Field K]

/-- A multiset identity, valid also in inseparable characteristic. -/
theorem roots_eq_bind_of_splits (hA : A.Monic) (hs : (A.map (Int.castRingHom K)).Splits) :
    ((primeTransform q A).map (Int.castRingHom K)).roots =
      (A.map (Int.castRingHom K)).roots.bind fun a => ((Φ q).map (intEval a)).roots := by
  have hn := (map_monic q K hA).ne_zero
  rw [map_eq_prod_of_splits q hA hs] at hn ⊢
  rw [roots_multiset_prod _ (mt Multiset.prod_eq_zero_iff.mpr hn), Multiset.bind_map]

theorem mem_roots_iff_of_splits (hA : A.Monic) (hs : (A.map (Int.castRingHom K)).Splits)
    (x : K) :
    x ∈ ((primeTransform q A).map (Int.castRingHom K)).roots ↔
      ∃ a ∈ (A.map (Int.castRingHom K)).roots, x ∈ ((Φ q).map (intEval a)).roots := by
  rw [roots_eq_bind_of_splits q hA hs, Multiset.mem_bind]

theorem mem_roots_iff [IsAlgClosed K] (hA : A.Monic) (x : K) :
    x ∈ ((primeTransform q A).map (Int.castRingHom K)).roots ↔
      ∃ a ∈ (A.map (Int.castRingHom K)).roots, x ∈ ((Φ q).map (intEval a)).roots :=
  mem_roots_iff_of_splits q hA (IsAlgClosed.splits _) x

theorem eval_eq_zero_iff [IsAlgClosed K] (hA : A.Monic) (x : K) :
    (primeTransform q A).eval₂ (Int.castRingHom K) x = 0 ↔
      ∃ a : K, A.eval₂ (Int.castRingHom K) a = 0 ∧ ((Φ q).map (intEval a)).eval x = 0 := by
  have ha (a : K) : a ∈ (A.map (Int.castRingHom K)).roots ↔
      A.eval₂ (Int.castRingHom K) a = 0 := by
    rw [mem_roots (hA.map (Int.castRingHom K)).ne_zero, IsRoot.def, Polynomial.eval_map]
  have hf (a : K) : x ∈ ((Φ q).map (intEval a)).roots ↔
      ((Φ q).map (intEval a)).eval x = 0 :=
    mem_roots ((Φ_monic q).map (intEval a)).ne_zero
  rw [← Polynomial.eval_map, ← IsRoot.def, ← mem_roots (map_monic q K hA).ne_zero,
    mem_roots_iff q hA]
  simp only [ha, hf]

/-- Evaluation in the form used for an integral polynomial's support. -/
theorem intEval_eq_zero_iff [IsAlgClosed K] (hA : A.Monic) (x : K) :
    intEval x (primeTransform q A) = 0 ↔
      ∃ a : K, intEval a A = 0 ∧ ((Φ q).map (intEval a)).eval x = 0 :=
  eval_eq_zero_iff q hA x

/-- For a base field where A need not split, the witness is geometric. -/
theorem eval_eq_zero_iff_closure (hA : A.Monic) (x : K) :
    (primeTransform q A).eval₂ (Int.castRingHom K) x = 0 ↔
      ∃ a : AlgebraicClosure K, A.eval₂ (Int.castRingHom (AlgebraicClosure K)) a = 0 ∧
        ((Φ q).map (intEval a)).eval (algebraMap K (AlgebraicClosure K) x) = 0 := by
  let i := algebraMap K (AlgebraicClosure K)
  rw [← map_eq_zero_iff i i.injective, Polynomial.ringHom_eval₂_intCastRingHom]
  exact eval_eq_zero_iff q hA (i x)

theorem mem_roots_iff_closure (hA : A.Monic) (x : K) :
    x ∈ ((primeTransform q A).map (Int.castRingHom K)).roots ↔
      ∃ a ∈ (A.map (Int.castRingHom (AlgebraicClosure K))).roots,
        algebraMap K (AlgebraicClosure K) x ∈ ((Φ q).map (intEval a)).roots := by
  have hf (a : AlgebraicClosure K) :
      algebraMap K (AlgebraicClosure K) x ∈ ((Φ q).map (intEval a)).roots ↔
        ((Φ q).map (intEval a)).eval (algebraMap K (AlgebraicClosure K) x) = 0 :=
    mem_roots ((Φ_monic q).map (intEval a)).ne_zero
  rw [mem_roots (map_monic q K hA).ne_zero, IsRoot.def, Polynomial.eval_map,
    eval_eq_zero_iff_closure q hA]
  simp only [hf, mem_roots (hA.map (Int.castRingHom (AlgebraicClosure K))).ne_zero,
    IsRoot.def, Polynomial.eval_map]

end PrimeTransform
end MazurQuotient

end
end PrimeTransform

section CMTransform

/-!
The test orbit under all prime-to-p transforms. Its initial element is
the ratio of a degree-two transform and a cube. The two monic polynomials
have the same degree and distinct reductions in every characteristic p ≥ 23.
-/

open Polynomial MazurLine MazurQuotient PhiPrime
noncomputable section
namespace CMPeriod

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {A B : ℤ[X]}

theorem GoodPoly.transform (h : GoodPoly p A) (hq : q ≠ p) :
    GoodPoly p (primeTransform q A) := by
  refine ⟨PrimeTransform.monic q h.1,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (PrimeTransform.intEval_eq_zero_iff q h.1 y).mp hy
  exact (h.2 x hx).neighbor hq hxy

theorem GoodPoly.pow (h : GoodPoly p A) (n : ℕ) : GoodPoly p (A^n) := by
  refine ⟨h.1.pow n,?_⟩
  intro x hx
  rw [map_pow] at hx
  exact h.2 x (eq_zero_of_pow_eq_zero hx)

structure TestPair (p : ℕ) where
  num : ℤ[X]
  den : ℤ[X]
  good_num : GoodPoly p num
  good_den : GoodPoly p den
  degree : num.natDegree = den.natDegree

namespace TestPair

variable (F : TestPair p)

def test : Test p := polyTest p F.num F.den F.good_num.1 F.good_den.1 F.degree

theorem is_cm : CMTest F.test := cmTest_of_good F.good_num F.good_den F.degree

def transform (q : ℕ) [Fact q.Prime] (hq : q ≠ p) : TestPair p where
  num := primeTransform q F.num
  den := primeTransform q F.den
  good_num := F.good_num.transform hq
  good_den := F.good_den.transform hq
  degree := by
    rw [PrimeTransform.natDegree q F.good_num.1,PrimeTransform.natDegree q F.good_den.1,
      F.degree]

theorem exists_nontrivial (hl : 23 ≤ p) :
    ∃ F : TestPair p, YapNorm.logDerivative (YapNorm.coleman F.test.series) ≠ 0 := by
  obtain ⟨H,hH,hd,hs⟩ := seed hl
  have hA := hH.transform (q := 2) (by omega)
  have hB := hH.pow 3
  have he : (primeTransform 2 H).natDegree = (H^3).natDegree := by
    rw [PrimeTransform.natDegree 2 hH.1,hH.1.natDegree_pow]
  have hn : (primeTransform 2 H).map (Int.castRingHom (ZMod p)) ≠
      (H^3).map (Int.castRingHom (ZMod p)) :=
    TwoCorrespondence.nontrivial hl hH.1 hd hs (fun x y hx hy =>
      (PrimeTransform.intEval_eq_zero_iff 2 hH.1 y).mpr ⟨x,hx,hy⟩)
  exact ⟨⟨_,_,hA,hB,he⟩,polyTest_logDerivative_ne_zero p hA.1 hB.1 he hn⟩

end TestPair
end CMPeriod

end
end CMTransform
