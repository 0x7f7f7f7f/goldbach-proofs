import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

section
namespace Abel83
open Polynomial
theorem topProd {R ι : Type} [CommRing R] (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) (s : Finset ι) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (h i) ih.1),
      (coeff_mul_add_eq_of_natDegree_le (h i) ih.1).trans (congrArg _ ih.2)⟩
end Abel83
end

section
namespace Abel83

theorem point {R : Type} [CommRing R] (a : R) (n : ℕ) :
    (1 + Polynomial.C a * Polynomial.X : Polynomial R).natDegree ≤ 1 ∧
    ((1 + Polynomial.C a * Polynomial.X : Polynomial R)^n).coeff n = a^n := by
  have h : (1 + Polynomial.C a * Polynomial.X : Polynomial R).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  refine ⟨h, ?_⟩
  simpa [Polynomial.coeff_one, Polynomial.coeff_C_mul_X] using
    Polynomial.coeff_pow_of_natDegree_le (m := n) h

end Abel83
end

theorem Conjectures.LanglandsBridges.DanusAbelProductPointCoefficient : (by
  classical
  exact
    ∀ (R I J : Type) [CommRing R] [Fintype I] [Fintype J]
      (P : I → Polynomial R) (b : I → ℕ) (δ : J → R) (c : J → ℕ),
      (∀ i, (P i).natDegree ≤ b i) →
      let D := (∑ i, b i) + ∑ j, c j
      let F := (∏ i, P i) * ∏ j, (1 + Polynomial.C (δ j) * Polynomial.X)^c j
      F.natDegree ≤ D ∧ F.coeff D = (∏ i, (P i).coeff (b i)) * ∏ j, (δ j)^c j) := by
  intro R I J _ _ _ P b δ c h D F
  let Q := fun j => (1 + Polynomial.C (δ j) * Polynomial.X : Polynomial R) ^ c j
  have hQ (j : J) : (Q j).natDegree ≤ c j := by
    apply Polynomial.natDegree_pow_le.trans
    simpa using Nat.mul_le_mul_left (c j) (Abel83.point (δ j) (c j)).1
  obtain ⟨hp, ep⟩ := Abel83.topProd P b h Finset.univ
  obtain ⟨hq, eq⟩ := Abel83.topProd Q c hQ Finset.univ
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq), ?_⟩
  dsimp only [F, D]
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp hq, ep, eq]
  exact congrArg _ (Finset.prod_congr rfl (fun j _ => (Abel83.point (δ j) (c j)).2))
