import Conjectures.LanglandsBridges.TenParameterContactChart.FieldEval
import Conjectures.LanglandsBridges.TenParameterContactChart.PrepareDegree

noncomputable section
open scoped Classical
open MvPolynomial

namespace TC
variable {R : Type} [CommRing R] {wt : I → ℕ}

/-- The marked weights are distinct and omit the translation weight.
Evaluating at x = y = 1 tests a single diagonal entry over the original ring. -/
theorem diagonal_units {c : Fin 10 → Fin 128} {s : A R} {q : Fin 10 → A R}
    (hc : ∀ j, wt (.inl (c j)) + 6 * a j + 10 * b j = 30)
    (hs : Hom wt s 0 6) (hsf : ∀ k, Sum.inr k ∉ s.vars)
    (hq : ∀ j, Hom wt (q j) (6 * a j + 10 * b j) 30)
    (hqf : ∀ j k, Sum.inr k ∉ (q j).vars)
    (hd : ∀ j, ∃ u : R, IsUnit u ∧
      atBaseZero (pderiv (.inl (c j)) (poly (-1) 1 q (X xi + s) (X yi))) =
        C u * X xi ^ a j * X yi ^ b j) :
    ∀ j, IsUnit ((q j).coeff (Finsupp.single (.inl (c j)) 1)) := by
  intro j
  obtain ⟨u,hu,he⟩ := hd j
  have hz : atBaseZero s = 0 := by
    rw [zero_base_eval hsf,hs.constant_zero (by decide),map_zero]
  have hd' : atBaseZero (pderiv (.inl (c j)) s) = 0 := by
    have hj := hc j
    have hne := Prepare.degree_ne j
    rw [zero_base_diff hsf,hs.coeff_zero _ (by omega),map_zero]
  have hq' (k : Fin 10) : atBaseZero (q k) = 0 := by
    have hp : 6 * a k + 10 * b k ≠ 30 := by
      have h : ∀ i : Fin 10, 6 * a i + 10 * b i ≠ 30 := by decide +kernel
      exact h k
    rw [zero_base_eval (hqf k),(hq k).constant_zero hp,map_zero]
  rw [field_diff _ hz hd' hq' hqf,Finset.sum_eq_single j] at he
  · have heq := congrArg (MvPolynomial.eval (fun _ : I => (1 : R))) he
    simp only [map_mul,eval_C,map_pow,eval_X,one_pow,mul_one] at heq
    rwa [heq]
  · intro k _ hkj
    have hne : wt (.inl (c j)) + (6 * a k + 10 * b k) ≠ 30 := by
      have hj := hc j
      exact fun e => hkj (Prepare.degree_inj k j (by omega))
    rw [(hq k).coeff_zero _ hne,map_zero,zero_mul,zero_mul]
  · simp

end TC
