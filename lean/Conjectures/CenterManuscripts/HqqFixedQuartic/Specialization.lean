import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.Rat

namespace HqqSpecialization

open MvPolynomial

abbrev Code := List (ℤ × List ℕ)

noncomputable def variableAt (n i : ℕ) : MvPolynomial (Fin n) ℤ :=
  if h : i < n then X (⟨i,h⟩ : Fin n) else 0

noncomputable def decode (n : ℕ) (p : Code) : MvPolynomial (Fin n) ℤ :=
  (p.map fun t => C t.1 * (t.2.map (variableAt n)).prod).sum

variable {σ : Type} {n : ℕ}

/-- Parameters contribute factors to the coefficient, each with its multiplicity. -/
def scale (a : σ → ℤ) : List (σ ⊕ Fin n) → ℤ
  | [] => 1
  | Sum.inl j :: w => a j * scale a w
  | Sum.inr _ :: w => scale a w

def indices : List (σ ⊕ Fin n) → List ℕ
  | [] => []
  | Sum.inl _ :: w => indices w
  | Sum.inr j :: w => j.val :: indices w

theorem indices_valid (w : List (σ ⊕ Fin n)) :
    (indices w).length ≤ w.length ∧ ∀ i ∈ indices w, i < n := by
  induction w with
  | nil => simp [indices]
  | cons j w ih =>
    cases j with
    | inl j => exact ⟨ih.1.trans (Nat.le_succ _), ih.2⟩
    | inr j => simpa [indices] using ih

theorem eval_word (a : σ → ℤ) (x : Fin n → ℚ) (w : List (σ ⊕ Fin n)) :
    (scale a w : ℚ) * aeval x ((indices w).map (variableAt n)).prod =
      (w.map (Sum.elim (fun j => (a j : ℚ)) x)).prod := by
  induction w with
  | nil => simp [scale, indices]
  | cons j w ih =>
    cases j with
    | inl j => simp [scale, indices, mul_assoc, ih]
    | inr j => simp [scale, indices, variableAt, ← ih, mul_left_comm]

/-- Only the support of the fixed polynomial is traversed. The code need not
combine terms that become alike or discard terms whose new coefficient vanishes. -/
noncomputable def specialize (P : MvPolynomial (σ ⊕ Fin n) ℤ) (a : σ → ℤ) : Code :=
  P.support.toList.map fun d =>
    (P.coeff d * scale a d.toMultiset.toList, indices d.toMultiset.toList)

theorem valid (P : MvPolynomial (σ ⊕ Fin n) ℤ) (a : σ → ℤ) :
    ∀ t ∈ specialize P a, t.2.length ≤ P.totalDegree ∧ ∀ j ∈ t.2, j < n := by
  intro t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hlen, hi⟩ := indices_valid d.toMultiset.toList
  refine ⟨hlen.trans ?_, hi⟩
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  exact le_totalDegree (Finset.mem_toList.mp hd)

theorem eval_specialize (P : MvPolynomial (σ ⊕ Fin n) ℤ) (a : σ → ℤ) (x : Fin n → ℚ) :
    aeval x (decode n (specialize P a)) =
      aeval (Sum.elim (fun j => (a j : ℚ)) x) P := by
  classical
  rw [decode, specialize, map_list_sum, List.map_map, List.map_map, Finset.sum_map_toList,
    aeval_def (Sum.elim _ _) P, eval₂_eq]
  refine Finset.sum_congr rfl ?_
  intro d _
  simp only [Function.comp_apply, map_mul, eq_intCast, Int.cast_mul, map_intCast,
    mul_assoc, eval_word, Multiset.prod_map_toList, Finset.prod_multiset_map_count,
    Finsupp.toFinset_toMultiset, Finsupp.count_toMultiset]

end HqqSpecialization
