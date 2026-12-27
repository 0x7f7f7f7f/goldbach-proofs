import Mathlib

theorem Conjectures.MolsTen.MinhashSignatureEstimationBound : (∀ (inter union sig jaccard expected : ℝ), 0 < union → 0 ≤ inter → inter ≤ union → 0 ≤ sig → jaccard = inter / union → expected = sig * jaccard → 0 ≤ jaccard ∧ jaccard ≤ 1 ∧ expected ≤ sig ∧ expected * union = sig * inter) := by
  intro inter union sig jaccard expected hU hinter hinterle hsig hjac hexp
  subst hjac
  subst hexp
  have hj0 : 0 ≤ inter / union := div_nonneg hinter (le_of_lt hU)
  have hj1 : inter / union ≤ 1 := by rw [div_le_one hU]; exact hinterle
  refine ⟨hj0, hj1, ?_, ?_⟩
  · nlinarith [hj1, hsig]
  · field_simp
