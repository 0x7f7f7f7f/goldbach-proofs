import Mathlib

theorem Conjectures.LanglandsBridges.DanusContactMiddleRadical : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2],
      let roots : Fin 6 → ℕ := ![4232321,3221221,3121321,2111211,2121111,2110221]
      let block : Fin 6 → Fin 3 := ![0,1,1,2,2,2]
      let P := fun x y : Fin 3 → k =>
        ∑ i, ∑ j, if roots i + roots j = 6342542 then x (block i) * y (block j) else 0
      (∀ x y, P x y = x 0 * y 2 + x 2 * y 0) ∧
        (∀ x, (∀ y, P x y = 0) ↔ (∃ c : k, x = ![0,c,0]))) := by
  intro k _ _ roots block P
  have h2 : (2:k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  have hP : ∀ x y, P x y = x 0 * y 2 + x 2 * y 0 := by
    intro x y
    simp [P, roots, block, Fin.sum_univ_succ]
    linear_combination (x 1 * y 1) * h2
  refine ⟨hP, ?_⟩
  intro x
  constructor
  · intro h
    have h1 := h ![0,0,1]
    have h3 := h ![1,0,0]
    rw [hP] at h1 h3
    simp at h1 h3
    refine ⟨x 1, ?_⟩
    funext i
    fin_cases i
    · exact h1
    · rfl
    · exact h3
  · rintro ⟨c, rfl⟩ y
    rw [hP]
    simp
