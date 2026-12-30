import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.DanusOutsideOrderCone : (by
  classical
  exact
    ∀ (t : Fin 8 → ℚ) (d₆ d₇ u : ℚ),
      (∀ i, 0 ≤ t i) →
      d₆ = 6*t 6 + 3*t 7 → d₇ = 3*t 6 + 2*t 7 →
      3*u - 2*d₆ = 6*t 0 + 3*t 1 + 5*t 2 + 4*t 3 + 4*t 4 + 2*t 5 →
      7*u = 14/3*d₆ →
      (∀ i : Fin 8, i.val < 6 → t i = 0) ∧
      t 6 = 2/3*d₆ - d₇ ∧ t 7 = 2*d₇ - d₆ ∧
      0 ≤ 3/2*d₇ ∧ 3/2*d₇ ≤ d₆ ∧ d₆ ≤ 2*d₇ ∧
      (d₆ = 0 ↔ t = 0)) := by
  intro t d6 d7 u ht h6 h7 h8 h9
  have hu : u = 2/3 * d6 := by linarith
  have hsum : 6*t 0 + 3*t 1 + 5*t 2 + 4*t 3 + 4*t 4 + 2*t 5 = 0 := by linarith
  have ht0 : t 0 = 0 := by linarith [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5]
  have ht1 : t 1 = 0 := by linarith [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5]
  have ht2 : t 2 = 0 := by linarith [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5]
  have ht3 : t 3 = 0 := by linarith [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5]
  have ht4 : t 4 = 0 := by linarith [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5]
  have ht5 : t 5 = 0 := by linarith [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5]
  have ht6 : t 6 = 2/3*d6 - d7 := by linarith
  have ht7 : t 7 = 2*d7 - d6 := by linarith
  have hd6 : 0 ≤ d6 := by linarith [ht 6, ht 7]
  have hd7 : 0 ≤ d7 := by linarith [ht 6, ht 7]
  have hc4 : 0 ≤ 3/2*d7 := by linarith [ht 6, ht 7]
  have hc5 : 3/2*d7 ≤ d6 := by linarith [ht 6]
  have hc6 : d6 ≤ 2*d7 := by linarith [ht 7]
  refine ⟨?_, ht6, ht7, hc4, hc5, hc6, ?_⟩
  · intro i hi
    fin_cases i <;> simp at hi ⊢ <;> assumption
  · constructor
    · intro h
      have h6' : t 6 = 0 := by linarith [ht6, h]
      have h7' : t 7 = 0 := by linarith [ht7, h]
      funext i
      fin_cases i <;> simp [ht0, ht1, ht2, ht3, ht4, ht5, h6', h7']
    · intro h
      have e6 : t 6 = 0 := congrFun h 6
      have e7 : t 7 = 0 := congrFun h 7
      rw [e6, e7] at h6
      linarith
