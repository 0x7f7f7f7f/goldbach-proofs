import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases

theorem Conjectures.LanglandsBridges.DanusTrialityRootDescent : (by
  classical
  exact
    ∀ w m : Fin 3 → ℤ, ∀ d : ℤ,
      ((∃ x : Fin 3 → ℤ, ∃ t : ℤ, (∀ i, w i - m i = 2 * x i - t) ∧
        d = 2 * t - ∑ i, x i) ↔
        (∀ i j, Int.ModEq 2 (w i - m i) (w j - m j))) ∧
      ∀ x y : Fin 3 → ℤ, ∀ t s : ℤ,
        (∀ i, 2 * x i - t = 2 * y i - s) →
        2 * t - ∑ i, x i = 2 * s - ∑ i, y i → x = y ∧ t = s) := by
  classical
  intro w m d
  constructor
  · constructor
    · rintro ⟨x, t, hx, _⟩ i j
      rw [Int.ModEq, hx i, hx j]
      omega
    · intro hmod
      have h01 : (w 0 - m 0) % 2 = (w 1 - m 1) % 2 := hmod 0 1
      have h02 : (w 0 - m 0) % 2 = (w 2 - m 2) % 2 := hmod 0 2
      let t : ℤ := 2 * d + (w 0 - m 0) + (w 1 - m 1) + (w 2 - m 2)
      let x : Fin 3 → ℤ := fun i => (w i - m i + t) / 2
      refine ⟨x, t, ?_, ?_⟩
      · intro i
        dsimp only [x, t]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
      · rw [Fin.sum_univ_three]
        dsimp only [x, t]
        omega
  · intro x y t s hxy hd
    have h0 := hxy 0
    have h1 := hxy 1
    have h2 := hxy 2
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hd
    refine ⟨?_, by omega⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
