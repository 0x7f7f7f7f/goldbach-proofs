import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem Conjectures.LanglandsBridges.DanusTwoPoleSwapFibres : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (b : k),
      let T := fun x : k × k => (-x.1, x.2 - x.1*b)
      let D := fun x : k × k => (x.1*x.2, x.1*(x.1*b-x.2))
      Function.Involutive T ∧ (∀ x, D (T x) = (D x).swap) ∧
        (∀ x, (T x = x ↔ x.1 = 0)) ∧
        ∀ x y, x.1 ≠ 0 → y.1 ≠ 0 → x.1^2 = y.1^2 →
          ((D y = D x ∨ D y = (D x).swap) ↔
            (y = x ∨ y = T x ∨ y = (-x.1,-x.2) ∨ y = T (-x.1,-x.2)))) := by
  classical
  intro k _ _ b
  dsimp only
  let T : k × k → k × k := fun x => (-x.1, x.2 - x.1 * b)
  let D : k × k → k × k := fun x => (x.1 * x.2, x.1 * (x.1 * b - x.2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    apply Prod.ext <;> dsimp only [T] <;> ring
  · intro x
    apply Prod.ext <;> dsimp only [T, D, Prod.swap] <;> ring
  · intro x
    constructor
    · intro hx
      have h1 : -x.1 = x.1 := congr_arg Prod.fst hx
      have h2 : (2 : k) * x.1 = 0 := by
        calc (2 : k) * x.1 = x.1 + x.1 := by ring
          _ = -x.1 + x.1 := by rw [h1]
          _ = 0 := neg_add_cancel x.1
      have h2ne : (2 : k) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h2).resolve_left h2ne
    · intro hx1
      apply Prod.ext <;> dsimp only [T] <;> rw [hx1] <;> ring
  · intro x y hx1 hy1 hsq
    constructor
    · intro hD
      have hfac : (y.1 - x.1) * (y.1 + x.1) = 0 := by
        calc (y.1 - x.1) * (y.1 + x.1) = y.1 ^ 2 - x.1 ^ 2 := by ring
          _ = x.1 ^ 2 - x.1 ^ 2 := by rw [← hsq]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have hyx : y.1 = x.1 := sub_eq_zero.mp hsub
        rcases hD with hEq | hSw
        · have h1 : y.1 * y.2 = x.1 * x.2 := congr_arg Prod.fst hEq
          rw [hyx] at h1
          have hy2 : y.2 = x.2 := mul_left_cancel₀ hx1 h1
          exact Or.inl (Prod.ext hyx hy2)
        · have h1 : y.1 * y.2 = x.1 * (x.1 * b - x.2) := congr_arg Prod.fst hSw
          rw [hyx] at h1
          have hy2 : y.2 = x.1 * b - x.2 := mul_left_cancel₀ hx1 h1
          refine Or.inr (Or.inr (Or.inr ?_))
          apply Prod.ext <;> dsimp only [T]
          · rw [hyx]; ring
          · rw [hy2]; ring
      · have hyx : y.1 = -x.1 := eq_neg_of_add_eq_zero_left hadd
        rcases hD with hEq | hSw
        · have h1 : y.1 * y.2 = x.1 * x.2 := congr_arg Prod.fst hEq
          rw [hyx] at h1
          have h1' : x.1 * (-y.2) = x.1 * x.2 := by
            calc x.1 * (-y.2) = -x.1 * y.2 := by ring
              _ = x.1 * x.2 := h1
          have hy2 : y.2 = -x.2 := by
            have := mul_left_cancel₀ hx1 h1'
            exact neg_eq_iff_eq_neg.mp this
          exact Or.inr (Or.inr (Or.inl (Prod.ext hyx hy2)))
        · have h1 : y.1 * y.2 = x.1 * (x.1 * b - x.2) := congr_arg Prod.fst hSw
          rw [hyx] at h1
          have h1' : x.1 * (-y.2) = x.1 * (x.1 * b - x.2) := by
            calc x.1 * (-y.2) = -x.1 * y.2 := by ring
              _ = x.1 * (x.1 * b - x.2) := h1
          have hy2' : -y.2 = x.1 * b - x.2 := mul_left_cancel₀ hx1 h1'
          have hy2 : y.2 = x.2 - x.1 * b := by
            calc y.2 = -(-y.2) := (neg_neg _).symm
              _ = -(x.1 * b - x.2) := by rw [hy2']
              _ = x.2 - x.1 * b := by ring
          exact Or.inr (Or.inl (Prod.ext hyx hy2))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by apply Prod.ext <;> dsimp only [T, D, Prod.swap] <;> ring)
      · exact Or.inl (by apply Prod.ext <;> dsimp only [D] <;> ring)
      · exact Or.inr (by apply Prod.ext <;> dsimp only [T, D, Prod.swap] <;> ring)
