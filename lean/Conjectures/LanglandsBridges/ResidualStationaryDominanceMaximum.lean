import Mathlib

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.ResidualStationaryDominanceMaximum : (by
  classical
  exact
    ∀ n h : ℕ, 2 ≤ n → 1 ≤ h → h < n →
      let L : Fin 8 → ℕ := ![6, 3, 4, 2, 5, 4, 3, 2]
      let M : Fin 8 → ℕ := ![12, 6, 8, 4, 10, 8, 6, 3]
      let N : Fin 8 → ℕ := ![10, 5, 7, 4, 8, 6, 4, 2]
      let j := fun x : Fin 8 → ℕ => 2 * x 7 - x 6
      let b := fun x : Fin 8 → ℕ => x 7 - n
      let F := {x : Fin 8 → ℕ |
        x ≤ n • L ∧
        (x = j x • L ∨ x = j x • L + M ∨ x = N) ∧
        b x ≤ j x ∧
        (h < b x →
          (x = j x • L → j x ≤ 2 * h + 1) ∧
          (x = j x • L + M → j x ≤ 2 * h))}
      let top := if n ≤ 2 * h + 1 then n • L
        else if n = 2 * h + 2 then (2 * h + 1) • L
        else if n ≤ 3 * h + 2 then (2 * h) • L + M
        else if (n + h) % 2 = 0 then ((n + h) / 2) • L
        else ((n + h - 3) / 2) • L + M
      IsGreatest F top) := by
  intro n h hn hh hhn L M N j b F top
  have aux (a : ℕ) :
      j (a • L) = a ∧ j (a • L + M) = a ∧ b (a • L) = 2 * a - n ∧
      b (a • L + M) = 2 * a + 3 - n ∧ a • L ≠ a • L + M := by
    have hne : a • L ≠ a • L + M := by
      intro he
      have hc := congrFun he 7
      simp [L,M,smul_eq_mul] at hc
    refine ⟨?_, ?_, ?_, ?_, hne⟩ <;> simp [j,b,L,M,smul_eq_mul] <;> omega
  constructor
  · dsimp only [top]
    split_ifs with h1 h2 h3 h4
    all_goals
      have hmem (v : Fin 8 → ℕ) : v ∈ F ↔
          v ≤ n • L ∧ (v = j v • L ∨ v = j v • L + M ∨ v = N) ∧
          b v ≤ j v ∧ (h < b v → (v = j v • L → j v ≤ 2 * h + 1) ∧
          (v = j v • L + M → j v ≤ 2 * h)) := Iff.rfl
      rw [hmem]
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i <;> simp [L,M,smul_eq_mul] <;> omega
      · simp only [fun a => (aux a).1, fun a => (aux a).2.1,
          fun a => (aux a).2.2.1, fun a => (aux a).2.2.2.1, fun a => (aux a).2.2.2.2,
          fun a => (aux a).2.2.2.2.symm, true_or, or_true, and_true, true_and, false_implies,
          forall_const]
        omega
  · intro x hx i
    obtain ⟨hle, ht, hb, hc⟩ := hx
    have hl := hle 7
    generalize ha : j x = a at ht hb hc
    rcases ht with ht|ht|ht
    · have hu : h < b x → a ≤ 2 * h + 1 := fun hv => (hc hv).1 ht
      rw [ht, (aux a).2.2.1] at hb hu
      rw [ht]
      dsimp only [top]
      split_ifs <;> fin_cases i <;> simp [L,M,smul_eq_mul] <;> omega
    · have hu : h < b x → a ≤ 2 * h := fun hv => (hc hv).2 ht
      rw [ht, (aux a).2.2.2.1] at hb hu
      rw [ht]
      dsimp only [top]
      split_ifs <;> fin_cases i <;> simp [L,M,smul_eq_mul] <;> omega
    · rw [ht]
      dsimp only [top]
      split_ifs <;> fin_cases i <;> simp [L,M,N,smul_eq_mul] <;> omega
