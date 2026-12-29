import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.History

noncomputable section
open scoped Classical
namespace ETS.Chain

private theorem track_heights :
    ∀ i : Fin 24, 0 < ht (root i) ∧ (ht (root i) = 1 ↔ i.val = 0 ∨ i.val = 16) := by
  decide +kernel

theorem ht_root {i : ℕ} (hi : i < 24) : 0 < ht (root i) :=
  (track_heights ⟨i, hi⟩).1

private theorem track_negative_ht {s : D} (hs : negative s) : ht s = -1 := by
  obtain ⟨i, rfl⟩ := hs
  simp [ht]

private theorem track_neg_ht (s : D) : ht (-s) = -ht s := by
  simp [ht]

private theorem track_sub_ht (s r : D) : ht (s - r) = ht s - ht r := by
  simp [ht, Finset.sum_sub_distrib]

theorem negative_neg_root {i : ℕ} (hi : i < 24) :
    negative (-(root i)) ↔ i = 0 ∨ i = 16 := by
  constructor
  · intro hn
    have hh := track_negative_ht hn
    rw [track_neg_ht] at hh
    apply (track_heights ⟨i, hi⟩).2.mp
    change ht (root i) = 1
    omega
  · rintro (rfl | rfl)
    · refine ⟨3, ?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨5, ?_⟩
      funext j
      fin_cases j <;> rfl

variable {k : Type} [Field k] (x w z : Vec k)

theorem run_negative {i : ℕ} (hi : i ≤ 24) {s : D} (hs : ht s < 0) :
    (run x w z i).1 s = if negative s then 1 else 0 := by
  induction i generalizing s with
  | zero =>
    have ne : s ≠ ![2,1,1,0,1,0] := by
      rintro rfl
      exact (by decide +kernel : ¬ ht ![2,1,1,0,1,0] < 0) hs
    by_cases hn : negative s <;> unfold negative at hn <;> simp [run, init, negative, ne, hn]
  | succ i ih =>
    have hi' : i < 24 := hi
    have hp := ht_root hi'
    have hne : s ≠ root i := by
      rintro rfl
      omega
    have hsub : ht (s - root i) < -1 := by
      rw [track_sub_ht]
      omega
    have hn : ¬ negative (s - root i) := by
      intro h
      exact hsub.ne (track_negative_ht h)
    have he := ih hi'.le (s := s - root i) (by omega)
    rw [ite_eq_right hn] at he
    rw [run]
    simp only [applyOne, he, ite_eq_right hne, mul_zero, ite_self, add_zero]
    exact ih hi'.le hs

private theorem track_root_zero (j : Fin 6) : root 0 j = if j = 3 then 1 else 0 := by
  fin_cases j <;> rfl

private theorem track_root_sixteen (j : Fin 6) : root 16 j = if j = 5 then 1 else 0 := by
  fin_cases j <;> rfl

theorem run_torus {i : ℕ} (hi : i ≤ 24) (j : Fin 6) :
    (run x w z i).2 j = (if 0 < i ∧ j = 3 then x 0 else 0) +
      (if 16 < i ∧ j = 5 then z 0 else 0) := by
  induction i with
  | zero => simp [run, init]
  | succ i ih =>
    have hi' : i < 24 := hi
    have hn : ht (-root i) < 0 := by
      rw [track_neg_ht]
      exact neg_neg_of_pos (ht_root hi')
    rw [run]
    change (run x w z i).2 j + (root i j : Pol k) * val x w z i * (run x w z i).1 (-root i) = _
    rw [ih hi'.le, run_negative x w z hi'.le hn, negative_neg_root hi']
    by_cases hi0 : i = 0
    · subst i
      rw [track_root_zero]
      by_cases hj : j = 3 <;> simp [val, hj]
    by_cases hi16 : i = 16
    · subst i
      rw [track_root_sixteen]
      by_cases hj : j = 5 <;> simp [val, hj]
    · rw [ite_eq_right (not_or.mpr ⟨hi0, hi16⟩), mul_zero, add_zero]
      simp only [show 0 < i + 1 ↔ 0 < i by omega, show 16 < i + 1 ↔ 16 < i by omega]

end ETS.Chain
