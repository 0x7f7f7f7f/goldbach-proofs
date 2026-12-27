import Mathlib

theorem Conjectures.MolsTen.MixtureOfExpertsCapacityCountingBound : ∀ (E T k : ℕ) (l : Fin E → ℝ) (C : ℝ), 0 < E → 0 < C → (∀ e, 0 ≤ l e) → ∑ e, l e = T * k → (∀ e, l e ≤ C) → (T * k : ℝ) ≤ E * C ∧ ((T * k : ℝ)) / E ≤ C ∧ (∑ e, l e) / (E * C) ≤ 1 ∧ (∀ e, l e ≤ T * k) := by
  intro E T k l C hE hC hl hsum hcap
  have htotal : (T * k : ℝ) ≤ E * C := by
    rw [← hsum]
    calc ∑ e, l e ≤ ∑ _e : Fin E, C :=
          Finset.sum_le_sum fun e _ => hcap e
      _ = E * C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  refine ⟨htotal, by
    rw [div_le_iff₀ hER]
    linarith [htotal], by
    rw [hsum, div_le_one (by positivity)]
    exact htotal, fun e => by
    rw [← hsum]
    exact Finset.single_le_sum (fun e _ => hl e) (Finset.mem_univ e)⟩
