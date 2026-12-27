import Mathlib

theorem Conjectures.ZeroErrorCodes.TernaryCoveringSecondMomentCertificate : ∀ (C : Finset (Fin 6 → Fin 3)), (∀ x : Fin 6 → Fin 3, ∃ c ∈ C, (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1) → (∑ x : Fin 6 → Fin 3, ((C.filter fun c => (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1).card) ^ 2) = ∑ c ∈ C, ∑ d ∈ C, (Finset.univ.filter fun x : Fin 6 → Fin 3 => (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1 ∧ (Finset.univ.filter fun i : Fin 6 => x i ≠ d i).card ≤ 1).card ∧ (∑ x : Fin 6 → Fin 3, (C.filter fun c => (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1).card) = ∑ c ∈ C, (Finset.univ.filter fun x : Fin 6 → Fin 3 => (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1).card ∧ 729 ≤ ∑ x : Fin 6 → Fin 3, (C.filter fun c => (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1).card ∧ (729 : ℕ) ^ 2 ≤ 729 * ∑ x : Fin 6 → Fin 3, ((C.filter fun c => (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1).card) ^ 2 := by
  intro C hcover
  set cov : (Fin 6 → Fin 3) → ℕ := fun x =>
    (C.filter fun c => (Finset.univ.filter fun i => x i ≠ c i).card ≤ 1).card with hcov
  have hcov_eq : ∀ x, cov x = ∑ c ∈ C,
      if (Finset.univ.filter fun i => x i ≠ c i).card ≤ 1 then (1 : ℕ) else 0 := by
    intro x
    rw [hcov]
    exact (Finset.sum_boole _ _).symm
  have hfirst : (∑ x, cov x) = ∑ c ∈ C,
      (Finset.univ.filter fun x : Fin 6 → Fin 3 =>
        (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1).card := by
    rw [Finset.sum_congr rfl (fun x _ => hcov_eq x), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => Finset.sum_boole _ _)
  have hsecond : (∑ x, (cov x) ^ 2) = ∑ c ∈ C, ∑ d ∈ C,
      (Finset.univ.filter fun x : Fin 6 → Fin 3 =>
        (Finset.univ.filter fun i : Fin 6 => x i ≠ c i).card ≤ 1
        ∧ (Finset.univ.filter fun i : Fin 6 => x i ≠ d i).card ≤ 1).card := by
    have hsq : ∀ x, (cov x) ^ 2 = ∑ c ∈ C, ∑ d ∈ C,
        if (Finset.univ.filter fun i => x i ≠ c i).card ≤ 1
          ∧ (Finset.univ.filter fun i => x i ≠ d i).card ≤ 1
        then (1 : ℕ) else 0 := by
      intro x
      rw [hcov_eq x, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => by
        by_cases hc : (Finset.univ.filter fun i => x i ≠ c i).card ≤ 1 <;>
          by_cases hd : (Finset.univ.filter fun i => x i ≠ d i).card ≤ 1 <;>
          simp [hc, hd]))
    rw [Finset.sum_congr rfl (fun x _ => hsq x), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun d _ => Finset.sum_boole _ _))
  have hge1 : ∀ x, 1 ≤ cov x := by
    intro x
    obtain ⟨c, hcC, hc⟩ := hcover x
    rw [hcov]
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hc⟩⟩
  have h729 : 729 ≤ ∑ x, cov x := by
    calc (729 : ℕ) = ∑ _x : Fin 6 → Fin 3, 1 := by simp
      _ ≤ ∑ x, cov x := Finset.sum_le_sum (fun x _ => hge1 x)
  have hcauchy : (729 : ℕ) ^ 2 ≤ 729 * ∑ x, (cov x) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : Fin 6 → Fin 3 => ((cov x : ℕ) : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have h' : ((729 : ℕ) : ℝ) ^ 2 ≤ 729 * ∑ x, ((cov x : ℕ) : ℝ) ^ 2 := by
      have hsum : ((729 : ℕ) : ℝ) ≤ ∑ x, ((cov x : ℕ) : ℝ) := by
        exact_mod_cast h729
      have h1 : ((729 : ℕ) : ℝ) ^ 2 ≤ (∑ x, ((cov x : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hsum 2
      refine le_trans h1 ?_
      calc (∑ x, ((cov x : ℕ) : ℝ)) ^ 2
          ≤ (∑ x, ((cov x : ℕ) : ℝ) ^ 2) * 729 := h
        _ = 729 * ∑ x, ((cov x : ℕ) : ℝ) ^ 2 := mul_comm _ _
    exact_mod_cast h'
  exact ⟨hsecond, hfirst, h729, hcauchy⟩
