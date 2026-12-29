import Mathlib

theorem Conjectures.TriangleLogSaving.SceneRecoveryHalfMass : ∀ (D : Finset ℕ) (H : Finset (Finset ℕ)), (∀ E ∈ H, ∀ m d : ℕ → ℝ, (∀ x ∈ D, 0 ≤ m x) → (∀ x ∈ D, d x ≠ 0 → 0 < m x) → 3 ≤ (D.filter fun x => 0 < m x).card → (∀ U ∈ H.erase E, (∑ x ∈ D, if x ∈ U then -d x else d x) ≠ 0 → (∑ x ∈ D, if x ∈ U then -m x else m x) = 0) → ∀ i ∈ D, d i = 0) → ∀ E ∈ H, ∀ w v : ℕ → ℝ, ((∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card) → ((∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (D.filter fun x => 0 < v x).card) → (∀ U ∈ H.erase E, (∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 = (∑ x ∈ D, if x ∈ U then -v x else v x) ^ 2) → ∀ i ∈ D, w i = v i := by
  intro D H hscene E hE w v hw hv hsq i hi
  have hsum : ∀ (a b : ℕ → ℝ) (U : Finset ℕ),
      (∑ x ∈ D, if x ∈ U then -(a x + b x) else a x + b x) =
        (∑ x ∈ D, if x ∈ U then -a x else a x) +
          ∑ x ∈ D, if x ∈ U then -b x else b x := by
    intro a b U
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx, ite_true, ite_false] <;> ring
  have hsub : ∀ (a b : ℕ → ℝ) (U : Finset ℕ),
      (∑ x ∈ D, if x ∈ U then -(b x - a x) else b x - a x) =
        (∑ x ∈ D, if x ∈ U then -b x else b x) -
          ∑ x ∈ D, if x ∈ U then -a x else a x := by
    intro a b U
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx, ite_true, ite_false] <;> ring
  have hkey := hscene E hE (fun x => w x + v x) (fun x => v x - w x) ?_ ?_ ?_ ?_ i hi
  · have h2 : v i - w i = 0 := hkey
    linarith
  · intro x hx
    have h1 := hw.1 x hx
    have h2 := hv.1 x hx
    linarith
  · intro x hx hd
    have h1 := hw.1 x hx
    have h2 := hv.1 x hx
    by_contra hle
    push_neg at hle
    have hw0 : w x = 0 := by linarith
    have hv0 : v x = 0 := by linarith
    exact hd (by rw [hw0, hv0]; norm_num)
  · refine le_trans hw.2 ?_
    refine Finset.card_le_card ?_
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h2 := hv.1 x hx.1
    linarith [hx.2]
  · intro U hU hdne
    have h1 := hsq U hU
    rw [hsub w v U] at hdne
    rw [hsum w v U]
    by_contra hne
    have hfac : ((∑ x ∈ D, if x ∈ U then -v x else v x) -
        ∑ x ∈ D, if x ∈ U then -w x else w x) *
        ((∑ x ∈ D, if x ∈ U then -v x else v x) +
          ∑ x ∈ D, if x ∈ U then -w x else w x) = 0 := by
      have hsq2 : (∑ x ∈ D, if x ∈ U then -v x else v x) ^ 2 =
          (∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 := h1.symm
      have hring : ((∑ x ∈ D, if x ∈ U then -v x else v x) -
          ∑ x ∈ D, if x ∈ U then -w x else w x) *
          ((∑ x ∈ D, if x ∈ U then -v x else v x) +
            ∑ x ∈ D, if x ∈ U then -w x else w x) =
          (∑ x ∈ D, if x ∈ U then -v x else v x) ^ 2 -
            (∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 := by ring
      rw [hring, hsq2, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact hdne h
    · exact hne (by linarith [h])
