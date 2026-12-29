import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem Conjectures.AiFoundations.ConflictOverlapOptimality : (by
  classical
  exact ∀ (I V : Type) [Fintype I] [Fintype V] [PartialOrder V]
    (x y : I → V) (w : I → ℝ), (∀ i, 0 ≤ w i) → (∀ i, x i ≤ y i) →
    let μ := fun v : V => ∑ i : I, if x i = v then w i else 0
    let ν := fun v : V => ∑ i : I, if y i = v then w i else 0
    let loss := fun S : I → Prop => ∑ i : I, if S i then 0 else w i
    let safe := fun S : I → Prop => ∀ i j, S i → S j → ¬ y j ≤ x i
    let down := fun D : V → Prop => ∀ a b, a ≤ b → D b → D a
    let accept := fun D : V → Prop => fun i => D (x i) ∧ ¬ D (y i)
    let L := ∑ v : V, min (μ v) (ν v)
    (∀ v u, v ≤ u → ν u < μ u → ν v < μ v) →
    (∀ S, safe S → L ≤ loss S) ∧
    (∃ S, safe S ∧ loss S = L) ∧
    ∀ D, down D → safe (accept D) ∧
      (loss (accept D) = L ↔ ∀ v, (ν v < μ v → D v) ∧ (D v → ν v ≤ μ v))) := by
  classical
  intro I V _ _ _ x y w hw hxy μ ν loss safe down accept L hmono
  have hloss_eq : ∀ D, down D → loss (accept D) = ∑ v : V, if D v then ν v else μ v := by
    intro D hD
    have hstep1 : (∑ v : V, if D v then ν v else μ v) =
        ∑ v : V, ∑ i : I, if D v then (if y i = v then w i else 0) else (if x i = v then w i else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : D v
      · simp [hv, ν]
      · simp [hv, μ]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : (∑ v : V, if D v then (if y i = v then w i else 0) else (if x i = v then w i else 0)) =
        (∑ v : V, if y i = v then (if D v then w i else 0) else 0) +
        (∑ v : V, if x i = v then (if ¬ D v then w i else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : D v
      · simp [hv]
      · simp [hv]
    rw [hsplit, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    have himp : D (y i) → D (x i) := hD (x i) (y i) (hxy i)
    by_cases hx : D (x i) <;> by_cases hy : D (y i)
    · simp [accept, hx, hy]
    · simp [accept, hx, hy]
    · exact absurd (himp hy) hx
    · simp [accept, hx, hy]
  have hdown_main : ∀ D, down D → safe (accept D) ∧
      (loss (accept D) = L ↔ ∀ v, (ν v < μ v → D v) ∧ (D v → ν v ≤ μ v)) := by
    intro D hD
    refine ⟨?_, ?_⟩
    · intro i j hi hj hle
      exact hj.2 (hD (y j) (x i) hle hi.1)
    · rw [hloss_eq D hD]
      have hle : ∀ v ∈ (Finset.univ : Finset V), min (μ v) (ν v) ≤ if D v then ν v else μ v := by
        intro v _
        by_cases hv : D v
        · simp [hv]
        · simp [hv]
      rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle]
      constructor
      · intro h v
        have hv0 := h v (Finset.mem_univ v)
        by_cases hv : D v
        · rw [if_pos hv, min_eq_right_iff] at hv0
          exact ⟨fun _ => hv, fun _ => hv0⟩
        · rw [if_neg hv, min_eq_left_iff] at hv0
          exact ⟨fun hlt => absurd hlt (not_lt.mpr hv0), fun hDv => absurd hDv hv⟩
      · intro h v _
        have ⟨h1, h2⟩ := h v
        by_cases hv : D v
        · rw [if_pos hv, min_eq_right_iff]
          exact h2 hv
        · rw [if_neg hv, min_eq_left_iff]
          exact le_of_not_gt fun hlt => hv (h1 hlt)
  refine ⟨?_, ?_, hdown_main⟩
  · intro S hS
    let D : V → Prop := fun v => ∃ i, S i ∧ v ≤ x i
    have hD : down D := by
      intro a b hab ⟨i, hSi, hbx⟩
      exact ⟨i, hSi, le_trans hab hbx⟩
    have hsub : ∀ i, S i → accept D i := by
      intro i hSi
      refine ⟨⟨i, hSi, le_rfl⟩, ?_⟩
      rintro ⟨j, hSj, hyx⟩
      exact hS j i hSj hSi hyx
    have h1 : L ≤ loss (accept D) := by
      rw [hloss_eq D hD]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : D v
      · simp [hv]
      · simp [hv]
    have h2 : loss (accept D) ≤ loss S := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hSi : S i
      · simp [hSi, hsub i hSi]
      · by_cases hAi : accept D i
        · simp [hSi, hAi, hw i]
        · simp [hSi, hAi]
    exact le_trans h1 h2
  · let D0 : V → Prop := fun v => ν v < μ v
    have hD0 : down D0 := hmono
    have ⟨hsafe0, heq0⟩ := hdown_main D0 hD0
    refine ⟨accept D0, hsafe0, heq0.mpr ?_⟩
    intro v
    exact ⟨id, le_of_lt⟩
