import Mathlib

theorem Conjectures.LanglandsBridges.DanusLeviOrbitObstruction : (by
  classical
  exact
    ∀ (k I Γ V U : Type) [Field k] [Fintype I] [Group Γ] [MulAction Γ I]
      [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
      (A : Representation k Γ V) (B : Representation k Γ U)
      (J : Set I) (w : I → V) (α : I → Module.Dual k V),
      (∀ (g : Γ) (i : I), g • i ∈ J ↔ i ∈ J) →
      (∀ i j, α i (w j) = if i = j then 1 else 0) →
      (∀ g i, i ∉ J → A g (w i) = w (g • i)) →
      (∀ u, (∀ g, B g u = u) → u = 0) →
      ∀ i, i ∉ J →
        let v := ∑ j ∈ (MulAction.orbit Γ i).toFinset, w j
        v ≠ 0 ∧ (∀ j ∈ J, α j v = 0) ∧ (∀ g, A g v = v) ∧
        ¬ ∃ e : V ≃ₗ[k] U, ∀ g x, e (A g x) = B g (e x)) := by
  classical
  intro k I Γ V U _ _ _ _ _ _ _ _ A B J w α hj hw ha hb i hi v
  let s := (MulAction.orbit Γ i).toFinset
  have mem (j) (h : j ∈ s) : j ∉ J := by
    obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp h
    exact mt (hj g i).mp hi
  have hn : v ≠ 0 := by
    have h : α i v = 1 := by
      have hh : i ∈ (MulAction.orbit Γ i).toFinset := Set.mem_toFinset.mpr ⟨1,one_smul _ _⟩
      simp [v, map_sum, hw, hh]
    intro e
    simp [e] at h
  have he (g : Γ) : A g v = v := by
    unfold v
    rw [map_sum]
    refine Finset.sum_bij' (fun j _ => g • j) (fun j _ => g⁻¹ • j) ?_ ?_ ?_ ?_ ?_
    · intro j h
      obtain ⟨u,rfl⟩ := Set.mem_toFinset.mp h
      exact Set.mem_toFinset.mpr ⟨g*u,mul_smul _ _ _⟩
    · intro j h
      obtain ⟨u,rfl⟩ := Set.mem_toFinset.mp h
      exact Set.mem_toFinset.mpr ⟨g⁻¹*u,mul_smul _ _ _⟩
    · intros; simp
    · intros; simp
    · exact fun j h => ha g j (mem j h)
  refine ⟨hn,?_,he,?_⟩
  · intro j h
    unfold v
    rw [map_sum]
    exact Finset.sum_eq_zero fun l hl => by rw [hw,ite_eq_right (show j ≠ l by rintro rfl; exact mem j hl h)]
  · rintro ⟨e,h⟩
    exact hn (e.injective (by rw [map_zero]; exact hb _ fun g => (h g v).symm.trans (congrArg e (he g))))
