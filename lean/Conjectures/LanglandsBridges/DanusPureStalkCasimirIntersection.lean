import Mathlib

theorem Conjectures.LanglandsBridges.DanusPureStalkCasimirIntersection : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [CharZero k] [Fintype I]
      [AddCommGroup V] [Module k V] (H : Submodule k V)
      (a b : I → Module.End k V),
      let C := ∑ i, b i * a i
      (∀ i x, x ∈ H → a i x ∈ H ∧ b i x ∈ H) →
      (∀ i, C * a i = a i * C) → (∀ x ∈ H, C x = (60 : k) • x) →
      let A := fun x : V => fun i => a i x
      Set.range A ∩ {y | ∀ i, y i ∈ H} = A '' (H : Set V)) := by
  intro k I V _ _ _ _ _ H a b C hH hC hc A
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    have hy' : ∀ i, a i x ∈ H := hy
    refine ⟨(60:k)⁻¹ • C x, H.smul_mem _ ?_, ?_⟩
    · have h : C x = ∑ i, b i (a i x) := by simp [C, LinearMap.sum_apply]
      rw [h]
      exact H.sum_mem fun i _ => (hH i _ (hy' i)).2
    · funext i
      change a i ((60:k)⁻¹ • C x) = a i x
      have h1 : a i (C x) = C (a i x) := (LinearMap.congr_fun (hC i) x).symm
      rw [map_smul, h1, hc _ (hy' i), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, fun i => (hH i x hx).1⟩
