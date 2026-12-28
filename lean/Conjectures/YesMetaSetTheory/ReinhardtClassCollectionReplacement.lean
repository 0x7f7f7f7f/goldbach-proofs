import YesMetaZFC.SetTheory.Kuratowski

theorem Conjectures.YesMetaSetTheory.ReinhardtClassCollectionReplacement : ∀ (M : YesMetaZFC.SetTheory.Structure)
  (R : M.Domain → M.Domain → Prop) (A : M.Domain),
  (∀ (P : M.Domain → Prop) (B : M.Domain),
    ∃ S, ∀ y, M.mem y S ↔ M.mem y B ∧ P y) →
  (∀ (F : M.Domain → M.Domain → Prop) (D : M.Domain),
    (∀ x, M.mem x D → ∃ y, F x y) →
    ∃ B, ∀ x, M.mem x D → ∃ y, M.mem y B ∧ F x y) →
  (∀ x, M.mem x A → ∃ y, R x y) →
  (∀ x y z, M.mem x A → R x y → R x z → y = z) →
  ∃ image, ∀ y, M.mem y image ↔ ∃ x, M.mem x A ∧ R x y := by
  intro M R A separate collect total functional
  obtain ⟨bound, hBound⟩ := collect R A total
  obtain ⟨image, hImage⟩ := separate (fun y => ∃ x, M.mem x A ∧ R x y) bound
  refine ⟨image, fun y => ?_⟩
  constructor
  · intro hy
    exact ((hImage y).mp hy).2
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨z, hz, hxz⟩ := hBound x hx
    have hEqual : y = z := functional x y z hx hxy hxz
    exact (hImage y).mpr ⟨hEqual.symm ▸ hz, ⟨x, hx, hxy⟩⟩
