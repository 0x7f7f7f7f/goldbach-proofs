import YesMetaZFC.Model.SetTheory.Structure

theorem Conjectures.YesMetaSetTheory.ReinhardtHenkinClassCollectionReplacement :
∀ (M : YesMetaZFC.SetTheory.Structure)
  (classes : (M.Domain → Prop) → Prop)
  (relations : (M.Domain → M.Domain → Prop) → Prop)
  (R : M.Domain → M.Domain → Prop) (A : M.Domain),
  (∀ F, relations F → ∀ D, classes (fun y => ∃ x, M.mem x D ∧ F x y)) →
  (∀ P, classes P → ∀ B, ∃ S, ∀ y, M.mem y S ↔ M.mem y B ∧ P y) →
  (∀ F, relations F → ∀ D, (∀ x, M.mem x D → ∃ y, F x y) →
    ∃ B, ∀ x, M.mem x D → ∃ y, M.mem y B ∧ F x y) →
  relations R →
  (∀ x, M.mem x A → ∃ y, R x y) →
  (∀ x y z, M.mem x A → R x y → R x z → y = z) →
  ∃ image, ∀ y, M.mem y image ↔ ∃ x, M.mem x A ∧ R x y := by
  intro M classes relations R A closed separation collection admitted total unique
  obtain ⟨B, hb⟩ := collection R admitted A total
  obtain ⟨S, hs⟩ := separation _ (closed R admitted A) B
  refine ⟨S, fun y => ?_⟩
  constructor
  · exact fun h => ((hs y).mp h).2
  · rintro ⟨x, hx, hy⟩
    obtain ⟨z, hz, hr⟩ := hb x hx
    have e := unique x y z hx hy hr
    subst z
    exact (hs y).mpr ⟨hz, x, hx, hy⟩
