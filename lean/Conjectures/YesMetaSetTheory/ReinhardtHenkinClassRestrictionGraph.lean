import YesMetaZFC.SetTheory.Kuratowski

theorem Conjectures.YesMetaSetTheory.ReinhardtHenkinClassRestrictionGraph :
∀ (M : YesMetaZFC.SetTheory.Structure)
  (relations : (M.Domain → M.Domain → Prop) → Prop)
  (R : M.Domain → M.Domain → Prop) (domain : M.Domain),
  YesMetaZFC.SetTheory.Extensional M →
  (∀ x y, ∃ p, YesMetaZFC.SetTheory.KPair_d M p x y) →
  (∀ F, relations F → relations (fun x p =>
    ∃ y, F x y ∧ YesMetaZFC.SetTheory.KPair_d M p x y)) →
  (∀ F, relations F → (∀ x, ∃ y, F x y) →
    (∀ x y z, F x y → F x z → y = z) →
    ∃ image, ∀ y, M.mem y image ↔ ∃ x, M.mem x domain ∧ F x y) →
  relations R → (∀ x, ∃ y, R x y) →
  (∀ x y z, R x y → R x z → y = z) →
  ∃ graph, ∀ p, M.mem p graph ↔ ∃ x y,
    M.mem x domain ∧ R x y ∧ YesMetaZFC.SetTheory.KPair_d M p x y := by
  intro M relations R domain ext pair encode replacement admitted total unique
  let F := fun x p => ∃ y, R x y ∧ YesMetaZFC.SetTheory.KPair_d M p x y
  have fTotal : ∀ x, ∃ p, F x p := by
    intro x
    obtain ⟨y, hy⟩ := total x
    obtain ⟨p, hp⟩ := pair x y
    exact ⟨p, y, hy, hp⟩
  have fUnique : ∀ x p q, F x p → F x q → p = q := by
    rintro x p q ⟨y, hy, hp⟩ ⟨z, hz, hq⟩
    have same : y = z := unique x y z hy hz
    subst z
    exact YesMetaZFC.SetTheory.kpair_unique_l M ext hp hq
  obtain ⟨graph, spec⟩ := replacement F (encode R admitted) fTotal fUnique
  refine ⟨graph, fun p => ?_⟩
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hp⟩ := (spec p).mp h
    exact ⟨x, y, hx, hy, hp⟩
  · rintro ⟨x, y, hx, hy, hp⟩
    exact (spec p).mpr ⟨x, hx, y, hy, hp⟩
