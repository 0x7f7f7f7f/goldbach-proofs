import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.Library

theorem Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations :
(∀ M : YesMetaZFC.SetTheory.Structure.{0},
  M.Models YesMetaZFC.SetTheory.ZF →
  ∃ (classes : (M.Domain → Prop) → Prop)
    (relations : (M.Domain → M.Domain → Prop) → Prop),
    (∀ A, classes (fun x => M.mem x A)) ∧
    (∀ i, relations (fun x y => y = i)) ∧
    (∀ F, relations F → relations (fun x p =>
      ∃ y, F x y ∧ YesMetaZFC.SetTheory.KPair_d M p x y)) ∧
    (∀ F, relations F → ∀ D, classes (fun y => ∃ x, M.mem x D ∧ F x y)) ∧
    (∀ P, classes P → ∀ B, ∃ S, ∀ y, M.mem y S ↔ M.mem y B ∧ P y) ∧
    (∀ F, relations F → ∀ D, (∀ x, M.mem x D → ∃ y, F x y) →
      ∃ B, ∀ x, M.mem x D → ∃ y, M.mem y B ∧ F x y) ∧
    (∀ F, relations F → ∀ D, (∀ x, M.mem x D → ∃ y, F x y) →
      (∀ x y z, M.mem x D → F x y → F x z → y = z) →
      ∃ B, ∀ y, M.mem y B ↔ ∃ x, M.mem x D ∧ F x y)) ∧
(∀ (M : YesMetaZFC.SetTheory.Structure.{0})
  (relations : (M.Domain → M.Domain → Prop) → Prop) (κ : M.Domain),
  let witness := fun R : M.Domain → M.Domain → Prop =>
    (∀ x, ∃ y, R x y) ∧
    (∀ x y z, R x y → R x z → y = z) ∧
    (∀ x y a b, R x a → R y b → (M.mem x y ↔ M.mem a b)) ∧
    (∀ (n : Nat) (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n)
      (fromEnv toEnv : YesMetaZFC.SetTheory.Env M n),
      (∀ i, R (fromEnv.bound i) (toEnv.bound i)) →
      (∀ i, R (fromEnv.free i) (toEnv.free i)) →
      (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies fromEnv φ ↔
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies toEnv φ)) ∧
    M.IsOrdinal κ ∧
    (∃ image, M.IsOrdinal image ∧ R κ image ∧ κ ≠ image) ∧
    (∀ α, M.IsOrdinal α → M.mem α κ → R α α)
  M.IsOrdinal κ →
  (∀ height, M.IsOrdinal height →
    ∃ R, relations R ∧ witness R ∧
      ∃ image, M.IsOrdinal image ∧ R κ image ∧ M.mem height image) →
  ∃ R, relations R ∧ witness R) := by
  constructor
  · intro M z
    let X := Reinhardt.SetTheory.NBG.ClassPart.definable M
    have sep : Reinhardt.SetTheory.NBG.ClassSeparation X := Reinhardt.SetTheory.NBG.definable_separation z
    have coll : Reinhardt.SetTheory.NBG.ClassCollection X := Reinhardt.SetTheory.NBG.definable_collection z
    refine ⟨X.Contains, X.Relates, X.set, ?_, fun _ h => X.graphCode z.1 h,
      fun _ h => X.imagePredicate h, fun _ h => sep h, fun _ h => coll h, ?_⟩
    · intro i
      exact X.ofDef (Reinhardt.SetTheory.NBG.Henkin.Definable.eqParam z.1 (1 : Fin 2) i)
    · intro F h D ht hu
      exact Reinhardt.SetTheory.NBG.parameterizedClassReplacement_of_separation_collection
        sep coll h D ht (fun {x y w} hx => hu x y w hx)
  · intro M relations κ witness hk hs
    obtain ⟨R, admitted, hw, _⟩ := hs κ hk
    exact ⟨R, admitted, hw⟩
