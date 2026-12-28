import Conjectures.YesMetaSetTheory.ReinhardtLargeCardinalFoundations.Library

theorem Conjectures.YesMetaSetTheory.ReinhardtLargeCardinalFoundations :
∀ (M : YesMetaZFC.SetTheory.Structure.{0}) (κ : M.Domain),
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
    ∃ R, witness R ∧
      ∃ image, M.IsOrdinal image ∧ R κ image ∧ M.mem height image) →
  ∃ R, witness R
:= by
  intro M κ
  dsimp only
  intro hκ heights
  have hSuper : Reinhardt.SetTheory.NBG.SuperReinhardt κ := by
    refine ⟨hκ, ?_⟩
    intro height hHeight
    obtain ⟨R, ⟨total, single, members, formulas, ord, moves, fixes⟩, above⟩ :=
      heights height hHeight
    let j : Reinhardt.SetTheory.NBG.VToVEmbedding M := {
      relation := R
      isFunction := ⟨total, fun {x y z} => single x y z⟩
      preserves_mem := fun {x y a b} => members x y a b
    }
    exact ⟨j, ⟨fun φ fromEnv toEnv hEnv =>
      formulas _ φ fromEnv toEnv hEnv.1 hEnv.2, ⟨⟨ord, moves⟩, fixes⟩⟩, above⟩
  obtain ⟨j, elementary, ⟨hOrd, hMove⟩, hFix⟩ :=
    Reinhardt.SetTheory.NBG.superReinhardt_toReinhardt hSuper
  exact ⟨j.relation, j.isFunction.total, fun _ _ _ => j.isFunction.functional,
    fun _ _ _ _ => j.preserves_mem,
    fun _ φ fromEnv toEnv hBound hFree => elementary φ fromEnv toEnv ⟨hBound, hFree⟩,
    hOrd, hMove, hFix⟩
