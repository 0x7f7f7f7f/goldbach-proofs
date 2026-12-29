import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitPerturb

/-! Diagonal torus elements and the conjugacy property of regular weights. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {n q : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H]
  {ord : k → ℤ} {π : k}

def HasDiag (g : H →* Mat k n) : Prop :=
  ∀ t : Fin n → k, (∀ i, t i ≠ 0) → ∃ a : H,
    g a = Matrix.diagonal (Sum.elim t (fun i => (t i)⁻¹))

def Normalizes (s : Scale k q ord π) (g : H →* Mat k n) : Prop :=
  ∀ y : Fin n → ℝ, Regular y → ∃ a : H, ∀ b : H, Iw g b → a⁻¹*b*a ∈ level s g y

end LiuSplit
