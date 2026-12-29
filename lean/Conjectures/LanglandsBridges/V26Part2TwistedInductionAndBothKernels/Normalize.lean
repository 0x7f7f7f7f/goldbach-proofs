import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.NormalizeIw

/-!
The subgroup defined by any real weight contains a conjugate of the
standard Iwahori. This includes the boundary of the chamber.
-/

namespace LiuSplit
open LiuInert.Inert (Scale)

variable {n q : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H]
  {ord : k → ℤ} {π : k} {g : H →* Mat k n}

theorem all_to_iw (s : Scale k q ord π) (hg : model g) (y : Fin n → ℝ) :
    ∃ a : H, ∀ b : H, Iw g b → a⁻¹*b*a ∈ level s g y := by
  obtain ⟨x, hx, a, ha⟩ := Normalize.to_chamber s hg y
  exact ⟨a, fun _ hb => ha.conj s hg (hx.level_mem s hg hb)⟩

theorem regular_to_iw (s : Scale k q ord π) (hg : model g) : Normalizes s g :=
  fun y _ => all_to_iw s hg y

end LiuSplit
