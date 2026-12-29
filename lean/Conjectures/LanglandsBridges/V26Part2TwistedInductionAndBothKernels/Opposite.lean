import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Compare
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Hecke
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Normalize
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDetection
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Bruhat

/-! Opposite final parameters cannot have a common nonzero subquotient. -/
namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H V : Type} [NontriviallyNormedField k] [LocallyCompactSpace k] [Group H]
    [AddCommGroup V] [Module ℂ V] {n q : ℕ} {ord : k → ℤ} {π : k}
    {g : H →* Mat k n} {α β : Fin n → ℂ} {ρ : H →* Module.End ℂ V}
    {W W' : Submodule ℂ (H → ℂ)} {p p' : (H → ℂ) →ₗ[ℂ] V}

theorem opposite (s : Scale k q ord π) (hg : model g)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (pa : Presents g q ord α ρ W p) (pb : Presents g q ord β ρ W' p')
    (hn : 2 ≤ n)
    (hmatch : ∀ i : Fin (n-1), α ⟨i.val, by omega⟩ = β ⟨i.val, by omega⟩)
    (c : ℂ) (hs : c = 1 ∨ c = -1)
    (hla : α ⟨n-1, by omega⟩ = c) (hlb : β ⟨n-1, by omega⟩ = -c) : ∀ v : V, v = 0 := by
  have hD := hasDiag hg
  have he : Eliminates s g := eliminate s hg
  have hd : Detection s g := detection s hg (hasShear hg) hD he (regular_to_iw s hg)
  have hc : Calc s g := hecke_calc s hg he hD
  rcases hs with rfl|rfl
  · exact disjoint_ends s hg hd he hc hα hβ pa pb hn hmatch hla hlb
  rw [neg_neg] at hlb
  exact disjoint_ends s hg hd he hc hβ hα pb pa hn (fun i => (hmatch i).symm) hlb hla

end LiuSplit
