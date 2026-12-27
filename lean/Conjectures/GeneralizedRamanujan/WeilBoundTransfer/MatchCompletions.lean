import Conjectures.GeneralizedRamanujan.WeilBoundTransfer.PositiveBlock
import Conjectures.GeneralizedRamanujan.CompletionTransport
import Conjectures.GeneralizedRamanujan.FaithfulBlockRetwist

namespace ResearchSupport.Defs.Ramanujan
noncomputable section

/-- Two open completions in one irreducible space. Only the Weil image
is tested for compactness. One conjugator works on the entire product. -/
theorem matchCompletions {W H J X I : Type} [Group W] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Group J] [TopologicalSpace X] [IrreducibleSpace X] [MulAction J X]
    (j : J →* H) (B : X → W × DeligneSL →* H) (x y : X)
    (he : ∀ g t a, B (g • t) a = j g * B t a * (j g)⁻¹)
    (hx : IsOpen (MulAction.orbit J x)) (hy : IsOpen (MulAction.orbit J y))
    (E : H → I → ℂ) (a : I → W → ℂ) (z u : I → ℂ) (d : I → ℕ) (n : I → W → ℤ)
    (hE : Topology.IsClosedEmbedding E)
    (ha : ∀ i, IsCompact (closure (Set.range (a i))))
    (hd : ∀ i, 0 < d i ∧ ‖u i‖ = 1 ∧ ‖z i ^ d i * u i‖ = 1)
    (hz : ∀ w i, E (B x (w,1)) i = z i ^ (n i w) * a i w) :
    (∃ g : J, g • x = y ∧ ∀ t, B y t = j g * B x t * (j g)⁻¹) ∧
    IsCompact (closure (Set.range fun w : W => B y (w,1))) ∧ ¬ PositiveBlock (B y) := by
  have hc := (Conjectures.GeneralizedRamanujan.FaithfulBlockRetwist H W I E
    (fun w => B x (w,1)) a z u d n hE ha hd hz).2
  obtain ⟨⟨g,hg,_⟩,hk⟩ := Conjectures.GeneralizedRamanujan.CompletionTransport H W J X j
    (fun t w => B t (w,1)) x y (fun g t w => he g t (w,1)) hx hy hc
  refine ⟨⟨g,hg,fun t => ?_⟩,hk,noPositiveBlock hk⟩
  rw [← hg, he]

end
end ResearchSupport.Defs.Ramanujan
