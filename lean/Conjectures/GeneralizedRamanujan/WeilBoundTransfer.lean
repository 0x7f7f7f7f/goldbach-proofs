import Conjectures.GeneralizedRamanujan.WeilBoundTransfer.MatchCompletions

theorem Conjectures.GeneralizedRamanujan.WeilBoundTransfer :
  (by
  classical
  exact ∀ (W H J X I : Type) [Group W] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Group J] [TopologicalSpace X] [IrreducibleSpace X] [MulAction J X],
    let S := Matrix.SpecialLinearGroup (Fin 2) ℂ
    ∀ (j : J →* H) (B : X → W × S →* H) (x y : X),
    (∀ g t a, B (g • t) a = j g * B t a * (j g)⁻¹) →
    IsOpen (MulAction.orbit J x) → IsOpen (MulAction.orbit J y) →
    ∀ (E : H → I → ℂ) (a : I → W → ℂ) (z u : I → ℂ) (d : I → ℕ) (n : I → W → ℤ),
    Topology.IsClosedEmbedding E →
    (∀ i, IsCompact (closure (Set.range (a i)))) →
    (∀ i, 0 < d i ∧ ‖u i‖ = 1 ∧ ‖z i ^ d i * u i‖ = 1) →
    (∀ w i, E (B x (w,1)) i = z i ^ (n i w) * a i w) →
    (∃ g : J, g • x = y ∧ ∀ t, B y t = j g * B x t * (j g)⁻¹) ∧
    IsCompact (closure (Set.range fun w : W => B y (w,1))) ∧
    ∀ (m r : ℕ) (A : H →* Matrix (Fin m) (Fin m) ℂ)
      (D : W × S →* Matrix (Fin r) (Fin r) ℂ)
      (i : Matrix (Fin m) (Fin r) ℂ) (p : Matrix (Fin r) (Fin m) ℂ),
      Continuous A → p * i = 1 → (∀ t, A (B y t) * i = i * D t) →
      ∀ w s, ‖(D (w, s)).det‖ = 1) := by
  intro W H J X I _ _ _ _ _ _ _ _ _ S j B x y he hx hy E a z u d n hE ha hd hz
  obtain ⟨hg,hc,_⟩ := ResearchSupport.Defs.Ramanujan.matchCompletions j B x y
    he hx hy E a z u d n hE ha hd hz
  exact ⟨hg,hc,fun _ _ A D i p => ResearchSupport.Defs.Ramanujan.fullBlockDet
    (B y) A D i p hc⟩
