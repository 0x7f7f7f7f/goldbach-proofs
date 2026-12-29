import Conjectures.ArxivProblems.FourHomogeneous
-- SPDX-License-Identifier: Apache-2.0
/-!
## Two colours in every open neighbourhood of a bridgeless cubic graph

We use the verified reductions of zhilizeng6648 in FourHomogeneous,
submission sub_5c389f044f7e302a7c920fd3c1c6ca01. The strategy and
exception list are due to August Norman, Hexagon 2612.08707v1.
The two boundary darts below turn the bridge hypothesis into the cut
condition needed by the spanning lemma for those eight obstructions.
-/

theorem Conjectures.ArxivProblems.BridgelessHomogeneous : by
  classical
  exact
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 → (∀ x y, G.Adj x y → ¬ G.IsBridge s(x,y)) → (∃ f : V → ℕ, (∀ x y, G.Adj x y → f x ≠ f y) ∧ ∀ x, ((G.neighborFinset x).image f).card=2) := by
  classical
  refine ⟨22, ?_⟩
  intro V _ G _ hsize hconn h3 hbridge
  have hlink : (Chroma.Frame.original G h3).Linked 2 := by
    intro S hS hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, _, hy⟩ := Finset.exists_of_ssubset hS
    obtain ⟨w⟩ := hconn x y
    obtain ⟨d, _, hd, he⟩ := w.exists_boundary_dart (S : Set V) hx hy
    have hr : (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.fst d.snd := by
      by_contra hn
      exact hbridge _ _ d.adj (SimpleGraph.isBridge_iff.mpr hn)
    obtain ⟨p⟩ := hr
    obtain ⟨e, _, hf, hg⟩ := p.exists_boundary_dart (S : Set V) hd he
    obtain ⟨ha, hb⟩ := SimpleGraph.deleteEdges_adj.mp e.adj
    by_contra hbad
    obtain ⟨h₁, h₂⟩ := Chroma.Frame.cross_unique_of_le_one
      (G := Chroma.Frame.original G h3) (S := S) (by omega)
      hd ((G.mem_neighborFinset _ _).mpr d.adj) he
      hf ((G.mem_neighborFinset _ _).mpr ha) hg
    apply hb
    rw [← h₁, ← h₂]
    exact Set.mem_singleton _
  have eliminate : ∀ H : Chroma.Frame V, ¬ H.Least := by
    intro H hH
    refine Chroma.HighMark.end_long ?_ hH.long
    intro k lo hi
    exact ⟨Chroma.HighMark.sub_closed lo hi, Chroma.HighMark.center_closed lo hi⟩
  have hclear : (Chroma.Frame.original G h3).Clear := by
    apply hlink.clear_of_not_exceptional
    rintro ⟨T, hT, occurs⟩
    have size := occurs.verts_card
    change (Finset.univ : Finset V).card = T.length at size
    rw [Finset.card_univ] at size
    have hbound : T.length ≤ 22 := by
      simp only [Chroma.badEight, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    omega
  have hp : (Chroma.Frame.original G h3).Paint := by
    by_contra h
    obtain ⟨H, hH⟩ := Chroma.Frame.Least.exists_of_bad hclear h
    exact eliminate H hH
  obtain ⟨c, hc⟩ := hp
  obtain ⟨proper, count⟩ := (Chroma.Frame.original_valid G h3 c).mp hc
  refine ⟨Fin.val ∘ c, fun u v e eq => proper u v e (Fin.ext eq), ?_⟩
  intro v
  rw [← Finset.image_image (g := Fin.val) (f := c), Finset.card_image_of_injective _ Fin.val_injective]
  exact count v
