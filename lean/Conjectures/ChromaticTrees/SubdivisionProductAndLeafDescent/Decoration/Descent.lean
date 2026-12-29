import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Graph
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Counterexample

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Strict descent and exclusion from a least counterexample. -/
noncomputable section
namespace StanleyRed.ProductGraph
open SimpleGraph Cuts RTree Decoration

variable {V V' W : Type} [Fintype V] [Fintype V'] [Fintype W]
  {T : SimpleGraph V} {J : SimpleGraph V'} {K : SimpleGraph W} {r : W} {N : ℕ}

theorem quotient (ht : T.IsTree) (hk : K.IsTree) (h : HasProduct T K r N) :
    ∃ G : SimpleGraph (Fin N), G.IsTree ∧ Nonempty (T ≃g product G K r) ∧
      project (Fintype.card W) (cutU T) = cutU G ∧
      cutU T = substitution K r (cutU G) := by
  obtain ⟨G,hg,⟨e⟩⟩ := h
  obtain ⟨u⟩ := ht.connected.nonempty
  refine ⟨G,hg,⟨e⟩,?_,?_⟩
  · rw [iso_U e u, project_product hg hk]
  rw [iso_U e u, cutU_product hg hk]

omit [Fintype V] [Fintype V'] in
theorem quotient_unique {G H : SimpleGraph (Fin N)} (hg : G.IsTree) (hh : H.IsTree)
    (hk : K.IsTree) (e : T ≃g product G K r) (f : J ≃g product H K r)
    (he : Nonempty (T ≃g J)) : Nonempty (G ≃g H) := by
  obtain ⟨d⟩ := he
  exact (iso_iff hg hh hk r).mp ⟨(e.symm.trans d).trans f⟩

theorem strict_descent (hp : BadPair T J) (hk : K.IsTree) (hb : 2 ≤ Fintype.card W)
    (hN : 2 ≤ N) (h : HasProduct T K r N) :
    N < Fintype.card V ∧
      ∃ G H : SimpleGraph (Fin N), BadPair G H ∧ Nonempty (T ≃g product G K r) ∧
        Nonempty (J ≃g product H K r) ∧ project (Fintype.card W) (cutU T) = cutU G ∧
        project (Fintype.card W) (cutU J) = cutU H := by
  obtain ⟨ht,hj,hu,hne⟩ := hp
  have hm := h.mem ht hk
  obtain ⟨G,hg,⟨e⟩,e₁,_⟩ := quotient ht hk h
  have hn := Fintype.card_congr e.toEquiv
  rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] at hn
  have hjn := (equal_order ht hj hu).symm.trans hn
  rw [hu] at hm
  have h' := (self_certify hj hk r hN hjn).mp hm
  obtain ⟨H,hh,⟨f⟩,e₂,_⟩ := quotient hj hk h'
  have hlt := Nat.mul_le_mul_right N hb
  rw [Nat.two_mul] at hlt
  refine ⟨by omega,G,H,⟨hg,hh,?_,?_⟩,⟨e⟩,⟨f⟩,e₁,e₂⟩
  · rw [← e₁,← e₂,hu]
  rintro ⟨a⟩
  exact hne ⟨(e.trans (liftIso a K r)).trans f.symm⟩

theorem minimal_exclusion (hp : Minimal T J) (hk : K.IsTree) (hb : 2 ≤ Fintype.card W)
    (hN : 2 ≤ N) : ¬ HasProduct T K r N := by
  intro h
  obtain ⟨hlt,_,_,bad,_⟩ := strict_descent hp.1 hk hb hN h
  have he := hp.2 bad
  rw [Fintype.card_fin] at he
  omega

theorem minimal_fails_test (hp : Minimal T J) {b : ℕ} (hb : 2 ≤ b)
    (hN : 2 ≤ N) (hn : Fintype.card V = b * N) :
    ¬ RootTest.Test (Fintype.card V) b N (cutU T) := by
  intro ht
  obtain ⟨K,hk,_,h⟩ := (test_iff hp.1.1 hN hn).mp ht
  exact minimal_exclusion hp hk (by simpa) hN h

end StanleyRed.ProductGraph
