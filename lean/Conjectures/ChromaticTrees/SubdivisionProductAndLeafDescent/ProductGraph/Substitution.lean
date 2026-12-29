import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.ProductGraph.Represents

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.ProductGraph
open SimpleGraph Cuts RTree

variable {V W V' : Type} [Fintype V] [Fintype W] [Fintype V']
  {G : SimpleGraph V} {G' : SimpleGraph V'} {K : SimpleGraph W} {r : W}
  {B : RTree}

theorem isTree (hG : G.IsTree) (hK : K.IsTree) (r : W) :
    (product G K r).IsTree := by
  obtain ⟨v⟩ := hG.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph G v hG
  obtain ⟨B,hB⟩ := from_graph K r hK
  exact (represents hx hB).agrees.1

theorem cutU_eq (hG : G.IsTree) (hB : Represents K r B) :
    cutU (product G K r) = Decoration.theta B (cutU G) := by
  obtain ⟨v⟩ := hG.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph G v hG
  rw [(represents hx hB).agrees.2.2.2,hx.agrees.2.2.2,Decoration.decorate_U]

/-- Compute the open polynomial of the block directly from its rooted
graph cut sum, without passing a chosen abstract model to the caller. -/
def rootL (K : SimpleGraph W) (r : W) : Polynomial R :=
  Polynomial.reflect (Fintype.card W) (wt (cutP K r))

theorem rootL_eq (hB : Represents K r B) : rootL K r = B.L := by
  rw [rootL,hB.agrees.2.1,hB.agrees.2.2.1,L]

def substitution (K : SimpleGraph W) (r : W) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => closeP (rootL K r ^ i)

@[simp] theorem substitution_p (K : SimpleGraph W) (r : W) (i : ℕ) :
    substitution K r (p i) = closeP (rootL K r ^ i) := MvPolynomial.aeval_X _ _

theorem substitution_eq (hB : Represents K r B) :
    substitution K r = Decoration.theta B := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [show MvPolynomial.X i = p i from rfl,substitution_p,rootL_eq hB,Decoration.theta_p]
  rfl

theorem cutU_product (hG : G.IsTree) (hK : K.IsTree) (r : W) :
    cutU (product G K r) = substitution K r (cutU G) := by
  obtain ⟨B,hB⟩ := from_graph K r hK
  rw [cutU_eq hG hB,substitution_eq hB]

theorem project_product (hG : G.IsTree) (hK : K.IsTree) (r : W) :
    Decoration.project (Fintype.card W) (cutU (product G K r)) = cutU G := by
  obtain ⟨B,hB⟩ := from_graph K r hK
  rw [cutU_eq hG hB,hB.agrees.2.1,Decoration.project_theta]

theorem cutU_iff (hG : G.IsTree) (hG' : G'.IsTree) (hK : K.IsTree) (r : W) :
    cutU (product G K r) = cutU (product G' K r) ↔ cutU G = cutU G' := by
  constructor
  · intro he
    rw [← project_product hG hK r,← project_product hG' hK r,he]
  intro he
  rw [cutU_product hG hK,cutU_product hG' hK,he]

omit [Fintype V] [Fintype W] [Fintype V'] in
theorem lower_noniso (h : ¬ Nonempty (product G K r ≃g product G' K r)) :
    ¬ Nonempty (G ≃g G') := fun h' => h (liftIso_nonempty h' K r)

end StanleyRed.ProductGraph
