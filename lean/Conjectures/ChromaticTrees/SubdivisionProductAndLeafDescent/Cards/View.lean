import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cuts.RootIso

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

open Cuts SimpleGraph
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The actual unlabelled rooted tree obtained from a finite simple tree. -/
def rooted (h : G.IsTree) (r : V) : RTree := Classical.choose (from_graph G r h)

theorem rooted_spec (h : G.IsTree) (r : V) : Represents G r (rooted h r) :=
  Classical.choose_spec (from_graph G r h)

theorem rooted_U (h : G.IsTree) (r : V) : (rooted h r).U = cutU G :=
  (rooted_spec h r).agrees.2.2.2.symm

theorem rooted_size (h : G.IsTree) (r : V) : (rooted h r).order = Fintype.card V :=
  (rooted_spec h r).agrees.2.1.symm

theorem rooted_eq (h : G.IsTree) {r : V} {x : RTree} (hx : Represents G r x) :
    rooted h r = x :=
  P_injective ((rooted_spec h r).agrees.2.2.1.symm.trans hx.agrees.2.2.1)

theorem rooted_iso_iff (h : G.IsTree) (k : H.IsTree) (r : V) (s : W) :
    rooted h r = rooted k s ↔ ∃ e : G ≃g H, e r = s := by
  rw [← cutP_eq_iff_iso h k, (rooted_spec h r).agrees.2.2.1,
    (rooted_spec k s).agrees.2.2.1, P_injective.eq_iff]

end StanleyRed.Cards
