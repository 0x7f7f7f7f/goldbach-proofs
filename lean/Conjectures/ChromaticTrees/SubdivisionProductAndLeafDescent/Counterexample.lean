import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cuts.RootIso
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mark

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! A shared formulation of the minimal-pair exclusion. The competing
graphs may have different vertex types. -/
noncomputable section
namespace StanleyRed
open RTree Cuts SimpleGraph Polynomial

theorem RTree.order_le_of_U {x y : RTree} (h : x.U = y.U) : x.order ≤ y.order := by
  by_contra! he
  have hr := x.pderiv_U_high (j:=x.order) (fun _ ha => child_lt ha)
  have hl := x.L_monic.coeff_natDegree
  rw [L_degree] at hl
  rw [hl,h, y.pderiv_U_high (fun _ ha => (child_lt ha).trans he),
    coeff_eq_zero_of_natDegree_lt (by rw [L_degree]; exact he)] at hr
  exact zero_ne_one hr

variable {V W : Type} [Fintype V] [Fintype W] {F : SimpleGraph V} {J : SimpleGraph W}

theorem equal_order (hf : F.IsTree) (hj : J.IsTree) (he : cutU F = cutU J) :
    Fintype.card V = Fintype.card W := by
  obtain ⟨v⟩ := hf.connected.nonempty
  obtain ⟨u⟩ := hj.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph F v hf
  obtain ⟨y,hy⟩ := from_graph J u hj
  rw [hx.agrees.2.2.2,hy.agrees.2.2.2] at he
  rw [hx.agrees.2.1,hy.agrees.2.1]
  exact le_antisymm (order_le_of_U he) (order_le_of_U he.symm)

def BadPair (F : SimpleGraph V) (J : SimpleGraph W) : Prop :=
  F.IsTree ∧ J.IsTree ∧ cutU F = cutU J ∧ ¬ Nonempty (F ≃g J)

def Minimal (F : SimpleGraph V) (J : SimpleGraph W) : Prop :=
  BadPair F J ∧ ∀ {A B : Type} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B}, BadPair G H → Fintype.card V ≤ Fintype.card A

end StanleyRed
