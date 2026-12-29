import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Late.Variance

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Late discrepancies are excluded by the three actual degree bounds.
Take the largest discrepancy degree before the linear cancellations.
The resulting bound on the sum of squares forces this degree to be zero. -/
noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree Late

theorem late {P : Pack} {B : RTree} (hN : 3 ≤ P.size) (h : P.Good B.order)
    (small : ∀ A ∈ P.labels, (A.L - B.L).natDegree + (A.L - B.L).natDegree ≤ B.order)
    (hg : (P.whole id - P.whole (fun _ => B)).natDegree ≤ B.order * (P.size-1))
    (hl : (P.leaves id - P.leaves (fun _ => B)).natDegree ≤ B.order * (P.size-2))
    (hk : (P.outer id - P.outer (fun _ => B)).natDegree ≤ B.order * (P.size-2)) :
    ∀ A ∈ P.labels, A = B := by
  have hn : P.labels ≠ 0 := fun e => P.size_pos.ne' (Multiset.card_eq_zero.mpr e)
  obtain ⟨M,hm,hmax⟩ := Multiset.exists_max_image (fun A => (delta B A).natDegree) hn
  let d := (delta B M).natDegree
  have hd : d+d ≤ B.order := small M hm
  have hb : Bounds B d P.labels := ⟨h,hmax⟩
  have ha := hb.all_linear hd hg
  have ht := hb.tip_linear hd hN hl
  have ho := hb.outer_bound hN ha ht hk
  have hv := hb.variance hd hN ha ho
  have hz := hb.peak_zero hv hm rfl
  rw [hz] at hb
  exact hb.rigid

end StanleyRed.Decoration.Pack
