import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Cells

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to a quartic field with two real places and a complex place,
-- from dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715),
-- under Apache-2.0, retaining the original module credits.

noncomputable section
open MeasureTheory Finset Real
open scoped Classical
namespace Quartic7.LogGrid
open Semi
variable {v : Space} {V : Finset Space}

structure Regular (W : Set Space) : Prop where
  bounded : Bornology.IsBounded W
  boundary : volume (frontier W) = 0
  away : ∀ x ∈ closure W, solid x

theorem rect_frontier (a b : ℝ) : volume (frontier (rect a b)) = 0 := by
  apply Set.OrdConnected.null_frontier
  apply Set.ordConnected_pi
  intro i _
  infer_instance

theorem cell_regular (hv : solid v) (r : ℝ) : Regular (cell v r) := by
  refine ⟨cell_bounded hv r,?_,?_⟩
  · have hd : DifferentiableOn ℝ (chart v) (frontier (rect 0 r)) :=
      fun s _ => (chart_strict v s).hasFDerivAt.differentiableAt.differentiableWithinAt
    have hc : IsCompact (closure (rect 0 r)) :=
      (square_compact 0 r).of_isClosed_subset isClosed_closure
        (closure_minimal (rect_sub _ _) (square_compact _ _).isClosed)
    have hu : closure (cell v r) ⊆ chart v '' closure (rect 0 r) :=
      closure_minimal (Set.image_mono subset_closure) (hc.image (chart_cont _)).isClosed
    have hl : chart v '' interior (rect 0 r) ⊆ interior (cell v r) :=
      interior_maximal (Set.image_mono interior_subset) (chart_open hv _ isOpen_interior)
    apply measure_mono_null _
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd (rect_frontier _ _))
    intro y hy
    obtain ⟨s,hs,rfl⟩ := hu hy.1
    exact ⟨s,⟨hs,fun h => hy.2 (hl ⟨s,h,rfl⟩)⟩,rfl⟩
  intro x hx
  obtain ⟨s,_,rfl⟩ := cell_closure v r hx
  exact solid_chart hv _

theorem patch_regular (hv : ∀ v ∈ V, solid v) (r : ℝ) : Regular (patch V r) := by
  induction V using Finset.induction_on with
  | empty =>
    simp only [patch,notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    constructor
    · exact Bornology.isBounded_empty
    · simp
    · simp
  | insert v V h ih =>
    have hu := cell_regular (hv v (mem_insert_self _ _)) r
    have hw := ih fun w hw => hv w (mem_insert_of_mem hw)
    have he : patch (insert v V) r = cell v r ∪ patch V r := by
      simp [patch]
    rw [he]
    refine ⟨hu.bounded.union hw.bounded,
      measure_mono_null (frontier_union_subset _ _) (measure_union_null
        (measure_mono_null Set.inter_subset_left hu.boundary)
        (measure_mono_null Set.inter_subset_right hw.boundary)),?_⟩
    rw [closure_union]
    exact fun x hx => hx.elim (hu.away x) (hw.away x)


end Quartic7.LogGrid
namespace Quartic7.Semi
open LogGrid

def cube (d : ℝ) : Set Space := cell base (Real.log (1+d))

theorem cube_frontier (d : ℝ) : volume (frontier (cube d)) = 0 :=
  (cell_regular solid_base _).boundary
theorem cube_bounded (d : ℝ) : Bornology.IsBounded (cube d) :=
  cell_bounded solid_base _
theorem cube_pos {d : ℝ} (hd : 0 < d) : 0 < vol (cube d) :=
  cell_vol_pos solid_base (log_pos (by linarith))
theorem cube_away (d : ℝ) : ∀ x ∈ closure (cube d), solid x :=
  (cell_regular solid_base _).away
end Quartic7.Semi

namespace Quartic7.LogGrid
open Semi
lemma cube_cell (r : ℝ) : cube (exp r - 1) = cell base r := by
  rw [cube,show 1 + (exp r - 1) = exp r by ring, Real.log_exp]

end Quartic7.LogGrid
