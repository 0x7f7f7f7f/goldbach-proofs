import Mathlib
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.NoGrid
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Tiling

-- SPDX-License-Identifier: Apache-2.0
/- Formalization of the planar counterexample of Heng Li and Zhiwei Zhang,
   The periodic tiling conjecture in the plane, 2612.11440v1.
   We scale the vertical axis so each uncut column has height one.
   The obstruction uses a finite support adjoint argument and an integral
   telescoping identity. The covering is exact on half-open rectangles. -/

open TilingPlane TilingPlane.ArrayProof

theorem Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf : ¬ (by
  classical
  exact
    let V := Fin 2 → ℝ
    ∀ B : Set V, Bornology.IsBounded B → MeasureTheory.NullMeasurableSet B MeasureTheory.volume → 0 < MeasureTheory.volume B →
    let tiles := fun T : Set V => ∀ᵐ x ∂MeasureTheory.volume, ∃! t : T, x-t.val ∈ B
    (∃ T, tiles T) → ∃ T, tiles T ∧ ∃ b : Module.Basis (Fin 2) ℝ V, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x : V, (x+v ∈ T ↔ x ∈ T)) := by
  intro h
  obtain ⟨W⟩ := width_exists
  obtain ⟨T,ht,hg⟩ := h (region (shape W).box)
    (region_bounded _) (region_measurable _) (region_positive _)
    ⟨centers W,exact_tiles (exact_plane W)⟩
  exact Board.impossible (pieces_apart W) ht hg
