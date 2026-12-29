import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Rigidity
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.RootTest

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Self-certification, including reconstruction of the unique candidate. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open MvPolynomial (pderiv)
variable {B x : RTree} {b N : ℕ}

/-- Re-rooting is essential: the input vertex need not be a port. -/
theorem member_iff (hN : 2 ≤ N) (hn : x.order = B.order * N) :
    x.U ∈ AlgebraOf B ↔ ∃ H : RTree, H.order = N ∧ ReRoot x (decorate B H) := by
  constructor
  · intro hm
    obtain ⟨P,hP,hs,hr⟩ := tile_of_member B x hn hm
    have h' : P.flat.U ∈ AlgebraOf B := hr.equal_U ▸ hm
    exact ⟨_,P.shape_order.trans hs, P.decorated hP (by omega) h' ▸ hr⟩
  rintro ⟨H,_,hr⟩
  rw [hr.equal_U]
  exact decorate_mem B H

theorem open_power (B : RTree) (N : ℕ) :
    reflect (B.order*N) (B.L^N) = (wt B.P)^N := by
  induction N with
  | zero => simp [reflect_one]
  | succ N ih =>
    have h : (B.L^N).natDegree ≤ B.order*N := by
      rw [natDegree_pow, L_degree, Nat.mul_comm]
    rw [pow_succ, pow_succ, Nat.mul_succ, reflect_mul _ _ h B.L_degree.le, ih, L,
      reflect_reflect]

theorem high_of_member (hN : 2 ≤ N) (hn : x.order = B.order * N)
    (hm : x.U ∈ AlgebraOf B) :
    ∀ i, i < B.order → pderiv (x.order-i) x.U = ((wt B.P)^N).coeff i := by
  intro i hi
  obtain ⟨P,hP,hs,hr⟩ := tile_of_member B x hn hm
  have h' : P.flat.U ∈ AlgebraOf B := hr.equal_U ▸ hm
  have hw := Window.inside hN hi
  have he := P.top_row (Fit.ref B P.labels) (hs.symm ▸ hw)
  rw [Pack.whole, body_const, show P.labels.card=N from hs, hs] at he
  have hle : i ≤ B.order * N := by
    have z := Nat.mul_le_mul_left B.order (show 1 ≤ N by omega)
    rw [Nat.mul_one] at z
    omega
  rw [hr.equal_U, ← P.realize_id, P.compare B hP h', hn, he, ← open_power,
    coeff_reflect, revAt_le hle]

theorem candidate_of_member (hN : 2 ≤ N) (hn : x.order = B.order * N)
    (hm : x.U ∈ AlgebraOf B) :
    RootTest.candidate x.order B.order N x.U = B.L :=
  RootTest.candidate_eq (by omega) rfl (high_of_member hN hn hm)

theorem test_iff_product (hN : 2 ≤ N) (hn : x.order = b * N) :
    RootTest.Test x.order b N x.U ↔
    ∃ B H : RTree, B.order = b ∧ H.order = N ∧ ReRoot x (decorate B H) := by
  constructor
  · intro ht
    obtain ⟨B,rfl,_,hm⟩ := RootTest.sound ht
    obtain ⟨H,he,hr⟩ := (member_iff hN hn).mp hm
    exact ⟨B,H,rfl,he,hr⟩
  rintro ⟨B,H,rfl,he,hr⟩
  have hm := (member_iff hN hn).mpr ⟨H,he,hr⟩
  exact RootTest.complete (by omega) rfl (high_of_member hN hn hm) hm

theorem unique_block {y B' : RTree} (hN : 2 ≤ N)
    (hn : x.order = B.order*N) (hn' : y.order = B'.order*N)
    (he : x.U = y.U) (hb : B.order = B'.order)
    (hm : x.U ∈ AlgebraOf B) (hm' : y.U ∈ AlgebraOf B') : B = B' := by
  apply RootTest.L_injective
  rw [← candidate_of_member hN hn hm, ← candidate_of_member hN hn' hm',hn,hn',he,hb]

end StanleyRed.Decoration
