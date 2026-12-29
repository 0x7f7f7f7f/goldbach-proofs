import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Triple.Early
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Triple.Square

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Triple
open Polynomial RTree

theorem step {b h : ℕ} {e a c d : R[X]} (ht : Trial b e a c d) (hp : 0 < h)
    (ha : AtLeast a h) (hc : AtLeast c h) (hd : AtLeast d h) :
    AtLeast a (h+1) ∧ AtLeast c (h+1) ∧ AtLeast d (h+1) := by
  obtain ⟨f,he,hz⟩ := forced_square ht hp ha hc hd
  have h₁ := square_zero he hz
  obtain ⟨hc',hs⟩ := until_double ht hp ha hc hd
  have h₂ := hs h (by omega)
  rw [part_add,h₁,zero_add] at h₂
  exact ⟨ha.next h₁,hc'.mono (by omega),hd.next h₂⟩

theorem all_zero {b : ℕ} {e a c d : R[X]} (ht : Trial b e a c d)
    (ha : AtLeast a 1) (hc : AtLeast c 1) (hd : AtLeast d 1) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  have h (n : ℕ) : AtLeast a (n+1) ∧ AtLeast c (n+1) ∧ AtLeast d (n+1) := by
    induction n with
    | zero => exact ⟨ha,hc,hd⟩
    | succ n ih => exact step ht (Nat.zero_lt_succ _) ih.1 ih.2.1 ih.2.2
  exact ⟨part_all (fun k => (h k).1 k (by omega)),
    part_all (fun k => (h k).2.1 k (by omega)),
    part_all (fun k => (h k).2.2 k (by omega))⟩

theorem eq_of_L {A B : RTree} (ha : A.order = B.order) (he : A.L-B.L=0) : A = B := by
  have h := sub_eq_zero.mp he
  rw [L,L,ha] at h
  have h' := congrArg (reflect B.order) h
  rw [reflect_reflect,reflect_reflect] at h'
  exact P_injective (by simpa only [wt_one] using congrArg (eval (1 : R)) h')

/-- A three-vertex skeleton with three equal-order true rooted trees.
No equality of the three labels is assumed. -/
theorem rigid {A C D B : RTree} (ha : A.order = B.order)
    (hc : C.order = B.order) (hd : D.order = B.order)
    (he : (graftR (graftR C A) D).U = (graftR (graftR B B) B).U) :
    A = B ∧ C = B ∧ D = B := by
  obtain ⟨ea,ec,ed⟩ := all_zero (trial_data ha hc hd he)
    (base_diff ha) (base_diff hc) (base_diff hd)
  exact ⟨eq_of_L ha ea,eq_of_L hc ec,eq_of_L hd ed⟩

end StanleyRed.Triple
