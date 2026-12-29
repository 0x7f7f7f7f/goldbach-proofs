import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Avoid

/-
SPDX-License-Identifier: Apache-2.0

Successively freeze the absence of each layer, halve the band, and
avoid one more graph. Compactness gives parameters in every interval.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter PiNat

variable {d : Detector}

structure Advance (n : ℕ) (A B : Box d) : Prop where
  refines : B.Refines A
  longer : A.m < B.m
  shrink : B.width ≤ A.width / 2
  away : B.avoids n
  clear : B.clear n

theorem Box.advance (n : ℕ) (A : Box d) : ∃ B, Advance n A B := by
  obtain ⟨B,r,b,e⟩ := A.escape n
  obtain ⟨C,s,c⟩ := B.half
  obtain ⟨D,t,f⟩ := C.skip n
  refine ⟨D,⟨(t.trans s).trans r,b.trans_le (t.trans s).length,?_,(t.trans s).away e,f⟩⟩
  exact t.narrow.trans (c.trans (div_le_div_of_nonneg_right r.narrow (by norm_num)))

structure Chain (d : Detector) where
  box : ℕ → Box d
  first : (box 0).width = 1
  next : ∀ i, Advance i (box i) (box (i+1))

theorem chain_ex (d : Detector) : Nonempty (Chain d) := by
  classical
  obtain ⟨A,h⟩ := Box.start d
  choose step hs using (Box.advance (d := d))
  let B (n : ℕ) : Box d := Nat.rec A step n
  exact ⟨⟨B,h,fun i => hs i (B i)⟩⟩

namespace Chain
variable (c : Chain d)

theorem antitone {i j : ℕ} (h : i ≤ j) : (c.box j).Refines (c.box i) := by
  induction j, h using Nat.le_induction with
  | base => exact Box.Refines.refl _
  | succ n _ ih => exact (c.next n).refines.trans ih

theorem index_le (n : ℕ) : n ≤ (c.box n).m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (c.next n).longer)

theorem narrow (n : ℕ) : (c.box n).width ≤ (1/2 : ℝ) ^ n := by
  induction n with
  | zero => exact le_of_eq (by rw [c.first,pow_zero])
  | succ n ih =>
    rw [pow_succ]
    linarith [(c.next n).shrink]

theorem small_width {ε : ℝ} (ep : 0 < ε) :
    ∃ i, (c.box i).width < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨i,hi⟩ := (h.eventually_lt_const ep).exists
  exact ⟨i, (c.narrow i).trans_lt hi⟩

theorem base_ex : ∃ z, ∀ i : ℕ, z ∈ (c.box i).base := by
  obtain ⟨z,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (c.box i).base) (fun i => (c.next i).refines.base_sub)
    (fun i => nonempty_Icc.mpr (c.box i).lr.le) isCompact_Icc (fun _ => isClosed_Icc)
  exact ⟨z,mem_iInter.mp h⟩

theorem band_ex : ∃ t, ∀ i : ℕ, t ∈ (c.box i).band := by
  obtain ⟨t,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (c.box i).band) (fun i => (c.next i).refines.band_sub)
    (fun i => nonempty_Icc.mpr (c.box i).ab.le) isCompact_Icc (fun _ => isClosed_Icc)
  exact ⟨t,mem_iInter.mp h⟩

theorem outside {q : K} (ne : q ≠ d.p) : ∃ i, q ∉ cylinder d.p (c.box i).m := by
  obtain ⟨i,h⟩ := exists_disjoint_cylinder (isClosed_singleton (x := q)) (x := d.p)
    (fun e => ne (Eq.symm e))
  exact ⟨i,fun e => disjoint_left.mp h rfl (cylinder_anti _ (c.index_le i) e)⟩

end Chain
end SplitGraph
