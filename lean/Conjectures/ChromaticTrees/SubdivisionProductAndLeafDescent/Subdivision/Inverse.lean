import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Lift
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Rigid

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

variable {b j : ℕ} {s t : Bag}

theorem close_chosen (hb : 2 ≤ b) (j : ℕ) (x : RTree) (f : Bag → ℕ) :
    (run x fun a => if chosen b j (close a) then f (close a) else 0) =
      (scan (base b) x fun a => if a.1 = special b j then f (close a) else 0) +
      (scan (chosen b j) x fun a => if b ∣ a.1 then f (close a) else 0) := by
  rw [scan,scan,← run_add]
  apply run_congr
  intro a _
  by_cases he : a.1 = special b j
  · simp [close,chosen,base,flag_cons,he,special_ne hb j]
  by_cases hd : b ∣ a.1 <;> simp [close,chosen,base,flag_cons,he,hd]

theorem marked_sum (hb : 2 ≤ b) (hj : 0 < j) (x : RTree) (f : Bag → ℕ) :
    (run (stretch b x) fun a => if chosen b j (close a) then f (close a) else 0) =
      run x fun a => select b j (close a) f := by
  have h := lift_all hb hj x
  rw [close_chosen hb,h.base_eq,h.chosen_eq,← run_add]
  apply run_congr
  intro a ha
  conv_rhs => rw [close,select_cons]
  by_cases he : a.1 = j
  · simp [standard,close,he]
  simp [standard,close,he,(special_eq hb (valid ha).1 hj).not.mpr he]

theorem select_delta (hb : 2 ≤ b) (hs : j ∈ s) (t : Bag) :
    (select b j t fun l => if stamp b j s = l then 1 else 0) =
      s.count j * (if s=t then 1 else 0) := by
  by_cases h : s=t
  · subst t
    simp [select]
  by_cases ht : j ∈ t
  · simp [select,(stamp_eq hb hs ht).not.mpr h,h]
  simp [select,Multiset.count_eq_zero_of_notMem ht,h]

/-- Count the designated components, including each copy of a repeated size.
This also covers j=1. -/
theorem inverse_count (hb : 2 ≤ b) (hj : 0 < j) (hs : j ∈ s) (x : RTree) :
    (profile (stretch b x)).count (stamp b j s) = s.count j * (profile x).count s := by
  rw [count_run,count_run,← run_left]
  let f : Bag → ℕ := fun l => if stamp b j s = l then 1 else 0
  refine Eq.trans ?_ ((marked_sum hb hj x f).trans ?_)
  · apply run_congr
    intro a _
    by_cases he : stamp b j s = close a
    · have hm : chosen b j (close a) := he ▸ stamp_flag hb j s
      simp [f,hm]
    simp [f,he]
  exact run_congr fun a _ => select_delta hb hs (close a)

theorem inverse_coeff (hb : 2 ≤ b) (hj : 0 < j) (hs : j ∈ s) (x : RTree) :
    coefficient x.U s = coefficient (stretch b x).U (stamp b j s) / s.count j := by
  have hn : (s.count j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hs).ne'
  rw [coefficient_U,coefficient_U,inverse_count hb hj hs,Nat.cast_mul,
    eq_div_iff hn,mul_comm]

theorem original_order {x y : RTree} (hb : 2 ≤ b)
    (h : (stretch b x).U = (stretch b y).U) : x.order = y.order := by
  have he := profile_order (profile_iff.mpr h)
  rw [stretch_order hb,stretch_order hb] at he
  have e : x.order-1=y.order-1 := Nat.mul_left_cancel (by omega : 0 < b) (by omega)
  have := x.order_pos
  have := y.order_pos
  omega

theorem descend {x y : RTree} (hb : 2 ≤ b)
    (h : (stretch b x).U = (stretch b y).U) : x.U = y.U := by
  rw [← profile_iff]
  apply Multiset.ext.mpr
  intro l
  have hc (z : RTree) (hl : l ∈ profile z) : ∃ j ∈ l, 0 < j := by
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hl
    exact ⟨a.1,Multiset.mem_cons_self ..,(valid ha).1⟩
  by_cases hi : l ∈ profile x ∨ l ∈ profile y
  · obtain ⟨j,hj,hp⟩ := hi.elim (hc x) (hc y)
    have he := inverse_coeff hb hp hj x
    rw [h,← inverse_coeff hb hp hj y,coefficient_U,coefficient_U] at he
    exact Nat.cast_injective he
  rw [not_or] at hi
  rw [Multiset.count_eq_zero_of_notMem hi.1,Multiset.count_eq_zero_of_notMem hi.2]

end StanleyRed.Subdivision
