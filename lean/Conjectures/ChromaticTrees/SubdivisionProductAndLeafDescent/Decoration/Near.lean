import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Windows

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Arithmetic of equal high windows. The parameter c counts rule vertices. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open MvPolynomial (pderiv)

structure Near (b c : ℕ) (f g : R[X]) : Prop where
  left : f.natDegree ≤ b*c
  right : g.natDegree ≤ b*c
  diff : (f-g).natDegree + b ≤ b*c

namespace Near
variable {b c d : ℕ} {f g u v : R[X]}

theorem estimate (h : Near b c f g) :
    (f-g).natDegree ≤ b*(c-1) := by
  have := h.diff
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem of_window (hc : 2 ≤ c) (hf : f.natDegree ≤ b*c) (hg : g.natDegree ≤ b*c)
    (h : ∀ i, Window b c i → f.coeff i = g.coeff i) : Near b c f g := by
  have hc' : 1 ≤ c-1 := by omega
  have he : b ≤ b*(c-1) := by simpa using Nat.mul_le_mul_left b hc'
  have hd : (f-g).natDegree ≤ b*(c-1) := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hw : Window b c i :=
      ⟨he.trans hi.le,fun a ha => lt_of_le_of_lt (Nat.mul_le_mul_left b (by omega)) hi⟩
    rw [coeff_sub, h i hw, sub_self]
  exact ⟨hf,hg,by rw [Nat.mul_sub,Nat.mul_one] at hd he; omega⟩

theorem self (hc : 0 < c) (hf : f.natDegree ≤ b*c) : Near b c f f :=
  ⟨hf,hf,by simpa using Nat.mul_le_mul_left b hc⟩

theorem add (h : Near b c f g) (h' : Near b c u v) : Near b c (f+u) (g+v) := by
  refine ⟨(natDegree_add_le ..).trans (max_le h.left h'.left),
    (natDegree_add_le ..).trans (max_le h.right h'.right),?_⟩
  rw [add_sub_add_comm]
  have := natDegree_add_le (f-g) (u-v)
  have a := h.diff
  have b' := h'.diff
  omega

theorem sub (h : Near b c f g) (h' : Near b c u v) : Near b c (f-u) (g-v) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.left h'.left),
    (natDegree_sub_le ..).trans (max_le h.right h'.right),?_⟩
  rw [sub_sub_sub_comm]
  have := natDegree_sub_le (f-g) (u-v)
  have a := h.diff
  have b' := h'.diff
  omega

theorem nsmul (h : Near b c f g) (n : ℕ) : Near b c (n • f) (n • g) := by
  refine ⟨(natDegree_smul_le ..).trans h.left,(natDegree_smul_le ..).trans h.right,?_⟩
  rw [← nsmul_sub]
  exact (Nat.add_le_add_right (natDegree_smul_le ..) _).trans h.diff

theorem mul (h : Near b c f g) (h' : Near b d u v) : Near b (c+d) (f*u) (g*v) := by
  constructor
  · rw [Nat.mul_add]
    exact natDegree_mul_le.trans (Nat.add_le_add h.left h'.left)
  · rw [Nat.mul_add]
    exact natDegree_mul_le.trans (Nat.add_le_add h.right h'.right)
  rw [show f*u-g*v = (f-g)*u + g*(u-v) by ring, Nat.mul_add]
  have a := natDegree_add_le ((f-g)*u) (g*(u-v))
  have l := natDegree_mul_le (p:=f-g) (q:=u)
  have r := natDegree_mul_le (p:=g) (q:=u-v)
  have h₁ := h.diff
  have h₂ := h'.diff
  have h₃ := h.right
  have h₄ := h'.left
  omega

end Near

theorem degree_over {ι : Type} {s : Multiset ι} {f : ι → R[X]} {n : ℕ}
    (h : ∀ i ∈ s, (f i).natDegree ≤ n) : (over s f).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [over_coeff]
  exact over_zero fun i hi => coeff_eq_zero_of_natDegree_lt ((h i hi).trans_lt hj)

namespace Pack

/-- All assumptions still in play after the tiling and projection steps. -/
structure Comparison (P : Pack) (B : RTree) : Prop where
  sizes : P.Good B.order
  equal : (P.realize id).U = (P.realize (fun _ => B)).U

variable {P : Pack} {B : RTree} {ρ : RTree → RTree} {b : ℕ}

theorem fill_tip (hf : Fit ρ b P.labels) {z : Bag × Bag} (hz : z ∈ P.tips) :
    (body ρ z.1).natDegree = b * (P.size-1) := by
  obtain ⟨he,hc⟩ := tip_spec hz
  have h : z.1.card + z.2.card = P.size := by rw [← Multiset.card_add,he,size]
  rw [← he] at hf
  rw [hf.left.degree,show z.1.card = P.size-1 by omega]

theorem leaves_bound (hf : Fit ρ b P.labels) :
    (P.leaves ρ).natDegree ≤ b * (P.size-1) :=
  degree_over fun _ hz => (fill_tip hf hz).le

theorem double_bound (hf : Fit ρ b P.labels) :
    (P.double ρ).natDegree ≤ b * (P.size-2) := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · apply degree_over
    intro s hs
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hs
    obtain ⟨hz,_,he⟩ := Multiset.mem_filter.mp hz
    have h := mass hz
    exact (split_fit hf hz).1.degree.trans_le (Nat.mul_le_mul_left b (by omega))
  apply degree_over
  intro s hs
  obtain ⟨t,ht,hc⟩ := side_spec hs
  have he := side_size hs
  rw [← ht] at hf
  rw [hf.left.degree]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Comparison.fit (h : P.Comparison B) : Fit id B.order P.labels := h.sizes

theorem Comparison.whole_near (h : P.Comparison B) (hn : 2 ≤ P.size) :
    Near B.order P.size (P.whole id) (P.whole (fun _ => B)) := by
  refine Near.of_window hn h.fit.degree.le (Fit.ref B P.labels).degree.le fun i hi => ?_
  rw [← top_row h.fit hi, ← top_row (Fit.ref B _) hi, h.equal]

theorem Comparison.leaves_near (h : P.Comparison B) (hn : 3 ≤ P.size) :
    Near B.order (P.size-1) (P.leaves id) (P.leaves (fun _ => B)) := by
  refine Near.of_window (by omega) (leaves_bound h.fit)
    (leaves_bound (Fit.ref B _)) fun i hi => ?_
  rw [← leaf_row h.fit B.order_pos hi, ← leaf_row (Fit.ref B _) B.order_pos hi, h.equal]

theorem Comparison.outer_small (h : P.Comparison B) (hn : 3 ≤ P.size) :
    (P.outer id - P.outer (fun _ => B)).natDegree ≤ B.order * (P.size-2) := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have hle : B.order ≤ B.order * (P.size-2) := by
    simpa using Nat.mul_le_mul_left B.order (show 1 ≤ P.size-2 by omega)
  have w : Window B.order (P.size-1) i :=
    ⟨hle.trans hi.le, fun j hj => (Nat.mul_le_mul_left B.order (show j ≤ P.size-2
      by omega)).trans_lt hi⟩
  rw [coeff_sub, ← outer_row h.fit w, ← outer_row (Fit.ref B _) w, h.equal, sub_self]

theorem Comparison.double_near (h : P.Comparison B) (hn : 4 ≤ P.size) :
    Near B.order (P.size-2) (P.double id) (P.double (fun _ => B)) := by
  refine Near.of_window (by omega) (double_bound h.fit)
    (double_bound (Fit.ref B _)) fun i hi => ?_
  apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
  rw [← double_row h.fit B.order_pos (by omega) hi,
    ← double_row (Fit.ref B _) B.order_pos (by omega) hi, h.equal]

end Pack
end StanleyRed.Decoration
