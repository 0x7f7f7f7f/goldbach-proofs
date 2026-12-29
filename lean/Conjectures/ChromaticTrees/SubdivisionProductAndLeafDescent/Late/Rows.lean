import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Late.Bounds

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack.Late
open RTree Polynomial
open scoped Classical

variable {P : Pack} {B : RTree} {s : Bag} {n d : ℕ} {z : Bag × Bag}

theorem rise (b n : ℕ) (hn : 0 < n) : b + b * (n - 1) = b * n := by
  rw [Nat.add_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]

theorem erase_linear (B : RTree) (n : ℕ) (hn : 0 < n) {p q : R[X]}
    (hp : p.natDegree ≤ B.order * (n-1))
    (hq : (B.L * p - B.L ^ n * q).natDegree ≤ B.order * n)
    (h0 : q.coeff 0 = 0) : q = 0 := by
  have he : (B.L * p).natDegree ≤ B.order * n :=
    (bound_mul B.L_degree.le hp).trans_eq (rise _ _ hn)
  have hd := (natDegree_sub_le_iff_right he).mp hq
  have hd' := strip_pow B n (d:=0) (by simpa using hd)
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd'),h0,C_0]

theorem tip_count (hz : z ∈ P.tips) : z.1.card = P.size - 1 := by
  obtain ⟨he,hc⟩ := tip_spec hz
  have h := congrArg Multiset.card he
  rw [Multiset.card_add,hc] at h
  unfold size
  omega

theorem Bounds.tip (h : Bounds B d P.labels) (hz : z ∈ P.tips) : Bounds B d z.1 :=
  h.mono (Multiset.le_iff_exists_add.mpr ⟨z.2,(tip_spec hz).1.symm⟩)

theorem whole_diff (P : Pack) (B : RTree) :
    P.whole id - P.whole (fun _ => B) = diff B P.labels := by
  rw [whole,whole,body_const,diff]

theorem leaves_diff (P : Pack) (B : RTree) :
    P.leaves id - P.leaves (fun _ => B) = over P.tips (fun z => diff B z.1) := by
  rw [leaves,leaves,← over_sub]
  exact over_congr (fun i _ => by rw [diff,body_const])

theorem Bounds.all_linear (h : Bounds B d P.labels) (hd : d+d ≤ B.order)
    (hg : (P.whole id - P.whole (fun _ => B)).natDegree ≤ B.order * (P.size-1)) :
    totalDelta B P.labels = 0 := by
  rw [whole_diff] at hg
  exact erase_linear B P.size P.size_pos hg (h.second_bound hd) (totalDelta_constant ..)

theorem Bounds.tip_linear (h : Bounds B d P.labels) (hd : d+d ≤ B.order) (hN : 3 ≤ P.size)
    (hl : (P.leaves id - P.leaves (fun _ => B)).natDegree ≤ B.order * (P.size-2)) :
    over P.tips (fun z => totalDelta B z.1) = 0 := by
  rw [leaves_diff] at hl
  apply erase_linear B (P.size-1) (by omega) hl
  · rw [← over_mul,← over_mul,← over_sub]
    apply bound_over
    intro z hz
    rw [← tip_count hz]
    exact (h.tip hz).second_bound hd
  rw [over_coeff]
  exact over_zero (fun z _ => totalDelta_constant ..)

theorem omitted (hz : z ∈ P.tips) (h : totalDelta B P.labels = 0) :
    body id z.2 - body (fun _ => B) z.2 = 0 - totalDelta B z.1 := by
  have e : totalDelta B z.1 + totalDelta B z.2 = 0 := by
    rw [← totalDelta_add, (tip_spec hz).1,h]
  have h₂ : body id z.2 - body (fun _ => B) z.2 = totalDelta B z.2 := by
    obtain ⟨A,he⟩ := Multiset.card_eq_one.mp (tip_spec hz).2
    rw [he]
    simp [totalDelta,over,delta]
  rw [h₂,← e,add_sub_cancel_left]

theorem closed_omitted (h : totalDelta B P.labels = 0)
    (ht : over P.tips (fun z => totalDelta B z.1) = 0) :
    over P.tips (fun z => C (closeP (body id z.2)) -
      C (closeP (body (fun _ => B) z.2))) = 0 := by
  calc
    _ = over P.tips (fun z => C (closeP (0 - totalDelta B z.1))) := by
      apply over_congr
      intro z hz
      rw [← map_sub,← map_sub,omitted hz h]
    _ = C (closeP (over P.tips (fun z => 0 - totalDelta B z.1))) := by
      rw [over_hom closeP, over_hom C]
    _ = 0 := by
      rw [over_sub,ht,over_zero (f := fun _ => 0) (fun _ _ => rfl),sub_zero,map_zero,C_0]

theorem outer_identity (h : totalDelta B P.labels = 0)
    (ht : over P.tips (fun z => totalDelta B z.1) = 0) :
    P.outer id - P.outer (fun _ => B) = diff B P.labels +
      over P.tips (fun z => C (closeP (body id z.2)) * diff B z.1) := by
  rw [outer,outer,add_sub_add_comm,whole_diff,← over_sub]
  congr 1
  calc
    _ = over P.tips (fun z => C (closeP (body id z.2)) * diff B z.1 +
        (C (closeP (body id z.2)) - C (closeP (body (fun _ => B) z.2))) * B.L ^ (P.size-1)) := by
      apply over_congr
      intro z hz
      rw [diff,body_const B z.1,tip_count hz]
      ring
    _ = _ := by rw [over_add,over_mul',closed_omitted h ht,zero_mul,add_zero]

theorem Bounds.outer_bound (h : Bounds B d P.labels) (hN : 3 ≤ P.size)
    (ha : totalDelta B P.labels = 0)
    (ht : over P.tips (fun z => totalDelta B z.1) = 0)
    (hk : (P.outer id - P.outer (fun _ => B)).natDegree ≤ B.order * (P.size-2)) :
    (diff B P.labels).natDegree ≤ B.order * (P.size-2) + d := by
  rw [outer_identity ha ht] at hk
  have h' := hk.trans (Nat.le_add_right _ d)
  refine (natDegree_add_le_iff_left _ _ ?_).mp h'
  apply bound_over
  intro z hz
  apply (natDegree_C_mul_le _ _).trans
  apply strip B
  have h₁ := (h.tip hz).first_bound
  rw [tip_count hz] at h₁
  rw [← Nat.add_assoc,show P.size - 2 = (P.size - 1) - 1 by omega,
    rise _ _ (by omega)]
  exact h₁

end StanleyRed.Decoration.Pack.Late
