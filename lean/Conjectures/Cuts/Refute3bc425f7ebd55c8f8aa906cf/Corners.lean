import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Jumps

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Filter Finset
open scoped Topology Classical
noncomputable section

variable {I : Type} [Fintype I] {R : I → Rect} {T : Set V}

def turn (A : Rect) (f : V → ℤ) (z : V) : ℤ :=
  (f (z - pt A.l A.b) - f (z - pt A.l A.t)) -
  (f (z - pt A.r A.b) - f (z - pt A.r A.t))

lemma corner_sum (s : Finset T) (A : Rect) (x y : ℝ)
    (hs : ∀ p : T, x - p.val 0 ∈ Set.Icc A.l A.r → y - p.val 1 ∈ Set.Icc A.b A.t →
      p ∈ s) :
    (∑ p ∈ s, (mark (p.val 0 = x-A.l) - mark (p.val 0 = x-A.r)) *
      (mark (p.val 1 = y-A.b) - mark (p.val 1 = y-A.t))) =
      turn A (center T) (pt x y) := by
  have sum (a b : ℝ) (ha : a ∈ Set.Icc A.l A.r) (hb : b ∈ Set.Icc A.b A.t) :
      (∑ p ∈ s, mark (p.val 0 = x-a) * mark (p.val 1 = y-b)) =
        center T (pt x y - pt a b) := by
    rw [← pt_sub]
    apply center_sum
    intro p h k
    exact hs p (by rwa [h, sub_sub_cancel]) (by rwa [k, sub_sub_cancel])
  simp only [sub_mul, mul_sub, sum_sub_distrib, turn]
  rw [sum _ _ (Set.left_mem_Icc.mpr A.lr.le) (Set.left_mem_Icc.mpr A.bt.le),
    sum _ _ (Set.left_mem_Icc.mpr A.lr.le) (Set.right_mem_Icc.mpr A.bt.le),
    sum _ _ (Set.right_mem_Icc.mpr A.lr.le) (Set.left_mem_Icc.mpr A.bt.le),
    sum _ _ (Set.right_mem_Icc.mpr A.lr.le) (Set.right_mem_Icc.mpr A.bt.le)]
  abel

lemma corner_diff (s : Finset T) (A : Rect) (x y : ℝ)
    (hs : ∀ p : T, x - p.val 0 ∈ Set.Icc A.l A.r → y - p.val 1 ∈ Set.Icc A.b A.t →
      p ∈ s) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, (∑ p ∈ s, (mark (x-p.val 0 ∈ Set.Ico A.l A.r) -
      mark (x-e-p.val 0 ∈ Set.Ico A.l A.r)) * (mark (y-p.val 1 ∈ Set.Ico A.b A.t) -
      mark (y-e-p.val 1 ∈ Set.Ico A.b A.t))) = turn A (center T) (pt x y) := by
  rw [← corner_sum s A x y hs]
  suffices ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ p ∈ s,
      (mark (x-p.val 0 ∈ Set.Ico A.l A.r) - mark (x-e-p.val 0 ∈ Set.Ico A.l A.r)) *
      (mark (y-p.val 1 ∈ Set.Ico A.b A.t) - mark (y-e-p.val 1 ∈ Set.Ico A.b A.t)) =
      (mark (p.val 0 = x-A.l) - mark (p.val 0 = x-A.r)) *
      (mark (p.val 1 = y-A.b) - mark (p.val 1 = y-A.t)) from
    this.mono (fun _ h => sum_congr rfl h)
  apply (eventually_all_finite s.finite_toSet).mpr
  intro p _
  filter_upwards [jump_shift x (p.val 0) A.lr, jump_shift y (p.val 1) A.bt] with e h k
  rw [h,k]

theorem corner_balance (ht : localSet T) (h : exactCover T R) (z : V) :
    ∑ i, turn (R i) (center T) z = 0 := by
  let x := z 0
  let y := z 1
  obtain ⟨s,hs⟩ := local_range ht R x y
  have hp (a b : ℝ) (ha : |a-x| ≤ 1) (hb : |b-y| ≤ 1) :
      portion R s a b = 1 := by
    apply portion_one h
    rintro ⟨p,i⟩ ⟨hi,hj⟩
    exact hs p i a b ha hb (Set.Ico_subset_Icc_self hi) (Set.Ico_subset_Icc_self hj)
  have hc := eventually_all.mpr (fun i => corner_diff s (R i) x y
    (fun p => hs p i x y (by simp) (by simp)))
  obtain ⟨e,hc',he⟩ := (hc.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hu (a : ℝ) : |a-e-a| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [he.1,he.2]
  calc
    _ = (portion R s x y - portion R s x (y-e)) -
        (portion R s (x-e) y - portion R s (x-e) (y-e)) := by
          conv_lhs => rw [← pt_eta z]
          change (∑ i, turn (R i) (center T) (pt x y)) = _
          simp only [← hc', portion, sub_mul, mul_sub, sum_sub_distrib]
          abel
    _ = 0 := by
      rw [hp _ _ (by simp) (by simp), hp _ _ (by simp) (hu _),
        hp _ _ (hu _) (by simp), hp _ _ (hu _) (hu _)]
      norm_num

end
end TilingPlane
