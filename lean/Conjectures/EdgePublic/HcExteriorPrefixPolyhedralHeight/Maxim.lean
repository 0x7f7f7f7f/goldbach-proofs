import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

namespace PrefixH
open Finset

private theorem threshold_index {N : ℕ} (u : Fin N → ℝ) (hu : Antitone u) (r : ℝ) :
    ∃ j : Fin (N+1), (∀ i : Fin N, i.val < j.val → r ≤ u i) ∧
      (∀ i : Fin N, j.val ≤ i.val → u i ≤ r) := by
  let T := univ.filter fun i => u i ≤ r
  by_cases ht : T.Nonempty
  · let k := T.min' ht
    refine ⟨k.castSucc, ?_, ?_⟩
    · intro i hi
      exact le_of_not_gt fun h =>
        (not_le_of_gt (show i < k from hi)) (T.min'_le i (mem_filter.mpr ⟨mem_univ _, h.le⟩))
    · intro i hi
      exact (hu (show k ≤ i from hi)).trans (mem_filter.mp (T.min'_mem ht)).2
  · refine ⟨Fin.last N, fun i _ => le_of_not_gt fun h =>
      ht ⟨i, mem_filter.mpr ⟨mem_univ _, h.le⟩⟩, ?_⟩
    intro i hi
    exact False.elim (i.isLt.not_ge hi)

private theorem threshold_card {N : ℕ} (j : Fin (N+1)) :
    (univ.filter fun i : Fin N => i.val < j.val).card = j.val := by
  by_cases hj : j.val < N
  · let k : Fin N := ⟨j.val, hj⟩
    have he : (univ.filter fun i : Fin N => i.val < j.val) = Iio k := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      rfl
    rw [he, Fin.card_Iio]
  · have h : j.val = N := by omega
    simp [h]

theorem maxim : ∀ (N d : ℕ) (S : Fin (N+1) → Space d → ℝ), (∀ x, Antitone (inc S x) ∧ ∑ i, inc S x i=0 ∧
      ∀ j : Fin (N+1), S j x=∑ i : Fin N, if i.val<j.val then inc S x i else 0) →
 ∀ (x : Space d) (r : ℝ),
 (hinge S r x = ∑ i, max 0 (inc S x i-r)) ∧
 ∀ i : Fin N, inc S x i = r →
   hinge S r x = S i.castSucc x - (i.val:ℝ)*r ∧
   hinge S r x = S i.succ x - (i.succ.val:ℝ)*r := by
  intro N d S hS x r
  obtain ⟨hu, _, hp⟩ := hS x
  have hsub (j : Fin (N+1)) : S j x - (j.val:ℝ)*r =
      ∑ i : Fin N, if i.val < j.val then inc S x i - r else 0 := by
    rw [hp, ← sum_filter, ← sum_filter, sum_sub_distrib, sum_const, threshold_card, nsmul_eq_mul]
  have heq (j : Fin (N+1)) (hl : ∀ i : Fin N, i.val < j.val → r ≤ inc S x i)
      (hr : ∀ i : Fin N, j.val ≤ i.val → inc S x i ≤ r) :
      S j x - (j.val:ℝ)*r = ∑ i, max 0 (inc S x i - r) := by
    rw [hsub]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact (max_eq_right (sub_nonneg.mpr (hl i hi))).symm
    · exact (max_eq_left (sub_nonpos.mpr (hr i (le_of_not_gt hi)))).symm
  have hmax : hinge S r x = ∑ i, max 0 (inc S x i - r) := by
    unfold hinge
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ => ?_
      rw [hsub]
      refine sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
    · obtain ⟨j, hl, hr⟩ := threshold_index (inc S x) hu r
      rw [← heq j hl hr]
      exact Finset.le_sup' (fun k : Fin (N+1) => S k x - (k.val:ℝ)*r) (mem_univ j)
  refine ⟨hmax, ?_⟩
  intro i hi
  rw [hmax]
  constructor
  · exact (heq i.castSucc (fun k hk => hi ▸ hu (show k ≤ i by rw [Fin.val_castSucc] at hk; omega))
      (fun k hk => hi ▸ hu (show i ≤ k by rw [Fin.val_castSucc] at hk; omega))).symm
  · exact (heq i.succ (fun k hk => hi ▸ hu (show k ≤ i by rw [Fin.val_succ] at hk; omega))
      (fun k hk => hi ▸ hu (show i ≤ k by rw [Fin.val_succ] at hk; omega))).symm

end PrefixH
