import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

namespace PrefixH
open Finset

private theorem first_card {N : ℕ} (j : Fin (N+1)) :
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

private theorem first_max {N : ℕ} (y : Fin N → ℝ) (e : Equiv.Perm (Fin N))
    (he : Antitone fun i => y (e i)) (j : Fin (N+1)) (I : Idx j) :
    ∑ i ∈ I.val, y i ≤ ∑ i : Fin N, if i.val < j.val then y (e i) else 0 := by
  let T := univ.filter fun i : Fin N => i.val < j.val
  have hc : I.val.card = T.card := I.property.trans (first_card j).symm
  rw [← sum_filter]
  change _ ≤ ∑ i ∈ T, y (e i)
  by_cases ht : T.Nonempty
  · obtain ⟨k, hk, hmin⟩ := exists_min_image T (fun i => y (e i)) ht
    let r := y (e k)
    have hcalc : ∑ i ∈ I.val, (y i - r) ≤ ∑ i ∈ T, (y (e i) - r) := by
      calc
        _ ≤ ∑ i ∈ I.val, max 0 (y i - r) := sum_le_sum fun _ _ => le_max_right _ _
        _ ≤ ∑ i, max 0 (y i - r) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _
        _ = ∑ i, max 0 (y (e i) - r) := (Equiv.sum_comp e (fun i => max 0 (y i - r))).symm
        _ = ∑ i ∈ T, (y (e i) - r) := by
          unfold T
          rw [sum_filter]
          refine sum_congr rfl fun i hi => ?_
          split_ifs with h
          · exact max_eq_right (sub_nonneg.mpr (hmin i (mem_filter.mpr ⟨hi, h⟩)))
          · have hkj := (mem_filter.mp hk).2
            exact max_eq_left (sub_nonpos.mpr (he (show k ≤ i by omega)))
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, hc] at hcalc
    exact (sub_le_sub_iff_right _).mp hcalc
  · have hT := not_nonempty_iff_eq_empty.mp ht
    have hI := card_eq_zero.mp (hc.trans (by simp [hT]))
    simp [hI, hT]

private theorem first_eq {N : ℕ} (y : Fin N → ℝ) (e : Equiv.Perm (Fin N))
    (he : Antitone fun i => y (e i)) (j : Fin (N+1)) :
    topSum y j = ∑ i : Fin N, if i.val < j.val then y (e i) else 0 := by
  let T := univ.filter fun i : Fin N => i.val < j.val
  let J : Idx j := ⟨T.map e.toEmbedding, (card_map _).trans (first_card j)⟩
  have hJ : ∑ i ∈ J.val, y i = ∑ i : Fin N, if i.val < j.val then y (e i) else 0 := by
    rw [← sum_filter]
    exact sum_map T e.toEmbedding y
  have hsup : (univ.sup fun I : Idx j => ((∑ i ∈ I.val, y i : ℝ) : WithBot ℝ)) =
      ((∑ i ∈ J.val, y i : ℝ) : WithBot ℝ) := by
    apply le_antisymm
    · refine Finset.sup_le fun I _ => WithBot.coe_le_coe.mpr ?_
      rw [hJ]
      exact first_max y e he j I
    · exact Finset.le_sup (f := fun I : Idx j => ((∑ i ∈ I.val, y i : ℝ) : WithBot ℝ)) (mem_univ J)
  rw [topSum, hsup, WithBot.unbotD_coe, hJ]

theorem sort : ∀ (N d : ℕ) (S : Fin (N+1) → Space d → ℝ) (x : Space d) (y : Fin N → ℝ),
 (∀ j, S j x = topSum y j) →
 Antitone (inc S x) ∧ (∑ i, inc S x i) = ∑ i, y i ∧
 (∀ j : Fin (N+1), S j x=∑ i : Fin N, if i.val<j.val then inc S x i else 0) ∧
 ∃ e : Equiv.Perm (Fin N), ∀ i, inc S x i = y (e i) := by
  intro N d S x y h
  let e := Tuple.sort (fun i => -y i)
  have he : Antitone fun i => y (e i) := by
    intro i k hik
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -y i) hik)
  have hp := fun j => (h j).trans (first_eq y e he j)
  have hi : ∀ i, inc S x i = y (e i) := by
    intro i
    rw [inc, hp, hp, ← sum_sub_distrib]
    calc
      _ = ∑ k : Fin N, if k = i then y (e k) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases hk : k = i
        · simp [hk]
        · have heq : k.val < i.val + 1 ↔ k.val < i.val := by omega
          simp [heq, hk]
      _ = y (e i) := by simp
  rw [funext hi]
  exact ⟨he, Equiv.sum_comp e y, hp, e, fun _ => rfl⟩

end PrefixH
