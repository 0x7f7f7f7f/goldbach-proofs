import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem Conjectures.Goldbach.QuotaRepairStability : (by
  classical
  exact ∀ (α : Type) [DecidableEq α] (s t : Finset α) (m : ℕ),
    s ⊆ t → m ≤ t.card →
    let D := (m-s.card)+(s.card-m)
    ∃ u ⊆ t, u.card = m ∧ (u \ s).card + (s \ u).card = D ∧
      ∀ f : α → ℝ, (∀ i, |f i| ≤ 1) → |(∑ i ∈ u, f i)-(∑ i ∈ s, f i)| ≤ D) := by
  intro α _ s t m hst hmt D
  rcases le_total m s.card with hm | hm
  · obtain ⟨u, hus, huc⟩ := Finset.exists_subset_card_eq hm
    have hcard_sdiff : (s \ u).card + u.card = s.card := Finset.card_sdiff_add_card_eq_card hus
    have hu_sdiff : u \ s = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hus
    have hsu_card : (s \ u).card = D := by
      dsimp [D]
      omega
    refine ⟨u, hus.trans hst, huc, ?_, ?_⟩
    · rw [hu_sdiff, Finset.card_empty, zero_add, hsu_card]
    · intro f hf
      have hsum : ∑ i ∈ s \ u, f i + ∑ i ∈ u, f i = ∑ i ∈ s, f i := Finset.sum_sdiff hus
      have hdiff : (∑ i ∈ u, f i) - (∑ i ∈ s, f i) = -(∑ i ∈ s \ u, f i) := by
        rw [sub_eq_iff_eq_add, ← hsum, neg_add_cancel_left]
      rw [hdiff, abs_neg]
      calc
        |∑ i ∈ s \ u, f i| ≤ ∑ i ∈ s \ u, |f i| := Finset.abs_sum_le_sum_abs f (s \ u)
        _ ≤ ∑ _i ∈ s \ u, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hf i)
        _ = ((s \ u).card : ℝ) := by simp
        _ = (D : ℝ) := by rw [hsu_card]
  · have hts : (t \ s).card + s.card = t.card := Finset.card_sdiff_add_card_eq_card hst
    have hle : m - s.card ≤ (t \ s).card := by omega
    obtain ⟨v, hv, hvc⟩ := Finset.exists_subset_card_eq hle
    have hdisj : Disjoint s v := by
      rw [Finset.disjoint_left]
      intro x hxs hxv
      exact (Finset.mem_sdiff.mp (hv hxv)).2 hxs
    let u := s ∪ v
    have hsu : s ⊆ u := Finset.subset_union_left
    have hut : u ⊆ t := Finset.union_subset hst (hv.trans Finset.sdiff_subset)
    have huc : u.card = m := by
      change (s ∪ v).card = m
      rw [Finset.card_union_of_disjoint hdisj, hvc]
      omega
    have hcard_sdiff : (u \ s).card + s.card = u.card := Finset.card_sdiff_add_card_eq_card hsu
    have hs_sdiff : s \ u = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsu
    have hus_card : (u \ s).card = D := by
      dsimp [D]
      omega
    refine ⟨u, hut, huc, ?_, ?_⟩
    · rw [hs_sdiff, Finset.card_empty, add_zero, hus_card]
    · intro f hf
      have hsum : ∑ i ∈ u \ s, f i + ∑ i ∈ s, f i = ∑ i ∈ u, f i := Finset.sum_sdiff hsu
      have hdiff : (∑ i ∈ u, f i) - (∑ i ∈ s, f i) = ∑ i ∈ u \ s, f i := by
        rw [← hsum, add_sub_cancel_right]
      rw [hdiff]
      calc
        |∑ i ∈ u \ s, f i| ≤ ∑ i ∈ u \ s, |f i| := Finset.abs_sum_le_sum_abs f (u \ s)
        _ ≤ ∑ _i ∈ u \ s, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hf i)
        _ = ((u \ s).card : ℝ) := by simp
        _ = (D : ℝ) := by rw [hus_card]
