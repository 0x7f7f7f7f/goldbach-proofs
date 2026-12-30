import Mathlib

open Finset Filter

private lemma hc558_take_sum_le :
    ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → ∀ (t : Multiset ℝ),
      t ≤ (l : Multiset ℝ) → ∀ m : ℕ, t.card = m → (l.take m).sum ≤ t.sum
  | [], _, t, ht, m, hm => by
      have : t = 0 := by
        simpa using ht
      subst this
      simp at hm
      simp [hm]
  | x :: xs, hsorted, t, ht, m, hm => by
      have hpair := List.pairwise_cons.mp hsorted
      have hxle : ∀ y ∈ xs, x ≤ y := hpair.1
      have hxs : xs.Pairwise (· ≤ ·) := hpair.2
      have ht' : t ≤ x ::ₘ (xs : Multiset ℝ) := ht
      have herase : t.erase x ≤ (xs : Multiset ℝ) := by
        have h1 := Multiset.erase_le_erase x ht'
        rwa [Multiset.erase_cons_head] at h1
      rcases m with _ | m
      · have : t = 0 := Multiset.card_eq_zero.mp hm
        simp [this]
      · by_cases hxt : x ∈ t
        · have hcard : (t.erase x).card = m := by
            rw [Multiset.card_erase_of_mem hxt, hm]
            simp
          have ih := hc558_take_sum_le xs hxs (t.erase x) herase m hcard
          have hsum : x + (t.erase x).sum = t.sum := by
            have h2 := congrArg Multiset.sum (Multiset.cons_erase hxt)
            rwa [Multiset.sum_cons] at h2
          simp only [List.take_succ_cons, List.sum_cons]
          linarith
        · have ht_xs : t ≤ (xs : Multiset ℝ) := by
            have : t.erase x = t := Multiset.erase_of_notMem hxt
            rwa [this] at herase
          obtain ⟨y, hy⟩ : ∃ y, y ∈ t :=
            Multiset.exists_mem_of_ne_zero (by
              intro h0
              rw [h0] at hm
              simp at hm)
          have hyxs : y ∈ xs := by
            have hy2 : y ∈ (x :: xs : List ℝ) := by
              have := Multiset.mem_of_le ht hy
              simpa using this
            rcases List.mem_cons.mp hy2 with rfl | h
            · exact absurd hy hxt
            · exact h
          have hxy : x ≤ y := hxle y hyxs
          have hcard : (t.erase y).card = m := by
            rw [Multiset.card_erase_of_mem hy, hm]
            simp
          have herase_y : t.erase y ≤ (xs : Multiset ℝ) :=
            le_trans (Multiset.erase_le y t) ht_xs
          have ih := hc558_take_sum_le xs hxs (t.erase y) herase_y m hcard
          have hsum : y + (t.erase y).sum = t.sum := by
            have h2 := congrArg Multiset.sum (Multiset.cons_erase hy)
            rwa [Multiset.sum_cons] at h2
          simp only [List.take_succ_cons, List.sum_cons]
          linarith

private lemma hc558_exists_preimage {ι : Type*} (a : ι → ℝ) :
    ∀ (s : Multiset ι) (t : Multiset ℝ), t ≤ s.map a →
      ∃ u ≤ s, u.map a = t := by
  intro s
  induction s using Multiset.induction with
  | empty =>
      intro t ht
      have : t = 0 := by simpa using ht
      exact ⟨0, le_refl 0, by simp [this]⟩
  | cons x s ih =>
      intro t ht
      rw [Multiset.map_cons] at ht
      have herase : t.erase (a x) ≤ s.map a := by
        have h1 := Multiset.erase_le_erase (a x) ht
        rwa [Multiset.erase_cons_head] at h1
      by_cases hmem : a x ∈ t
      · obtain ⟨u, hu, humap⟩ := ih (t.erase (a x)) herase
        refine ⟨x ::ₘ u, Multiset.cons_le_cons x hu, ?_⟩
        rw [Multiset.map_cons, humap]
        exact Multiset.cons_erase hmem
      · have ht' : t ≤ s.map a := by
          have : t.erase (a x) = t := Multiset.erase_of_notMem hmem
          rwa [this] at herase
        obtain ⟨u, hu, humap⟩ := ih t ht'
        exact ⟨u, le_trans hu (Multiset.le_cons_self s x), humap⟩

private lemma hc558_exists_subset {n : ℕ} (a : Fin n → ℝ) {m : ℕ}
    (hm : m ≤ n) :
    ∃ S : Finset (Fin n), S.card = m ∧
      ∑ i ∈ S, a i =
        ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a)).take m).sum := by
  set L := Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a) with hL
  have hLcoe : (L : Multiset ℝ) = Finset.univ.val.map a := Multiset.sort_eq _ _
  have hLlen : L.length = n := by
    have := congrArg Multiset.card hLcoe
    simpa using this
  have htake_le : ((L.take m : List ℝ) : Multiset ℝ) ≤ Finset.univ.val.map a := by
    rw [← hLcoe]
    exact Multiset.coe_le.mpr (List.take_sublist m L).subperm
  obtain ⟨u, hu_le, hu_map⟩ :=
    hc558_exists_preimage a Finset.univ.val ((L.take m : List ℝ) : Multiset ℝ)
      htake_le
  have hu_nodup : u.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    refine le_trans (Multiset.count_le_of_le a hu_le) ?_
    simp
  refine ⟨⟨u, hu_nodup⟩, ?_, ?_⟩
  · have hcard : u.card = m := by
      have h1 := congrArg Multiset.card hu_map
      have h2 : ((L.take m : List ℝ) : Multiset ℝ).card = m := by
        simp [hLlen, hm]
      rw [Multiset.card_map] at h1
      rw [h2] at h1
      exact h1
    exact hcard
  · show ∑ i ∈ (⟨u, hu_nodup⟩ : Finset (Fin n)), a i = (L.take m).sum
    rw [Finset.sum_eq_multiset_sum]
    show (u.map a).sum = (L.take m).sum
    rw [hu_map, Multiset.sum_coe]

private lemma hc558_prefix_le {n : ℕ} (a b : Fin n → ℝ) {m : ℕ}
    (hm : m ≤ n) :
    ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a)).take m).sum ≤
      ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map b)).take m).sum +
        ∑ i, |a i - b i| := by
  obtain ⟨S, hScard, hSsum⟩ := hc558_exists_subset b hm
  have hsorted : (Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a)).Pairwise
      (· ≤ ·) := Multiset.pairwise_sort _ _
  have hle : S.val.map a ≤
      ((Multiset.sort (· ≤ ·) (s := Finset.univ.val.map a) : List ℝ) :
        Multiset ℝ) := by
    rw [Multiset.sort_eq]
    exact Multiset.map_le_map
      (Finset.val_le_iff.mpr (Finset.subset_univ S))
  have hcard : (S.val.map a).card = m := by
    simp [hScard]
  have h1 := hc558_take_sum_le _ hsorted (S.val.map a) hle m hcard
  rw [Finset.sum_eq_multiset_sum] at hSsum
  have h2 : (S.val.map a).sum ≤ (S.val.map b).sum + ∑ i, |a i - b i| := by
    have h3 : ∀ T : Finset (Fin n),
        ∑ i ∈ T, a i ≤ ∑ i ∈ T, b i + ∑ i ∈ T, |a i - b i| := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert i T hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
          have h := le_abs_self (a i - b i)
          linarith
    have h3 := h3 S
    have h4 : ∑ i ∈ S, |a i - b i| ≤ ∑ i, |a i - b i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => abs_nonneg _)
    have e1 : (S.val.map a).sum = ∑ i ∈ S, a i := by
      rw [Finset.sum_eq_multiset_sum]
    have e2 : (S.val.map b).sum = ∑ i ∈ S, b i := by
      rw [Finset.sum_eq_multiset_sum]
    rw [e1, e2]
    linarith
  linarith

theorem Conjectures.EdgePublic.HcSortedPrefixSumsLipschitz :
    (∀ (n : ℕ) (a b : Fin n → ℝ) (m : ℕ), m ≤ n →
    |((Multiset.sort (· ≤ ·)
        (s := Finset.univ.val.map a)).take m).sum -
      ((Multiset.sort (· ≤ ·)
        (s := Finset.univ.val.map b)).take m).sum| ≤
    ∑ i, |a i - b i|) := by
  intro n a b m hm
  have h1 := hc558_prefix_le a b hm
  have h2 := hc558_prefix_le b a hm
  have h3 : ∑ i, |b i - a i| = ∑ i, |a i - b i| := by
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_sub_comm]
  rw [h3] at h2
  rw [abs_le]
  constructor <;> linarith
