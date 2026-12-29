import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Defs

noncomputable section
namespace Pic
open Finset

private theorem mem_parts_iff {S : Finset ℕ} {g m : ℕ} :
    S ∈ parts g m ↔ (∀ i ∈ S, i % 3 ≠ 0) ∧ S.card = g ∧ (∑ i ∈ S, i) = m := by
  rw [parts, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨h, hc⟩, hs⟩
    exact ⟨fun _ hi => (mem_filter.mp (h hi)).2, hc, hs⟩
  · rintro ⟨h, hc, hs⟩
    refine ⟨⟨?_, hc⟩, hs⟩
    intro i hi
    have he := add_sum_erase S (fun j => j) hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h i hi⟩

private def marked (w : ℕ → ℝ) (g m n : ℕ) :=
  ∑ S ∈ (parts g m).filter (fun S => n ∈ S), ∏ i ∈ S, w i

private def freeW (w : ℕ → ℝ) (g m n : ℕ) :=
  ∑ S ∈ (parts g m).filter (fun S => n ∉ S), ∏ i ∈ S, w i

private theorem mark_eq (w : ℕ → ℝ) (g m n : ℕ) (hn : n ≤ m) :
    marked w (g+1) m n = first w n * freeW w g (m-n) n := by
  unfold marked first freeW
  by_cases h : n % 3 ≠ 0
  · rw [ite_eq_left h, mul_sum]
    refine sum_bij' (fun S _ => S.erase n) (fun S _ => insert n S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hp, hi⟩ := mem_filter.mp hS
      obtain ⟨ha, hc, hs⟩ := mem_parts_iff.mp hp
      have he := add_sum_erase S (fun j => j) hi
      exact mem_filter.mpr ⟨mem_parts_iff.mpr ⟨fun i h' => ha i (mem_of_mem_erase h'),
        by rw [card_erase_of_mem hi, hc, Nat.add_sub_cancel], by omega⟩, notMem_erase _ _⟩
    · intro S hS
      obtain ⟨hp, hi⟩ := mem_filter.mp hS
      obtain ⟨ha, hc, hs⟩ := mem_parts_iff.mp hp
      refine mem_filter.mpr ⟨mem_parts_iff.mpr ⟨?_, by rw [card_insert_of_notMem hi, hc],
        by rw [sum_insert hi, hs]; omega⟩, mem_insert_self _ _⟩
      intro i hi'
      rcases mem_insert.mp hi' with rfl | hi'
      · exact h
      exact ha i hi'
    · exact fun _ hS => insert_erase (mem_filter.mp hS).2
    · exact fun _ hS => erase_insert (mem_filter.mp hS).2
    · exact fun S hS => (mul_prod_erase S w (mem_filter.mp hS).2).symm
  · rw [ite_eq_right h, zero_mul]
    apply sum_eq_zero
    intro S hS
    obtain ⟨hp, hi⟩ := mem_filter.mp hS
    exact (h ((mem_parts_iff.mp hp).1 n hi)).elim

private theorem mark_sum (w : ℕ → ℝ) (g m : ℕ) :
    (∑ n ∈ range (m+1), marked w g m n) = (g:ℝ) * ∑ S ∈ parts g m, ∏ i ∈ S, w i := by
  simp only [marked, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hsub := (mem_powersetCard.mp (mem_filter.mp hS).1).1
  have he : (range (m+1)).filter (fun i => i ∈ S) = S := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2, fun hi => ⟨(mem_filter.mp (hsub hi)).1, hi⟩⟩
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, (mem_parts_iff.mp hS).2.1]

private theorem diff_eq (w : ℕ → ℝ) (g m : ℕ) :
    multW (first w) (sumW w g) m - sumW w (g+1) m =
      (g.factorial:ℝ) * ∑ n ∈ range (m+1), first w n * marked w g (m-n) n := by
  have hh : sumW w (g+1) m = (g.factorial:ℝ) * ∑ n ∈ range (m+1), marked w (g+1) m n := by
    rw [sumW, mark_sum, Nat.factorial_succ, Nat.cast_mul]
    ring
  rw [hh, sub_eq_iff_eq_add, ← mul_add, ← sum_add_distrib, mul_sum, multW]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≤ m := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [mark_eq w g m n hn', ← mul_add]
  have hs : marked w g (m-n) n + freeW w g (m-n) n =
      ∑ S ∈ parts g (m-n), ∏ i ∈ S, w i :=
    sum_filter_add_sum_filter_not _ (fun S => n ∈ S) _
  rw [hs, sumW, mul_left_comm]

theorem peel {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (g m : ℕ) (hg : 1 ≤ g) :
    0 ≤ multW (first w) (sumW w g) m - sumW w (g+1) m ∧
    multW (first w) (sumW w g) m - sumW w (g+1) m ≤
      (g.factorial:ℝ) * ∑ n ∈ (Finset.range (m+1)).filter (fun n => 2*n ≤ m),
        w n ^ 2 * ∑ S ∈ parts (g-1) (m-2*n), ∏ i ∈ S, w i := by

  have hprod : ∀ S : Finset ℕ, 0 ≤ ∏ i ∈ S, w i :=
    fun _ => prod_nonneg fun i _ => hw i
  rw [diff_eq]
  constructor
  · refine mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg ?_ ?_)
    · unfold first
      split
      · exact hw n
      · exact le_rfl
    · exact sum_nonneg fun S _ => hprod S
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_filter]
    refine sum_le_sum fun n _ => ?_
    split
    next h =>
      have he : marked w g (m-n) n = first w n * freeW w (g-1) (m-2*n) n := by
        have hm : n ≤ m-n := by omega
        simpa only [Nat.sub_add_cancel hg, show m-n-n = m-2*n by omega] using
          mark_eq w (g-1) (m-n) n hm
      rw [he, ← mul_assoc, ← sq]
      have hf : first w n ^ 2 ≤ w n ^ 2 := by
        unfold first
        split
        · exact le_rfl
        · simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true]
          exact sq_nonneg _
      apply mul_le_mul hf _ (sum_nonneg fun S _ => hprod S) (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => hprod S
    next h =>
      have hz : marked w g (m-n) n = 0 := by
        apply sum_eq_zero
        intro S hS
        obtain ⟨hp, hi⟩ := mem_filter.mp hS
        have hs := (mem_parts_iff.mp hp).2.2
        have he := add_sum_erase S (fun j => j) hi
        omega
      rw [hz, mul_zero]

end Pic
