import Conjectures.TriangleLogSaving.Hd04.RApply

open Finset
noncomputable section
namespace HD04.Grid

variable {ι κ : Type} [DecidableEq κ]

/-- A weighted packing bound. The capacities can depend on the whole profile. -/
theorem collect {S : Finset ι} {r c : ι → ℕ} {f : ι → κ}
    {T : Finset ℕ} {F : Finset κ} {g N m a : ℝ} {B : κ → ℝ}
    (ht : (T.card:ℝ) ≤ N) (hc : ∀ i ∈ T, ((close T g i).card:ℝ) ≤ m)
    (hn : 0 ≤ N) (hm : 0 ≤ m) (ha : 0 ≤ a) (hma : 2*m ≤ a^2*N)
    (hr : ∀ x ∈ S, r x ∈ T ∧ c x ∈ T)
    (hf : ∀ x ∈ S, f x ∈ F) (hb : ∀ u ∈ F, 0 ≤ B u)
    (hw : ∀ u ∈ F, ∀ i ∈ T, ∀ j ∈ T,
      ((part (S.filter fun x => f x = u) r c i j).card:ℝ) ≤ B u) :
    ∃ Q : Finset (Rect ι), (∀ q ∈ Q, q.In S ∧ Pattern r c g q ∧ Same f q) ∧
      Rect.Sep Q ∧ (S.card:ℝ) ≤ a * N^2 * (∑ u ∈ F, B u) + 4 * Q.card := by
  classical
  obtain ⟨Q,R,hQ,hsep,hr',hnone,hs⟩ := Rect.pack (fun q => Pattern r c g q ∧ Same f q) S
  refine ⟨Q,hQ,hsep,?_⟩
  have hrem (u) (hu : u ∈ F) :
      ((R.filter fun x => f x = u).card:ℝ) ≤ a * N^2 * B u := by
    refine unfilled ht hc hn hm ha hma
      (fun x h => hr x (hr' (mem_filter.mp h).1)) (hb u hu) ?_ ?_
    · intro i hi j hj
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hw u hu i hi j hj)
      exact filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _ hr'))
    · intro q hq hpa
      have h₀ := (mem_filter.mp hq.1).2
      refine hnone q (hq.mono (filter_subset _ _)) ⟨hpa, ?_⟩
      exact ⟨(mem_filter.mp hq.2.1).2.trans h₀.symm,
        (mem_filter.mp hq.2.2.1).2.trans h₀.symm,
        (mem_filter.mp hq.2.2.2).2.trans h₀.symm⟩
  have hrest : (R.card:ℝ) ≤ a * N^2 * (∑ u ∈ F, B u) := by
    rw [card_fibres (T := F) (r := f) (fun x h => hf x (hr' h)), mul_sum]
    exact sum_le_sum hrem
  exact le_trans (by exact_mod_cast hs : (S.card:ℝ) ≤ (R.card:ℝ) + 4 * Q.card)
    (add_le_add_left hrest _)

end HD04.Grid
