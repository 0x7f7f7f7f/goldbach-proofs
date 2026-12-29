import Conjectures.TriangleLogSaving.Hd04.RFrame
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
noncomputable section
namespace HD04.Grid

/-- Labels at distance less than g from i. -/
def close (T : Finset ℕ) (g : ℝ) (i : ℕ) : Finset ℕ :=
  T.filter fun j => |(i:ℝ) - j| < g

def Full (w : ℕ → ℕ → ℝ) (i j k l : ℕ) : Prop :=
  0 < w i k ∧ 0 < w i l ∧ 0 < w j k ∧ 0 < w j l

variable {T : Finset ℕ} {g N m B : ℝ} {w : ℕ → ℕ → ℝ}

private theorem few (hT : (T.card : ℝ) ≤ N)
    (hc : ∀ i ∈ T, ((close T g i).card : ℝ) ≤ m)
    (hw : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ w i j ∧ w i j ≤ B)
    (hx : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, Full w i j k l →
      |(i:ℝ) - j| < g ∨ |(k:ℝ) - l| < g)
    {k l : ℕ} (hk : k ∈ T) (hl : l ∈ T) :
    (∑ i ∈ T, w i k * w i l) ≤ (if l ∈ close T g k then N else m) * B^2 := by
  let s := T.filter fun i => 0 < w i k ∧ 0 < w i l
  have hs (i) (hi : i ∈ s) := mem_filter.mp hi
  have bound : (s.card:ℝ) ≤ (if l ∈ close T g k then N else m) := by
    split
    · exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hT
    · rename_i ha
      rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
      · rw [he,card_empty,Nat.cast_zero]
        exact le_trans (Nat.cast_nonneg _) (hc k hk)
      have hsub : s ⊆ close T g i := by
        intro j hj
        refine mem_filter.mpr ⟨(hs j hj).1, ?_⟩
        exact (hx i (hs i hi).1 j (hs j hj).1 k hk l hl
          ⟨(hs i hi).2.1,(hs i hi).2.2,(hs j hj).2⟩).resolve_right
          (fun h => ha (mem_filter.mpr ⟨hl,h⟩))
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hc i (hs i hi).1)
  calc
    _ = ∑ i ∈ s, w i k * w i l := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro i hi hn
      have hn' : ¬ (0 < w i k ∧ 0 < w i l) := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      by_cases hp : 0 < w i k
      · rw [le_antisymm (le_of_not_gt (fun h => hn' ⟨hp,h⟩)) (hw i hi l hl).1, mul_zero]
      · rw [le_antisymm (le_of_not_gt hp) (hw i hi k hk).1, zero_mul]
    _ ≤ ∑ _i ∈ s, B^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul (hw i (hs i hi).1 k hk).2 (hw i (hs i hi).1 l hl).2
        (hs i hi).2.2.le ((hs i hi).2.1.le.trans (hw i (hs i hi).1 k hk).2)
    _ = (s.card:ℝ)*B^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (sq_nonneg _)

theorem bound (hT : (T.card : ℝ) ≤ N)
    (hc : ∀ i ∈ T, ((close T g i).card : ℝ) ≤ m)
    (hn : 0 ≤ N) (hm : 0 ≤ m) (hb : 0 ≤ B)
    (hw : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ w i j ∧ w i j ≤ B)
    (hx : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, Full w i j k l →
      |(i:ℝ) - j| < g ∨ |(k:ℝ) - l| < g)
    {a : ℝ} (ha : 0 ≤ a) (hma : 2 * m ≤ a^2 * N) :
    (∑ i ∈ T, ∑ k ∈ T, w i k) ≤ a * N^2 * B := by
  have inner (k : ℕ) (hk : k ∈ T) :
      (∑ l ∈ T, ∑ i ∈ T, w i k * w i l) ≤ (m * N + N * m) * B^2 := by
    calc
      _ ≤ ∑ l ∈ T, ((if l ∈ close T g k then N else 0) + m) * B^2 := by
        refine sum_le_sum fun l hl => (few hT hc hw hx hk hl).trans ?_
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        split <;> simp [hm]
      _ = (((close T g k).card:ℝ) * N + T.card * m) * B^2 := by
        rw [← sum_mul,sum_add_distrib, ← sum_filter,
          filter_mem_eq_inter, inter_eq_right.mpr (show close T g k ⊆ T from filter_subset _ _),sum_const,sum_const,
          nsmul_eq_mul,nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact hc k hk
  have hs : (∑ i ∈ T, (∑ k ∈ T, w i k)^2) ≤ N * ((m*N + N*m) * B^2) := by
    calc
      _ = ∑ k ∈ T, ∑ l ∈ T, ∑ i ∈ T, w i k * w i l := by
        simp_rw [sq, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_comm
      _ ≤ ∑ _k ∈ T, (m*N + N*m) * B^2 := sum_le_sum inner
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun i => ∑ j ∈ T, w i j)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := cs
    _ ≤ N * (N * ((m*N + N*m) * B^2)) :=
      mul_le_mul hT hs (sum_nonneg (fun _ _ => sq_nonneg _)) hn
    _ = 2*m * (N^3 * B^2) := by ring
    _ ≤ a^2 * N * (N^3 * B^2) := mul_le_mul_of_nonneg_right hma (by positivity)
    _ = _ := by ring

end HD04.Grid
