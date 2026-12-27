import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockTargets

open Finset

namespace P61.Base
noncomputable section

namespace BlockKernel

variable {B : Base} (D : B.BlockKernel)

def firstLong : List Bool → ℕ → ℕ → ℝ → ℝ
  | [], _, _, _ => 0
  | a :: w, 0, j, x => D.term a w x j
  | a :: w, p+1, j, x => D.p a x * firstLong w p j (B.advance a x)

theorem firstLong_append (u : List Bool) (a : Bool) (w : List Bool) (j : ℕ) (x : ℝ) :
    D.firstLong (u ++ a :: w) u.length j x =
      D.path u x * D.term a w (B.after u x) j := by
  induction u generalizing x with
  | nil => simp [firstLong, path, after]
  | cons b u ih =>
    rw [List.cons_append, List.length_cons, firstLong, ih, path, after, mul_assoc]

theorem firstLong_split (u : List Bool) (a : Bool) (v : List Bool) (b : Bool)
    (w : List Bool) (x : ℝ) :
    D.firstLong (u ++ a :: (v ++ b :: w)) u.length v.length x =
      D.path u x * (D.K a (v ++ [b]) (B.after u x) *
        D.F w (B.after (v ++ [b]) (B.advance a (B.after u x)))) := by
  rw [D.firstLong_append, term, List.take_append, List.drop_append]
  have h := Nat.le_succ v.length
  simp [List.take_of_length_le h, List.drop_eq_nil_of_le h]

theorem expansion (w : List Bool) (x : ℝ) :
    D.F w x - D.path w x =
      ∑ p ∈ range w.length, ∑ j ∈ range (w.length - (p+1)), D.firstLong w p j x := by
  induction w generalizing x with
  | nil => simp [F, path]
  | cons a w ih =>
    rw [D.F_cons, path, List.length_cons, sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, firstLong, ← mul_sum, ← ih]
    ring

variable {D} {ω : ℕ → ℝ}

private theorem product_le {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans hy'

theorem Deletes.p_le_one (h : D.Deletes) (c : D.Controlled ω) (a : Bool) (x : ℝ) :
    D.p a x ≤ 1 := by
  rw [← h.prob x]
  exact single_le_sum (fun _ _ => c.prob _ _) (mem_univ a)

theorem Deletes.path_mem (h : D.Deletes) (c : D.Controlled ω) (w : List Bool) (x : ℝ) :
    D.path w x ∈ Set.Icc (0 : ℝ) 1 := by
  induction w generalizing x with
  | nil => simp [path]
  | cons a w ih =>
    rw [path]
    exact ⟨mul_nonneg (c.prob _ _) (ih _).1,
      product_le (h.p_le_one c _ _) (ih _).1 (ih _).2⟩

theorem Deletes.F_le (h : D.Deletes) (c : D.Controlled ω) (w : List Bool) (x : ℝ) :
    D.F w x ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => rw [F]
  | append_singleton w a ih =>
    refine le_trans ?_ ih
    rw [← h.right w x]
    exact single_le_sum (fun _ _ => c.nonneg_F _ _) (mem_univ a)

theorem Controlled.weight_le (c : D.Controlled ω) (n : ℕ) : ω (n+1) ≤ 1 := by
  have hs := c.budget (n+1)
  have hb := single_le_sum (f := fun j => ω (j+1) * 2 ^ (j+1))
    (fun i _ => mul_nonneg (c.nonneg _) (by positivity)) (mem_range.mpr (Nat.lt_succ_self n))
  exact (le_mul_of_one_le_right (c.nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    (hb.trans (hs.trans (by norm_num)))

theorem Deletes.term_le (h : D.Deletes) (c : D.Controlled ω) (a : Bool) (w : List Bool)
    (x : ℝ) (j : ℕ) (hj : j < w.length) : |D.term a w x j| ≤ 1 := by
  have hu : (w.take (j+1)).length = j+1 := List.length_take.trans (min_eq_left hj)
  have hne : w.take (j+1) ≠ [] := by intro he; rw [he, List.length_nil] at hu; omega
  have hk := c.relative a _ hne x
  rw [hu] at hk
  have hp := h.path_mem c (w.take (j+1)) (B.advance a x)
  rw [term, abs_mul, abs_of_nonneg (c.nonneg_F _ _)]
  refine product_le (hk.trans ?_) (c.nonneg_F _ _) (h.F_le c _ _)
  exact product_le (c.weight_le _) (mul_nonneg (c.prob _ _) hp.1)
    (product_le (h.p_le_one c _ _) hp.1 hp.2)

theorem Deletes.firstLong_le (h : D.Deletes) (c : D.Controlled ω) (w : List Bool)
    (p j : ℕ) (x : ℝ) (hj : j < w.length - (p+1)) :
    |D.firstLong w p j x| ≤ 1 := by
  induction w generalizing p x with
  | nil => simp at hj
  | cons a w ih =>
    cases p with
    | zero =>
      rw [firstLong]
      exact h.term_le c a w x j (by simpa using hj)
    | succ p =>
      rw [firstLong, abs_mul, abs_of_nonneg (c.prob _ _)]
      exact product_le (h.p_le_one c _ _) (abs_nonneg _) (ih _ _ (by simpa using hj))

end BlockKernel

theorem F_zero_correction (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ)
    (H : ℕ → ℝ → ℝ) (w : List Bool) (x : ℝ) :
    (B.alternating v p 0).F w x = (B.alternating v p H).path w x := by
  induction w generalizing x with
  | nil => rw [BlockKernel.F, BlockKernel.path]
  | cons a w ih =>
    rw [BlockKernel.F_cons, ih, BlockKernel.path]
    simp [BlockKernel.term, alternating]

end
end P61.Base
