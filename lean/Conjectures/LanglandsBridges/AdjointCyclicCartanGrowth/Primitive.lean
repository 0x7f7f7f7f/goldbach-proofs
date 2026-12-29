import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical
namespace ACG

variable {A K : Type} [Field K] {n : ℕ} {N : A → A → Prop} {g : List A → K}

theorem sgn_sq (K : Type) [Field K] (n : ℕ) : sgn K n ^ 2 = 1 := by
  rw [sgn, pow_right_comm, neg_one_sq, one_pow]

theorem sgn_pow (K : Type) [Field K] (n : ℕ) : sgn K n ^ n = 1 := by
  rw [sgn, pow_right_comm, ← pow_mul]
  exact (Nat.even_mul_pred_self n).neg_one_pow

theorem sing.rotate {f : List A → K} (hf : sing n f) (w : List A) (i : ℕ) :
    f (w.rotate i) = sgn K n ^ i * f w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ← ih, ← List.rotate_rotate, hf (w.rotate i),
      ← mul_assoc, ← pow_two, sgn_sq, one_mul]

theorem del_cycsum (n : ℕ) (f : List A → K) : cycsum K n (del K n f) := by
  intro w hw
  let F (i : ℕ) := sgn K n ^ i * f (w.rotate i)
  calc
    _ = ∑ i ∈ Finset.range n, (F i - F (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, del, mul_sub, List.rotate_rotate, pow_succ, mul_assoc]
    _ = F 0 - F n := Finset.sum_range_sub' F n
    _ = 0 := by
      have hrot : w.rotate n = w := hw ▸ List.rotate_length w
      simp [F, sgn_pow, hrot]

private def weighted (n : ℕ) (g : List A → K) (w : List A) : K :=
  ∑ i ∈ Finset.range n, ((n : K) - i - 1) * (sgn K n ^ i * g (w.rotate i))

private theorem del_weighted (n : ℕ) (g : List A → K) (w : List A) :
    del K n (weighted n g) w =
      (n : K) * g w - ∑ i ∈ Finset.range n, sgn K n ^ i * g (w.rotate i) := by
  let F (i : ℕ) := sgn K n ^ i * g (w.rotate i)
  let H (i : ℕ) := ((n : K) - i) * F i
  calc
    _ = ∑ i ∈ Finset.range n, (H i - H (i + 1) - F i) := by
      rw [del, weighted, weighted, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [H, F, List.rotate_rotate, Nat.add_comm 1 i, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub']
      simp [H, F]

theorem primitive_exists [CharZero K] (hn : 0 < n) (hc : cycsum K n g) (hdeg : deg n g) :
    ∃ f : List A → K, del K n f = g ∧
      ∀ w, f w ≠ 0 → ∃ i, g (w.rotate i) ≠ 0 := by
  refine ⟨fun w => weighted n g w / (n : K), ?_, ?_⟩
  · funext w
    have hs : ∑ i ∈ Finset.range n, sgn K n ^ i * g (w.rotate i) = 0 := by
      by_cases hw : w.length = n
      · exact hc w hw
      refine Finset.sum_eq_zero fun i _ => ?_
      have hz : g (w.rotate i) = 0 := by
        by_contra h
        exact hw ((List.length_rotate w i).symm.trans (hdeg _ h))
      rw [hz, mul_zero]
    rw [del, ← mul_div_assoc, div_sub_div_same]
    change del K n (weighted n g) w / (n : K) = g w
    rw [del_weighted, hs, sub_zero, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  · intro w hw
    by_contra! hz
    apply hw
    simp [weighted, hz]

private theorem pair_rotate (x y : A) (w : List A) (i : ℕ) (hi : i ≤ w.length) :
    (x :: y :: w).rotate (2 + i) = w.drop i ++ x :: y :: w.take i := by
  have hp : (x :: y :: w).rotate 2 = w ++ [x, y] :=
    List.rotate_append_length_eq [x, y] w
  have hl : i ≤ (w ++ [x, y]).length := by simp; omega
  rw [← List.rotate_rotate, hp, List.rotate_eq_drop_append_take hl,
    List.drop_append_of_le_length hi, List.take_append_of_le_length hi, List.append_assoc]
  rfl

private theorem tail_cancel (ht : tail N g) (x y : A) (w : List A) (hxy : N x y)
    (i : ℕ) (hi : i < w.length) :
    g ((x :: y :: w).rotate (2 + i)) + g ((y :: x :: w).rotate (2 + i)) = 0 := by
  rw [pair_rotate x y w i hi.le, pair_rotate y x w i hi.le]
  cases hd : w.drop i with
  | nil => exact False.elim (hi.not_ge (List.drop_eq_nil_iff.mp hd))
  | cons z l => exact ht z l x y (w.take i) hxy

theorem tail_pair (ht : tail N g) (hc : cycsum K n g) (x y : A) (w : List A)
    (hxy : N x y) (hw : w.length + 2 = n) :
    g (x :: y :: w) + g (y :: x :: w) +
      sgn K n * (g (y :: (w ++ [x])) + g (x :: (w ++ [y]))) = 0 := by
  let F (i : ℕ) := sgn K n ^ i * (g ((x :: y :: w).rotate i) + g ((y :: x :: w).rotate i))
  have hs : ∑ i ∈ Finset.range (2 + w.length), F i = 0 := by
    rw [show 2 + w.length = n by omega]
    simp only [F, mul_add, Finset.sum_add_distrib]
    rw [hc (x :: y :: w) hw, hc (y :: x :: w) hw, add_zero]
  have hz : ∑ i ∈ Finset.range w.length, F (2 + i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [F, tail_cancel ht x y w hxy i (Finset.mem_range.mp hi), mul_zero]
  rw [Finset.sum_range_add, hz, add_zero] at hs
  simpa [F, Finset.sum_range_succ] using hs

end ACG
