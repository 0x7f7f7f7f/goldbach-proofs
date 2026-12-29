import Conjectures.TriangleLogSaving.Wp02.Step
/- Dyadic truncations, energy recurrence and band decomposition adapted from
WP03 Discrete and Bands by allezgavin. -/
noncomputable section
namespace WLo
open Finset

private def truncD (i x : ℕ) := x / 2^i * 2^i

private lemma truncD_step (i x : ℕ) :
    truncD i x = truncD (i+1) x ∨ truncD i x = truncD (i+1) x + 2^i := by
  unfold truncD
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h : x / 2^i = x / 2^i / 2 * 2 ∨ x / 2^i = x / 2^i / 2 * 2 + 1 := by omega
  rcases h with h|h
  · left
    conv => lhs; rw [h]
    ring
  · right
    conv => lhs; rw [h]
    ring

private lemma incD (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    E b - E a = ∑ t ∈ Ioc a b, z t := by
  have he : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext t
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 a) (Ioc a b) := by
    rw [disjoint_left]
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold E
  rw [he, sum_union hd]
  ring

private lemma subD {s t : Finset ℕ} (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (f : ℕ → ℕ) (hf : Set.InjOn f s) (hft : ∀ k ∈ s, f k ∈ t) :
    ∑ k ∈ s, g (f k) ≤ ∑ k ∈ t, g k := by
  rw [← sum_image hf]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hft) (fun k _ _ => hg k)

private lemma pieceD (m i : ℕ) (hi : i ≤ m+4) (d : ℕ → ℕ) (hd : Monotone d)
    (hb : ∀ k ∈ Ico (2^m) (2^(m+1)), d k ≤ 8 * 2^m) :
    (∑ k ∈ Ico (2^m) (2^(m+1)),
      (E (k + truncD i (d k)) - E (k + truncD (i+1) (d k)))^2) ≤
      Y (m+4) * Y i * A (m+4) (m+4-i) := by
  let f (k : ℕ) := k + truncD i (d k)
  have hf : StrictMono f := by
    intro a b hab
    exact Nat.add_lt_add_of_lt_of_le hab
      (Nat.mul_le_mul_right _ (Nat.div_le_div_right (hd hab.le)))
  have ht : ∀ k ∈ Ico (2^m) (2^(m+1)), f k ∈ Ico 1 (2^(m+4)) := by
    intro k hk
    have h := (Nat.div_mul_le_self (d k) (2^i)).trans (hb k hk)
    obtain ⟨h1,h2⟩ := mem_Ico.mp hk
    rw [pow_succ] at h2
    have hp : 0 < (2:ℕ)^m := by positivity
    rw [mem_Ico, pow_add]
    unfold f truncD
    norm_num
    omega
  let g (x : ℕ) := (∑ n ∈ Ioc (x-2^i) x, z n)^2
  calc
    _ ≤ ∑ k ∈ Ico (2^m) (2^(m+1)), g (f k) := by
      refine sum_le_sum fun k hk => ?_
      rcases truncD_step i (d k) with he|he
      · rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · have h1 := (mem_Ico.mp hk).1
        have hp : 0 < (2:ℕ)^m := by positivity
        unfold g f
        rw [he, ← Nat.add_assoc, Nat.add_sub_cancel, incD _ _ (by omega) (Nat.le_add_right _ _)]
    _ ≤ ∑ x ∈ Ico 1 (2^(m+4)), g x := subD g (fun _ => sq_nonneg _) f hf.injective.injOn ht
    _ = _ := by
      unfold A
      dsimp only
      rw [show m+4-(m+4-i) = i by omega]
      push_cast
      unfold Y g
      rw [mul_div_cancel₀ _ (by positivity)]

private def bankD (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => 3/4 * bankD n i + A n (n-i)

private lemma posD (n i : ℕ) : 0 ≤ A n i := by
  unfold A
  dsimp only
  positivity

private lemma bankD_pos (n i : ℕ) : 0 ≤ bankD n i := by
  induction i with
  | zero => simp [bankD]
  | succ i ih =>
    rw [bankD]
    exact add_nonneg (by positivity) (posD _ _)

private lemma energyD (m : ℕ) (d : ℕ → ℕ) (hd : Monotone d)
    (hb : ∀ k ∈ Ico (2^m) (2^(m+1)), d k ≤ 8 * 2^m) (i : ℕ) (hi : i ≤ m+4) :
    (∑ k ∈ Ico (2^m) (2^(m+1)),
      (E (k + d k) - E (k + truncD i (d k)))^2) ≤
      2 * Y (m+4) * Y i * bankD (m+4) i := by
  induction i with
  | zero => simp [truncD, bankD]
  | succ i ih =>
    have hq (a b c : ℝ) : (a-c)^2 ≤ 3/2 * (a-b)^2 + 3 * (b-c)^2 := by
      nlinarith [sq_nonneg (a-b-2*(b-c))]
    refine (sum_le_sum (s := Ico (2^m) (2^(m+1)))
      (fun k _ => hq (E (k + d k)) (E (k + truncD i (d k)))
        (E (k + truncD (i+1) (d k))))).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
      (mul_le_mul_of_nonneg_left (pieceD m i (by omega) d hd hb) (by norm_num))).trans ?_
    rw [bankD.eq_2, show Y (i+1) = Y i * 2 by simp [Y,pow_succ]]
    linarith only [mul_nonneg (show 0 ≤ Y (m+4) * Y i by unfold Y; positivity) (posD (m+4) (m+4-i))]

private lemma fullD (m j : ℕ) (hj : j ≤ m) (d : ℕ → ℕ) (hd : Monotone d)
    (hb : ∀ k ∈ Ico (2^m) (2^(m+1)), d k ≤ 8 * 2^(m-j)) :
    Y j * (∑ k ∈ Ico (2^m) (2^(m+1)), (E (k + d k) - E k)^2) ≤
    2 * Y (m+4)^2 * bankD (m+4) (m+4-j) := by
  let i := m+4-j
  have hh : ∀ k ∈ Ico (2^m) (2^(m+1)), d k ≤ 8 * 2^m := fun k hk =>
    (hb k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hz (k : ℕ) (hk : k ∈ Ico (2^m) (2^(m+1))) : truncD i (d k) = 0 := by
    have ht : d k < 2^i := by
      rw [show i = 4+(m-j) by unfold i; omega, pow_add]
      have hp : 0 < (2:ℕ)^(m-j) := by positivity
      have := hb k hk
      norm_num
      omega
    simp [truncD, Nat.div_eq_of_lt ht]
  have he := energyD m d hd hh i (by unfold i; omega)
  have heq : Y j * Y i = Y (m+4) := by
    unfold Y
    rw [← pow_add, show j+i = m+4 by unfold i; omega]
  calc
    _ = Y j * (∑ k ∈ Ico (2^m) (2^(m+1)),
      (E (k + d k) - E (k + truncD i (d k)))^2) := by
        congr 1
        exact sum_congr rfl fun k hk => by rw [hz k hk,add_zero]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left he (by unfold Y; positivity : 0 ≤ Y j)).trans ?_
      change _ ≤ 2 * Y (m+4)^2 * bankD (m+4) i
      apply le_of_eq
      linear_combination 2 * Y (m+4) * bankD (m+4) i * heq

private lemma bandEq (j m : ℕ) :
    band j m = Y m + ∑ r ∈ range 4, ∑ k ∈ Ico (2^m) (2^(m+1)), jump r j k := by
  unfold band flux
  rw [sum_add_distrib, sum_comm (s := Ico (2^m) (2^(m+1))) (t := range 4)]
  have hc : (2:ℕ)^(m+1) - 2^m = 2^m := by rw [pow_succ]; omega
  simp [sum_const,Nat.card_Ico,hc,Y]

private lemma bankD_expand (n i : ℕ) (hi : i ≤ n) :
    bankD n i = ∑ l ∈ range i, (3/4:ℝ)^l * A n (n-i+l+1) := by
  induction i with
  | zero => simp [bankD]
  | succ i ih =>
    rw [bankD.eq_2, ih (by omega), mul_sum, sum_range_succ']
    congr 1
    · refine sum_congr rfl fun l _ => ?_
      rw [show n-(i+1)+(l+1)+1 = n-i+l+1 by omega, pow_succ']
      ring
    · rw [show n-(i+1)+0+1 = n-i by omega, pow_zero, one_mul]

private lemma atMin (m j i : ℕ) (hi : i ≤ m) (hij : i ≤ j) :
    Y i * band j m ≤ 2048 * Y m ^ 2 * (1 + bankD (m+4) (m+4-i)) := by
  have hr (r : ℕ) (hr : r ∈ range 4) :
      Y i * (∑ k ∈ Ico (2^m) (2^(m+1)), jump r j k) ≤
        2 * Y (m+4)^2 * bankD (m+4) (m+4-i) :=
    fullD m i hi (delta r j) (delta_mono r j)
      (fun _ hk => delta_bound (mem_range.mp hr) hi hij hk)
  have hp : Y i * Y m ≤ Y m ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (ypos m).le
  rw [bandEq, mul_add, mul_sum]
  refine (add_le_add hp (sum_le_sum hr)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, show Y (m+4) = Y m * 16 by norm_num [Y,pow_add]]
  push_cast
  linarith only [sq_nonneg (Y m)]

theorem bandBound :
    ∃ C : ℝ, 0 < C ∧ ∀ m j : ℕ,
      Y j * band j m ≤ C * Y m ^ 2 * Y (j-m) *
        (1 + ∑ l ∈ Finset.range (m+4-min j m), (3/4:ℝ)^l * A (m+4) (min j m + l + 1)) := by

  refine ⟨2048, by norm_num, ?_⟩
  intro m j
  have h := atMin m j (min j m) (min_le_right _ _) (min_le_left _ _)
  rw [bankD_expand _ _ (Nat.sub_le _ _),
    show m+4-(m+4-min j m) = min j m by omega] at h
  have heq : Y j = Y (j-m) * Y (min j m) := by
    unfold Y
    rw [← pow_add, show j-m+min j m = j by omega]
  calc
    _ = Y (j-m) * (Y (min j m) * band j m) := by rw [heq, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (ypos (j-m)).le).trans_eq (by ring)

end WLo
