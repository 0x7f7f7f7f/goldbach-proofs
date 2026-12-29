import Conjectures.TriangleLogSaving.Wp03.Defs

noncomputable section
namespace WTot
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

private lemma bankD_bound (n : ℕ) :
    (∑ i ∈ range (n+1), bankD n i) ≤ 4 * ∑ j ∈ range (n+1), A n j := by
  have step (r : ℕ) :
      (∑ i ∈ range r, bankD n i) + 4 * bankD n r =
      4 * ∑ i ∈ range r, A n (n-i) := by
    induction r with
    | zero => simp [bankD]
    | succ r ih =>
      rw [sum_range_succ, sum_range_succ, bankD.eq_2]
      linarith
  have hh := step (n+1)
  have hr := sum_range_reflect (A n) (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr] at hh
  linarith [bankD_pos n (n+1)]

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

theorem discrete (h : B2) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ d : ℕ → ℕ → ℕ,
      (∀ j ≤ m, Monotone (d j)) →
      (∀ j ≤ m, ∀ k ∈ Finset.Ico (2^m) (2^(m+1)), d j k ≤ 8 * 2^(m-j)) →
      (∑ j ∈ Finset.range (m+1), Y j *
        ∑ k ∈ Finset.Ico (2^m) (2^(m+1)), (E (k + d j k) - E k)^2) ≤
        C * (Y m)^2 * (1+(m:ℝ))^2 := by
  obtain ⟨C,hC,hb⟩ := h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨32768 * C * (Real.log 2)^2, by positivity, ?_⟩
  intro m d hd hh
  have hs : (∑ j ∈ range (m+1), bankD (m+4) (m+4-j)) ≤
      ∑ i ∈ range (m+4+1), bankD (m+4) i := by
    refine subD _ (bankD_pos _) (fun j => m+4-j) ?_ ?_
    · intro x hx y hy
      simp only [mem_coe,mem_range] at hx hy
      dsimp only
      omega
    · simp only [mem_range]
      omega
  refine (sum_le_sum (s := range (m+1)) (fun j hj =>
    fullD m j (Nat.le_of_lt_succ (mem_range.mp hj)) (d j)
      (hd j (Nat.le_of_lt_succ (mem_range.mp hj))) (hh j (Nat.le_of_lt_succ (mem_range.mp hj))))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs.trans ((bankD_bound _).trans
    (mul_le_mul_of_nonneg_left (hb (m+4) (by omega)) (by norm_num)))) (by positivity)).trans ?_
  rw [Real.log_pow, show Y (m+4) = Y m * 16 by norm_num [Y,pow_add]]
  have hp : ((m:ℝ)+4)^2 ≤ 16*(1+(m:ℝ))^2 := by nlinarith [(Nat.cast_nonneg (α := ℝ) m)]
  push_cast
  rw [mul_pow ((m:ℝ)+4)]
  have h1 := mul_le_mul_of_nonneg_right hp (show 0 ≤ 2048 * C * (Y m)^2 * (Real.log 2)^2 by positivity)
  linarith only [h1]

end WTot
