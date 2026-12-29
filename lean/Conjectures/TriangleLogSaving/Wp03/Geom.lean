import Conjectures.TriangleLogSaving.Wp03.Defs

noncomputable section
namespace WTot

private def weight (X : ℝ) (m : ℕ) :=
  min (4/X^2) (X^2/(Y m)^4) * (Y m^2 + X * Y m) * (1+(m:ℝ))^2

private lemma yp (m : ℕ) : 0 < Y m := by unfold Y; positivity

private lemma wpos {X : ℝ} (hx : 0 < X) (m : ℕ) : 0 ≤ weight X m := by
  have := yp m
  unfold weight
  positivity

private lemma low {X : ℝ} {k : ℕ} (hx : 0 < X) (hk : Y k ≤ X) :
    (∑ m ∈ Finset.range (k+1), weight X m) ≤ 16*(5+(k:ℝ))^2 := by
  have hm (m : ℕ) (h : m ∈ Finset.range (k+1)) :
      weight X m ≤ Y m * (8/X*(5+(k:ℝ))^2) := by
    have hmk := Nat.le_of_lt_succ (Finset.mem_range.mp h)
    have hmx : Y m ≤ X := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hmk).trans hk
    have hp := yp m
    have hb : Y m^2 + X * Y m ≤ 2*X*Y m := by nlinarith
    have hc : 1+(m:ℝ) ≤ 5+(k:ℝ) := by
      have : (m:ℝ) ≤ k := by exact_mod_cast hmk
      linarith
    unfold weight
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      (sq_nonneg _)).trans
    calc
      _ ≤ 4/X^2 * (2*X*Y m) * (5+(k:ℝ))^2 := by gcongr
      _ = _ := by field_simp; ring
  apply (Finset.sum_le_sum hm).trans
  rw [← Finset.sum_mul]
  have hs : (∑ m ∈ Finset.range (k+1), Y m) ≤ 2*X := by
    unfold Y at *
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
    linarith
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 8/X*(5+(k:ℝ))^2)).trans_eq
  field_simp
  ring

private def remCost (X : ℝ) (m : ℕ) := 4*(X/Y m)^2*(4+(m:ℝ))^2

private lemma high {X : ℝ} (hx : 0 < X) {m : ℕ} (h : X ≤ Y m) :
    weight X m + remCost X (m+1) ≤ remCost X m := by
  have hp := yp m
  have hb : Y m^2 + X * Y m ≤ 2*Y m^2 := by nlinarith
  have he : weight X m ≤ 2*(X/Y m)^2 * (1+(m:ℝ))^2 := by
    unfold weight
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      (sq_nonneg _)).trans
    calc
      _ ≤ X^2/(Y m)^4 * (2*Y m^2) * (1+(m:ℝ))^2 := by gcongr
      _ = _ := by field_simp
  apply (add_le_add_left he _).trans
  have hy : Y (m+1) = Y m * 2 := pow_succ _ _
  unfold remCost
  rw [hy, Nat.cast_succ]
  have hs : 2*(1+(m:ℝ))^2 + (4+((m:ℝ)+1))^2 ≤ 4*(4+(m:ℝ))^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show X/(Y m*2) = (X/Y m)/2 by ring]
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (X/Y m))]

theorem geom :
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X → ∀ M : ℕ,
    (∑ m ∈ Finset.range M,
      min (4/X^2) (X^2/(Y m)^4) * (Y m^2 + X * Y m) * (1+(m:ℝ))^2) ≤
     C * (Real.log X)^2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨20*(6/Real.log 2)^2,by positivity,?_⟩
  intro X hx M
  have hx0 : 0 < X := by linarith
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show 1 ≤ X by linarith)
    (by norm_num : (1:ℝ)<2)
  have hs (n : ℕ) :
      (∑ m ∈ Finset.range (k+1+n), weight X m) + remCost X (k+1+n) ≤ 20*(5+(k:ℝ))^2 := by
    induction n with
    | zero =>
      rw [Nat.add_zero]
      have hd : X/Y (k+1) ≤ 1 := (div_le_one (yp _)).mpr hk'.le
      have he : remCost X (k+1) ≤ 4 * (5+(k:ℝ))^2 := by
        unfold remCost
        rw [Nat.cast_succ,show (4:ℝ)+(k+1:ℝ) = 5+k by ring]
        have hp := yp (k+1)
        have hsq := pow_le_pow_left₀ (by positivity) hd 2
        rw [one_pow] at hsq
        gcongr
        nlinarith
      linarith [low hx0 (k := k) hk]
    | succ n ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, add_assoc]
      have hy : X ≤ Y (k+1+n) := hk'.le.trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right _ _))
      exact (add_le_add_right (high hx0 hy) _).trans ih
  have hlog : 5+(k:ℝ) ≤ 6/Real.log 2 * Real.log X := by
    have h1 := Real.log_le_log (by positivity) hk
    rw [Real.log_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ X by linarith)]
  have hr : 0 ≤ remCost X (k+1+M) := by unfold remCost; positivity
  change (∑ m ∈ Finset.range M, weight X m) ≤ _
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_left M (k+1))) (fun m _ _ => wpos hx0 m)).trans
  apply ((le_add_of_nonneg_right hr).trans (hs M)).trans
  rw [mul_assoc, ← mul_pow]
  gcongr

end WTot
