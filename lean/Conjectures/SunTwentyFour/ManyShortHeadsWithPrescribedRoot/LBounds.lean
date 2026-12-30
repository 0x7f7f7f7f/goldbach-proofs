import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
namespace Heads

private lemma interval {a B : ℕ} (h : a ≤ B) :
    if (a+1) % 4 < 2 then
      0 ≤ L B - L a ∧ L B - L a ≤ 1 / ((a:ℝ)+1)
    else
      -(1 / ((a:ℝ)+1)) ≤ L B - L a ∧ L B - L a ≤ 0 := by
  induction h using Nat.decreasingInduction with
  | self => split <;> simp <;> positivity
  | of_succ n _ ih =>
    have hstep : L (n+1) = L n + χ (n+1) / ((n:ℝ)+1) := by
      unfold L
      rw [sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
    have hmono : 1 / ((n:ℝ)+1+1) ≤ 1 / ((n:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [hstep, Nat.cast_succ] at ih
    unfold χ at ih
    rw [ZMod.χ₄_nat_eq_if_mod_four] at ih
    split_ifs at ih ⊢ <;> first
    | omega
    | simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_div, neg_div] at ih
      constructor <;> linarith

theorem L_bounds {B : ℕ} (hB : 1 ≤ B) : 1/2 ≤ L B ∧ L B ≤ 1 := by
  have h := interval hB
  have h1 : L 1 = 1 := by simp [L, χ_one]
  norm_num [h1] at h
  constructor <;> linarith

theorem L_error {B q : ℕ} (hB : 1 ≤ B) (hq : 1 ≤ q) (hb : q ≤ B) :
    |L (B/q) - L B| ≤ 4 * (q:ℝ) / B := by
  have h := interval (Nat.div_le_self B q)
  rw [abs_sub_comm]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hB' : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B from hB)
  have hd : 0 < ((B/q:ℕ):ℝ) := by exact_mod_cast Nat.div_pos hb hq
  refine le_trans (b := 1 / (((B/q:ℕ):ℝ)+1)) ?_ ?_
  · have hpos : 0 < 1 / (((B/q:ℕ):ℝ)+1) := by positivity
    rw [abs_le]
    split at h <;> constructor <;> linarith
  · have hlt : (B:ℝ) < (q:ℝ) * (((B/q:ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ B hq
    rw [div_le_div_iff₀ (by positivity) hB']
    linarith

theorem mode_le (P : ℕ → ℕ) (q r : ℕ) : ‖mode P q r‖ ≤ 1 := by
  rw [mode, norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  unfold waves
  apply (norm_sum_le _ _).trans
  simp [ph, Complex.norm_exp]

end Heads
