import Mathlib

namespace MixS
open Finset

private theorem pair {S Q b m j k : ℝ} (hS : 0 < S) (hQ : 0 ≤ Q) (hbm : m < b)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (he : j + k = m) (hc : S^2 ≤ b*Q) :
    (S^2-m*Q)/(b*(b-m)) ≤ (S^2-j*Q)/(S*(b-j)) * ((S^2-k*Q)/(S*(b-k))) := by
  have hb : 0 < b := by linarith
  have hj' : 0 < b - j := by linarith
  have hk' : 0 < b - k := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  apply sub_nonneg.mp
  rw [show (S^2-j*Q)*(S^2-k*Q)*(b*(b-m)) - (S^2-m*Q)*(S*(b-j)*(S*(b-k))) =
    j*k*(b*Q-S^2)*((b-m)*Q+S^2) by rw [← he]; ring]
  have : 0 ≤ b*Q-S^2 := sub_nonneg.mpr hc
  positivity

theorem ratios {m : ℕ} {S Q b : ℝ} (H : ℕ → ℝ) (h0 : H 0 = 1)
    (hS : 0 < S) (hQ : 0 ≤ Q) (hb : (m:ℝ) < b) (hc : S^2 ≤ b*Q)
    (h : 0 < S^2-m*Q) (hs : ∀ j : ℕ, j ≤ m →
      (S^2-(j:ℝ)*Q)*H j ≤ S*(b-j)*H (j+1)) :
    ((S^2-m*Q)/(b*(b-m)))^(m+1) ≤ H (m+1)^2 := by
  let F (j : ℕ) := (S^2-(j:ℝ)*Q)/(S*(b-j))
  have hf : ∀ j : ℕ, j ≤ m → 0 ≤ F j := by
    intro j hj
    have ej : (j:ℝ) ≤ m := by exact_mod_cast hj
    exact div_nonneg (by linarith [mul_le_mul_of_nonneg_right ej hQ]) (by
      exact mul_nonneg hS.le (sub_nonneg.mpr (ej.trans hb.le)))
  have aux : ∀ j : ℕ, j ≤ m+1 → ∏ l ∈ range j, F l ≤ H j := by
    intro j hj
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have e : j ≤ m := by omega
      have ej : (j:ℝ) ≤ m := by exact_mod_cast e
      rw [prod_range_succ, mul_comm]
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (hf j e)).trans ?_
      dsimp only [F]
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hS (sub_pos.mpr (ej.trans_lt hb))), mul_comm (H _)]
      exact hs j e
  calc
    _ = ∏ _j ∈ range (m+1), (S^2-m*Q)/(b*(b-m)) := by rw [prod_const, card_range]
    _ ≤ ∏ j ∈ range (m+1), F j * F (m+1-1-j) := by
      have hb' : 0 < b := lt_of_le_of_lt (Nat.cast_nonneg _) hb
      refine prod_le_prod₀ (fun _ _ => div_nonneg h.le (by positivity)) ?_
      intro j hj
      have : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
      apply pair hS hQ hb (by positivity) (by positivity) _ hc
      rw [Nat.add_sub_cancel, Nat.cast_sub this]
      ring
    _ = (∏ j ∈ range (m+1), F j)^2 := by rw [prod_mul_distrib, prod_range_reflect, sq]
    _ ≤ _ := by
      gcongr
      · exact prod_nonneg fun j hj => hf j (Nat.le_of_lt_succ (mem_range.mp hj))
      · exact aux _ le_rfl
end MixS
