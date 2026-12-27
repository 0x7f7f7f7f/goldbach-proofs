import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic

noncomputable section
open Finset Filter
open scoped Classical

namespace RateCount

def hits (P : ℕ → Prop) [DecidablePred P] (m : ℕ) := ((Icc 2 m).filter P).card

theorem hits_succ {P : ℕ → Prop} [DecidablePred P] {m : ℕ} (hm : 1 ≤ m) :
    hits P (m+1) = hits P m + if P (m+1) then 1 else 0 := by
  have he : Icc 2 (m+1) = insert (m+1) (Icc 2 m) := by
    ext i
    rw [mem_Icc, mem_insert, mem_Icc]
    omega
  unfold hits
  rw [he, filter_insert]
  have hn : m+1 ∉ (Icc 2 m).filter P := by simp
  split
  · rw [card_insert_of_notMem hn]
  · simp

theorem frequency (s : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (mono : Monotone s)
    (bound : ∀ m, s m ≤ (2:ℝ)^m)
    (l : ℕ) (hl : 1 ≤ l) (base : 1 ≤ s l)
    (step : ∀ m, l ≤ m → s (m+1) ≤ 4 * s m → P (m+1)) :
    ∀ M : ℕ, 4*l ≤ M → (1/4:ℝ) * (M:ℝ) ≤ (hits P M : ℝ) := by
  have iter (m : ℕ) (hm : l ≤ m) : (4:ℝ)^(m-l) ≤ s m * 4^(hits P m) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Nat.sub_self, pow_zero]
      simpa using (mul_le_mul base (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := hits P l))
        zero_le_one (zero_le_one.trans base))
    | succ m hm ih =>
      rw [show m+1-l = (m-l)+1 by omega, pow_succ, hits_succ (hl.trans hm)]
      by_cases he : P (m+1)
      · rw [ite_eq_left he, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih.trans (mul_le_mul_of_nonneg_right
          (mono (Nat.le_succ m)) (by positivity))) (by norm_num)
      · rw [ite_eq_right he, Nat.add_zero]
        have h := le_of_not_ge (fun ht => he (step m hm ht))
        calc
          _ ≤ s m * 4^(hits P m) * 4 := mul_le_mul_of_nonneg_right ih (by norm_num)
          _ = 4 * s m * 4^(hits P m) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  intro M hM
  have h := (iter M (by omega)).trans (mul_le_mul_of_nonneg_right (bound M) (by positivity))
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add] at h
  have k : 2 * (M-l) ≤ M + 2 * hits P M := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h
  have c : (M:ℝ) ≤ 4 * (hits P M:ℝ) := by exact_mod_cast (show M ≤ 4 * hits P M by omega)
  linarith

theorem lower_density (s : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (mono : Monotone s)
    (bound : ∀ m, s m ≤ (2:ℝ)^m) (base : ∀ᶠ m in atTop, 1 ≤ s m)
    (step : ∀ᶠ m in atTop, s (m+1) ≤ 4 * s m → P (m+1)) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → (1/4:ℝ) * (M:ℝ) ≤ (((Icc 2 M).filter P).card : ℝ) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 base
  obtain ⟨b,hb⟩ := eventually_atTop.1 step
  let l := a+b+1
  exact ⟨4*l,frequency s P mono bound l (by omega) (ha l (by omega)) (fun m hm => hb m (by omega))⟩

theorem cardinal_mono (R : ℕ → Bool) :
    Monotone (fun m : ℕ => (((Icc 2 (2^m : ℕ)).filter (fun n => R n = true)).card : ℝ)) := by
  intro m n h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.pow_le_pow_right (by decide) h))

end RateCount
