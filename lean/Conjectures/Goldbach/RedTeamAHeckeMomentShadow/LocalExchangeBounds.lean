import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalMomentWeights
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalSectorProduct
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalPairSelection
-- SPDX-License-Identifier: Apache-2.0

/-! Combine the residue classes into a single moment map. -/

section
namespace HeckeShadow

open Filter

noncomputable section

theorem log_growth (a b C : ℝ) (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log n) ^ a ≤ (n:ℝ) ^ b := by
  have h := (isLittleO_log_rpow_rpow_atTop a hb).bound (inv_pos.mpr hC)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), le_inv_mul_iff₀ hC] using hn


theorem order_le {n : ℕ} (hl : 1 ≤ Real.log n) :
    (order n:ℝ) + 1 ≤ 3 * Real.log n := by
  have hf := Nat.floor_le (Real.rpow_nonneg (Real.log_natCast_nonneg n) (1/8:ℝ))
  have h₁ := Real.rpow_le_rpow_of_exponent_le hl (show (1:ℝ)/8 ≤ 1 by norm_num)
  rw [Real.rpow_one] at h₁
  unfold order
  push_cast
  linarith
end
end HeckeShadow
end
section
namespace HeckeShadow

open Finset Filter

noncomputable section

def goal (n : ℕ) : Prop :=
  ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ primes n → h p = 0) ∧
    (∀ p ∈ primes n, h p * h (n-p) = 0) ∧
    ∀ a : Fin 30, ∀ k ≤ order n, (∑ p ∈ part (primes n) a, h p * wt p * val p ^ k) =
      ∑ p ∈ part (primes n) a, wt p * val p ^ k
end
end HeckeShadow
end
section
namespace HeckeShadow

open Module Finset

noncomputable section

def features (d : ℕ) (p : ℕ) (i : Fin 30 × Fin (d+1)) :=
  if p % 30 = i.1.val then wt p * val p ^ i.2.val else 0

theorem moment_at {d : ℕ} (P : Finset ℕ) (h : ℕ → ℝ) (a : Fin 30) (k : Fin (d+1)) :
    moment P (features d) h (a,k) = ∑ p ∈ part P a, h p * wt p * val p ^ k.val := by
  unfold moment part
  rw [sum_filter]
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.smul_apply, features, smul_eq_mul, mul_ite, mul_zero, mul_assoc]

theorem feature_goal {n d : ℕ} (hd : order n ≤ d)
    (h : Exact n (primes n) (features d)) : goal n := by
  obtain ⟨w,hw,hz,hp,hs⟩ := h
  refine ⟨w,hw,hz,hp,?_⟩
  intro a k hk
  let j : Fin (d+1) := ⟨k, Nat.lt_succ_of_le (hk.trans hd)⟩
  have e := congrFun hs (a,j)
  rw [moment_at, moment_at] at e
  simpa only [j, one_mul] using e
end
end HeckeShadow
end
section
namespace HeckeShadow

open Module Finset

noncomputable section

def fixedPoints (n : ℕ) (P : Finset ℕ) := P.filter fun i => i = n-i

variable {n : ℕ} {P : Finset ℕ} {h t : ℕ → ℝ}

theorem fixed_card (hp : ∀ i ∈ P, i ≤ n) : (fixedPoints n P).card ≤ 1 := by
  refine (card_le_card (t := {n/2}) ?_).trans (card_singleton _).le
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [mem_singleton]
  have := hp i hi
  omega
end
end HeckeShadow
end
section
namespace HeckeShadow

open Filter Finset

noncomputable section

theorem order_bound {n : ℕ} (hl : 1 ≤ Real.log n) :
    (order n:ℝ)+1 ≤ 3 * Real.log n ^ (1/8:ℝ) := by
  have hf := Nat.floor_le (Real.rpow_nonneg (Real.log_natCast_nonneg n) (1/8 : ℝ))
  have h := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)
  unfold order
  push_cast
  linarith
end
end HeckeShadow
end


section
namespace HeckeShadow.Balance

open Finset Polynomial Module

noncomputable section

abbrev Rows (d : ℕ) := Fin 30 × Fin (d+1) → ℝ
end
end HeckeShadow.Balance
end
section
namespace HeckeShadow.Balance

open Finset Module

noncomputable section

def sensitivity (d : ℕ) : ℕ := 1920*(d+1)
end
end HeckeShadow.Balance
end
