import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalMomentWeights
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalNonCM
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalPairSelection
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof

section
/-! A real orthogonal basis of the sampled moments. -/

namespace HeckeResearch.DeltaAngles
open Complex Finset Filter Ogp01AnglesFixedProof GLPrime GLPrime.Line GLPrime.Line.Satake HeckeShadow HeckeShadow.Balance Module
open scoped Classical Topology ComplexConjugate
noncomputable section

theorem P_up (x : ℝ) (m : ℕ) : P x (m+2) + P x m = x * P x (m+1) := by
  rw [P,sub_add_cancel]

theorem P_slide (x : ℝ) (m n : ℕ) :
    P x (m+1) * P x (n+1) = P x m * P x n + P x (m+n+2) := by
  induction m generalizing n with
  | zero =>
    rw [zero_add,show P x 1 = x by rfl,show P x 0 = 1 by rfl,one_mul,← P_up,add_comm,zero_add]
  | succ m ih =>
    calc
      _ = P x (m+1) * (P x (n+2) + P x n) - P x m * P x (n+1) := by
        rw [P_up,show P x (m+2) = x*P x (m+1) - P x m by rfl];ring
      _ = _ := by
        rw [mul_add,ih (n+1),show m+1+n=m+(n+1) by omega]
        ring

theorem P_product (x : ℝ) {m n : ℕ} (h : m ≤ n) :
    P x m * P x n = ∑ i ∈ range (m+1), P x (n-m+2*i) := by
  induction m generalizing n with
  | zero => simp [P]
  | succ m ih =>
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
    rw [sum_range_succ,P_slide,ih (by omega),Nat.succ_sub_succ_eq_sub,
      show n-m+2*(m+1) = m+n+2 by omega]

def Uval (m p : ℕ) := P (2 * HeckeShadow.val p) m
def coeffSum (S : Finset ℕ) (m : ℕ) := ∑ p ∈ S, wt p * Uval m p

theorem Uval_le {p : ℕ} (hp : p.Prime) (m : ℕ) : |Uval m p| ≤ (m:ℝ)+1 := by
  have h := GLPrime.U_norm m (theta p)
  rw [← P_cos,cos_eq hp,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem product_sum (S : Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    (∑ p ∈ S, wt p * Uval m p * Uval n p) =
      ∑ i ∈ range (m+1), coeffSum S (n-m+2*i) := by
  unfold coeffSum Uval
  simp_rw [mul_assoc,P_product _ h,mul_sum]
  rw [sum_comm]

end
end HeckeResearch.DeltaAngles
end
