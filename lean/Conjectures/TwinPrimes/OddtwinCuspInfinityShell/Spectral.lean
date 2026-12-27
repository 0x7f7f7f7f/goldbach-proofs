import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Propagation

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

theorem level_bound (ho : Odd (Fintype.card K)) {Q : K[X]} (hQ : Q.Monic)
    [Fintype (AdjoinRoot Q)] : ResolventBound (AdjoinRoot.mk Q) := by
  intro F hF ht n
  by_cases hr : 1 ≤ Q.natDegree
  · have hg : LevelGap Q := (Phase.Design.allRoutes.infinite K ho).level hQ hr
    exact U_energy_bound _ ((gap_of_level hQ.ne_zero hg).energy (AdjoinRoot.mk Q)) hF ht n
  · have he := eq_one_of_monic_natDegree_zero hQ (by omega)
    have h : (0 : AdjoinRoot Q) = 1 := by
      calc
        0 = AdjoinRoot.mk Q Q := AdjoinRoot.mk_self.symm
        _ = AdjoinRoot.mk Q 1 := congrArg (AdjoinRoot.mk Q) he
        _ = 1 := map_one _
    letI := subsingleton_of_zero_eq_one h
    have hf : F = 0 := by
      refine PiLp.ext fun z => ?_
      rw [Plane.total_def, Fintype.sum_subsingleton _ z] at ht
      exact ht
    simp [hf]

lemma loss_pos (K : Type) [Field K] [Fintype K] : 0 < loss K := by
  have h : 0 < cost K := one_pos.trans_le (cost_ge K)
  have := q_pos K
  unfold loss
  positivity

theorem absorb (K : Type) [Field K] [Fintype K] {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), k ≤ 2*d →
      loss K * ((k:ℝ)+1)^10 ≤ C * q K^(ε*d) := by
  have hq := q_pos K
  have h := Real.one_lt_rpow (q_gt K) he
  obtain ⟨N, hn⟩ := Filter.eventually_atTop.mp
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 10 h).bound one_pos)
  have hl := loss_pos K
  let c : ℝ := (3*(N:ℝ)+3)^10
  refine ⟨loss K*c, mul_pos hl (by unfold c; positivity), ?_⟩
  intro d k hk
  rw [mul_assoc, Real.rpow_mul_natCast hq.le]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  have hk' : (k:ℝ) ≤ 2*d := by exact_mod_cast hk
  by_cases hd : d ≤ N
  · have hd' : (d:ℝ) ≤ N := by exact_mod_cast hd
    refine le_trans ?_ (le_mul_of_one_le_right (show 0 ≤ c by unfold c; positivity)
      (one_le_pow₀ h.le))
    exact pow_le_pow_left₀ (by positivity) (by linarith) 10
  · have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
    have h' := hn d (by omega)
    simp only [one_mul, Real.norm_of_nonneg (show 0 ≤ (d:ℝ)^10 by positivity),
      Real.norm_of_nonneg (show 0 ≤ (q K ^ ε)^d by positivity)] at h'
    calc
      _ ≤ (3 * (d:ℝ))^10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
      _ = (3:ℝ)^10 * (d:ℝ)^10 := mul_pow _ _ _
      _ ≤ c * (q K ^ ε)^d := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 10)
        h' (by positivity) (by unfold c; positivity)

end Shell
