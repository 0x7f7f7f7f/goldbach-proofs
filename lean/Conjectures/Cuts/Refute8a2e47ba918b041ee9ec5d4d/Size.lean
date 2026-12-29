import Mathlib
import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Family

-- SPDX-License-Identifier: Apache-2.0
/- Quantitative bounds for the rank 22 family of Prokhorenkov,
   using the formalization by kent234535 as adapted by nero-oss. -/

open EllipticCurveRank Family22

namespace CurveCensus

lemma horner_bound (c : ℕ → ℤ) (m : ℕ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ t : ℤ, t.natAbs ≤ N^2 →
      (polyVal c t m).natAbs ≤ N^(3*m) := by
  induction m with
  | zero => exact ⟨2, by simp [polyVal]⟩
  | succ m ih =>
    obtain ⟨K,h⟩ := ih
    refine ⟨max K (max 2 (c m).natAbs), ?_⟩
    intro N hN t ht
    obtain ⟨hk, h₂, hc⟩ := (show K ≤ N ∧ 2 ≤ N ∧ (c m).natAbs ≤ N from
      and_congr_right' max_le_iff |>.mp (max_le_iff.mp hN))
    have hpos : 0 < N := by omega
    have hu : N ≤ N^(3*m) * N^2 :=
      (Nat.le_pow (by decide : 0 < 2)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hpos _))
    rw [polyVal]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul]
    calc
      _ ≤ N^(3*m)*N^2 + N^(3*m)*N^2 :=
        Nat.add_le_add (Nat.mul_le_mul (h N hk t ht) ht) (hc.trans hu)
      _ = N^(3*m)*N^2*2 := (Nat.mul_two _).symm
      _ ≤ N^(3*m)*N^2*N := Nat.mul_le_mul_left _ h₂
      _ = N^(3*(m+1)) := by rw [← pow_add, ← pow_succ, Nat.mul_add, Nat.mul_one]

lemma linear_bound (a : ℕ) (N n : ℕ) (ha : 7 + a ≤ N) (hn : n < N) :
    ((7 : ℤ) + a * (n : ℤ)).natAbs ≤ N^2 := by
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  change 7 + a * n ≤ N^2
  calc
    _ ≤ 7 * N + a * N :=
      Nat.add_le_add (Nat.le_mul_of_pos_right 7 (by omega)) (Nat.mul_le_mul_left _ hn.le)
    _ ≤ N^2 := by rw [← Nat.add_mul, sq]; exact Nat.mul_le_mul_right _ ha

lemma reduced_bound {a b u : ℤ} {m B : ℕ} (hu : u ≠ 0) (h : a = u^m * b)
    (ha : a.natAbs ≤ B) : b.natAbs ≤ B := by
  rw [h, Int.natAbs_mul] at ha
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (pow_ne_zero _ hu))).trans ha

lemma scale_height (A B N m : ℕ) (hn : 27 ≤ N) (ha : A ≤ N^m) (hb : B ≤ N^m) :
    max (4 * A ^ 3) (27 * B ^ 2) ≤ N^(m*3+1) := by
  have hp : 0 < N := by omega
  apply max_le
  · calc
      _ ≤ N*(N^m)^3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ha _)
      _ = N^(m*3+1) := by rw [← pow_mul, ← pow_succ']
  · calc
      _ ≤ N*(N^m)^2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hb _)
      _ ≤ N*(N^m)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos hp _) (by decide))
      _ = N^(m*3+1) := by rw [← pow_mul, ← pow_succ']

end CurveCensus
