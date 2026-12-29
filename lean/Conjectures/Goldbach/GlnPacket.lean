import Mathlib

theorem Conjectures.Goldbach.GlnPacket : (by
  classical
  exact ∀ (N d : ℕ) (a : Fin d → ℕ → ℝ) (c : Fin d → ℝ) (m e : Fin d → ℝ) (D : ℝ),
    (∀ i, |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a i (N-p)) - m i| ≤ e i) →
    (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), ((if (N-p).Prime then (1:ℝ) else 0) - ∑ i, c i * a i (N-p))^2) ≤ D →
    (∑ i, |c i| * e i) + Real.sqrt (((Finset.range (N + 1)).filter Nat.Prime).card * D) < (∑ i, c i * m i) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) := by
  classical
  intro N d a c m e D ha hD hgap
  let P := (Finset.range (N + 1)).filter Nat.Prime
  let f := fun p : ℕ => ∑ i, c i * a i (N-p)
  by_contra hn
  have hsq : (∑ p ∈ P, (f p)^2) ≤ D := by
    refine le_trans (Finset.sum_le_sum ?_) hD
    intro p hp
    obtain ⟨hpN, hpri⟩ := Finset.mem_filter.mp hp
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hpN)
    have hcomp : ¬ (N-p).Prime :=
      fun h => hn ⟨p, N-p, hpri, h, Nat.add_sub_of_le hle⟩
    simp [hcomp, f]
  have hcs : (∑ p ∈ P, f p) ≤ Real.sqrt (P.card * D) := by
    apply Real.le_sqrt_of_sq_le
    have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hb : (∑ i, c i * m i) ≤ (∑ i, |c i| * e i) + ∑ p ∈ P, f p := by
    unfold f
    rw [Finset.sum_comm (s := P), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum, ← sub_le_iff_le_add, ← mul_sub]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
  exact (not_lt_of_ge (hb.trans (add_le_add_right hcs _))) hgap
