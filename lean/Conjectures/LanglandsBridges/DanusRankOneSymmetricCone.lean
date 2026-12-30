import Mathlib

theorem Conjectures.LanglandsBridges.DanusRankOneSymmetricCone : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [IsAlgClosed k] (M : Matrix I I k),
      M.IsSymm →
      (∀ i j a b, M i a * M j b = M i b * M j a) →
      ∃ v : I → k, (∀ i j, M i j = v i * v j) ∧
        ∀ w : I → k, (∀ i j, M i j = w i * w j) → w = v ∨ w = -v) := by
  classical
  intro k I _ _ M hs hm
  by_cases hz : ∀ i, M i i = 0
  · refine ⟨0, ?_, ?_⟩
    · intro i j
      have h := hm i j i j
      rw [hz i, zero_mul, hs.apply i j] at h
      simpa using (mul_self_eq_zero.mp h.symm)
    · intro w hw
      left
      funext i
      exact mul_self_eq_zero.mp ((hw i i).symm.trans (hz i))
  push Not at hz
  obtain ⟨p, hp⟩ := hz
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (M p p) (n := 2) (by decide)
  have hn : r ≠ 0 := by
    intro h
    apply hp
    rw [← hr, h, zero_pow (by decide : 2 ≠ 0)]
  refine ⟨fun i => M i p / r, ?_, ?_⟩
  · intro i j
    rw [div_mul_div_comm, ← sq, hr, eq_div_iff hp]
    exact (hm i p j p).trans (by rw [hs.apply j p])
  · intro w hw
    have hw2 : w p ^ 2 = r ^ 2 := by rw [sq, ← hw p p, hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2 with h | h
    · left
      funext i
      exact (eq_div_iff hn).mpr (by rw [hw i p, h])
    · right
      funext i
      change w i = -(M i p / r)
      rw [← neg_div, eq_div_iff hn, hw i p, h, mul_neg, neg_neg]
