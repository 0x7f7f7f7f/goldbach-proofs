import Mathlib

theorem Conjectures.TriangleLogSaving.SignedSquareSignResolution : (∀ (D U : Finset ℕ) (w v : ℕ → ℝ), ((∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 = (∑ x ∈ D, w x) ^ 2 - 4 * (∑ x ∈ U ∩ D, w x) * (∑ x ∈ D \ U, w x)) ∧ ((∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 = (∑ x ∈ D, if x ∈ U then -v x else v x) ^ 2 → (∑ x ∈ D, w x) ^ 2 = (∑ x ∈ D, v x) ^ 2 → 0 ≤ ∑ x ∈ D, w x → 0 ≤ ∑ x ∈ D, v x → (∑ x ∈ U ∩ D, w x) = (∑ x ∈ U ∩ D, v x) ∨ (∑ x ∈ U ∩ D, w x) + (∑ x ∈ U ∩ D, v x) = ∑ x ∈ D, w x)) := by
  intro D U w v
  have split (f : ℕ → ℝ) : (∑ x ∈ U ∩ D, f x) + (∑ x ∈ D \ U, f x) = ∑ x ∈ D, f x := by
    rw [Finset.inter_comm, Finset.sum_inter_add_sum_sdiff]
  have signed (f : ℕ → ℝ) :
      (∑ x ∈ D, if x ∈ U then -f x else f x) = (∑ x ∈ D, f x) - 2 * ∑ x ∈ U ∩ D, f x := by
    rw [← split, ← split f]
    rw [Finset.sum_congr (s₂ := U ∩ D) (g := fun x => -f x) rfl
      (fun x hx => if_pos (Finset.mem_inter.mp hx).1),
      Finset.sum_congr (s₂ := D \ U) (g := f) rfl (fun x hx => if_neg (Finset.mem_sdiff.mp hx).2),
      Finset.sum_neg_distrib]
    ring
  rw [signed, signed]
  constructor
  · rw [← split w]
    ring
  · intro hs ht hw hv
    have e := (sq_eq_sq₀ hw hv).mp ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · left; linarith
    · right; linarith
