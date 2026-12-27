import Mathlib.Data.Nat.Basic

theorem Conjectures.MolsTen.ErasureCodingReconstructionBound : (∀ (k m losses total remaining : ℕ), total = k + m → losses ≤ m → remaining = total - losses → k ≤ remaining ∧ remaining ≤ total ∧ total - k = m ∧ losses + remaining = total) := by
  intro k m l t r ht hl hr
  omega
