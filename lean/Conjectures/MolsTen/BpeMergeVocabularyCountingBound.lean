import Mathlib

theorem Conjectures.MolsTen.BpeMergeVocabularyCountingBound : (∀ (base merges vocab tokens0 tokens : ℕ), vocab = base + merges → merges ≤ tokens0 → tokens = tokens0 - merges → base ≤ vocab ∧ tokens ≤ tokens0 ∧ tokens + merges = tokens0 ∧ vocab + tokens = base + tokens0) := by
  repeat' first | apply And.intro | intro
  all_goals first | omega | nlinarith | ring
