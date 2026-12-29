import Mathlib

theorem Conjectures.Goldbach.AnfoCometMultiplicityFiveSharpConjectureUmbra : (∀ (d e : ℕ), 46 * d + 59 * e = 2925097 → min d d = d → d < e → Nat.Prime d → e % 157 = 112 → d + e = 55704 → (e % 157 = 112 ∧ d < e ∧ min d d = d) ∧ (d + e = 55704 ∧ Nat.Prime d ∧ 46 * d + 59 * e = 2925097)) := by
  intro d e h1 h2 h3 h4 h5 h6
  exact ⟨⟨h5, h3, h2⟩, ⟨h6, h4, h1⟩⟩
