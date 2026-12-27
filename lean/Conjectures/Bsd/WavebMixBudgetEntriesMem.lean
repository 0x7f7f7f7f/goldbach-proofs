import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixBudgetEntriesMem : (∀ {m n : ℕ → Type} (A Bm : (D : ℕ) → Matrix (m D) (n D) Conjectures.Bsd.SeedC03.KB) (D : ℕ) (x : Conjectures.Bsd.SeedC03.KB), (x ∈ Conjectures.Bsd.MegaC14C15.Budget.entries A D ↔ ∃ i j, A D i j = x) ∧ (∀ s : Set Conjectures.Bsd.SeedC03.KB, (∀ i j, A D i j ∈ s) → Conjectures.Bsd.MegaC14C15.Budget.entries A D ⊆ s) ∧ (Conjectures.Bsd.MegaC14C15.Budget.entries A D ⊆ Set.range (fun p : m D × n D => A D p.1 p.2)) ∧ ((∀ i j, A D i j = Bm D i j) → Conjectures.Bsd.MegaC14C15.Budget.entries A D = Conjectures.Bsd.MegaC14C15.Budget.entries Bm D)) := by
  intro m n A B D x
  unfold Conjectures.Bsd.MegaC14C15.Budget.entries
  refine ⟨Iff.rfl, ?_, ?_, ?_⟩
  · rintro s h _ ⟨i,j,rfl⟩
    exact h i j
  · rintro _ ⟨i,j,rfl⟩
    exact ⟨(i,j),rfl⟩
  · intro h
    have e : A D = B D := Matrix.ext h
    rw [e]
