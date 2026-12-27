import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixBudgetEntriesTranspose : (∀ {m n : ℕ → Type} (A Bm : (D : ℕ) → Matrix (m D) (n D) Conjectures.Bsd.SeedC03.KB) (D : ℕ), Conjectures.Bsd.MegaC14C15.Budget.entries (fun D => Matrix.transpose (A D)) D = Conjectures.Bsd.MegaC14C15.Budget.entries A D ∧ Conjectures.Bsd.MegaC14C15.Budget.entries (fun D => -A D) D = (-·) '' Conjectures.Bsd.MegaC14C15.Budget.entries A D ∧ Conjectures.Bsd.MegaC14C15.Budget.entries (fun _ => (0 : Matrix (m D) (n D) Conjectures.Bsd.SeedC03.KB)) D ⊆ {0} ∧ (∀ x : Conjectures.Bsd.SeedC03.KB, x ∈ Conjectures.Bsd.MegaC14C15.Budget.entries (fun D => A D + Bm D) D → ∃ a ∈ Conjectures.Bsd.MegaC14C15.Budget.entries A D, ∃ b ∈ Conjectures.Bsd.MegaC14C15.Budget.entries Bm D, x = a + b)) := by
  intro m n A B D
  unfold Conjectures.Bsd.MegaC14C15.Budget.entries
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨j,i,rfl⟩
  · ext x
    constructor
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,⟨i,j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
      exact ⟨i,j,rfl⟩
  · rintro _ ⟨i,j,rfl⟩
    exact rfl
  · rintro _ ⟨i,j,rfl⟩
    exact ⟨_,⟨i,j,rfl⟩,_,⟨i,j,rfl⟩,rfl⟩
