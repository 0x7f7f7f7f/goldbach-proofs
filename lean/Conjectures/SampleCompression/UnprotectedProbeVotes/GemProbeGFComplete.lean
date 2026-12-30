import Mathlib

namespace GemProbe

open Finset

variable {X I : Type}

def eligible (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool) (k : ℕ)
    (U : Finset (X × Bool)) (x : I × Finset (X × Bool)) : Prop :=
  x.2 ⊆ U ∧ x.2.card ≤ k ∧ D x.1 x.2 ∈ H ∧ ∀ p ∈ U, D x.1 x.2 p.1 = p.2

/-- Prefer the indicated row, then any legal short row. -/
theorem complete (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool) (k : ℕ)
    (t : Finset (X × Bool) → I × Finset (X × Bool)) :
    ∃ L : Finset (X × Bool) → X → Bool,
      (∀ U, (∃ f ∈ H, ∀ p ∈ U, f p.1 = p.2) → L U ∈ H ∧ ∀ p ∈ U, L U p.1 = p.2) ∧
      (∀ U, (∃ y, eligible H D k U y) →
        ∃ y, eligible H D k U y ∧ L U = D y.1 y.2) ∧
      ∀ U, eligible H D k U (t U) → L U = D (t U).1 (t U).2 := by
  classical
  let G := eligible H D k
  let good (U : Finset (X × Bool)) (f : X → Bool) := f ∈ H ∧ ∀ p ∈ U, f p.1 = p.2
  have aux (U : Finset (X × Bool)) : ∃ f : X → Bool,
      ((∃ g, good U g) → good U f) ∧
      ((∃ y, G U y) → ∃ y, G U y ∧ f = D y.1 y.2) ∧
      (G U (t U) → f = D (t U).1 (t U).2) := by
    by_cases h : G U (t U)
    · exact ⟨_, fun _ => h.2.2, fun _ => ⟨t U,h,rfl⟩, fun _ => rfl⟩
    by_cases hy : ∃ y, G U y
    · obtain ⟨y,hy⟩ := hy
      exact ⟨_, fun _ => hy.2.2, fun _ => ⟨y,hy,rfl⟩, fun e => (h e).elim⟩
    by_cases hf : ∃ f, good U f
    · obtain ⟨f,hf⟩ := hf
      exact ⟨f,fun _ => hf,fun e => (hy e).elim,fun e => (h e).elim⟩
    exact ⟨fun _ => false,fun e => (hf e).elim,fun e => (hy e).elim,fun e => (h e).elim⟩
  choose L hl ha hp using aux
  exact ⟨L,hl,ha,hp⟩

end GemProbe
