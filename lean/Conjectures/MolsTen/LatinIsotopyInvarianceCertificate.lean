import Mathlib

theorem Conjectures.MolsTen.LatinIsotopyInvarianceCertificate : ∀ (n : ℕ) (A B : Fin n → Fin n → Fin n), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) → ∀ ρ γ σ τ : Equiv.Perm (Fin n), (∀ i, Function.Bijective fun j => σ (A (ρ i) (γ j))) ∧ (∀ j, Function.Bijective fun i => σ (A (ρ i) (γ j))) ∧ (∀ i, Function.Bijective fun j => τ (B (ρ i) (γ j))) ∧ (∀ j, Function.Bijective fun i => τ (B (ρ i) (γ j))) ∧ Function.Injective (fun p : Fin n × Fin n => (σ (A (ρ p.1) (γ p.2)), τ (B (ρ p.1) (γ p.2)))) := by
  intro n A B hArow hAcol hBrow hBcol hinj ρ γ σ τ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact σ.bijective.comp ((hArow (ρ i)).comp γ.bijective)
  · intro j
    exact σ.bijective.comp ((hAcol (γ j)).comp ρ.bijective)
  · intro i
    exact τ.bijective.comp ((hBrow (ρ i)).comp γ.bijective)
  · intro j
    exact τ.bijective.comp ((hBcol (γ j)).comp ρ.bijective)
  · intro p q h
    have hA : A (ρ p.1) (γ p.2) = A (ρ q.1) (γ q.2) :=
      σ.injective (congrArg Prod.fst h)
    have hB : B (ρ p.1) (γ p.2) = B (ρ q.1) (γ q.2) :=
      τ.injective (congrArg Prod.snd h)
    have hpq : (ρ p.1, γ p.2) = (ρ q.1, γ q.2) := hinj (Prod.ext hA hB)
    exact Prod.ext (ρ.injective (congrArg Prod.fst hpq))
      (γ.injective (congrArg Prod.snd hpq))
