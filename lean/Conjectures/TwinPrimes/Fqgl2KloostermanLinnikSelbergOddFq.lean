import Mathlib
import Conjectures.TwinPrimes.Fqgl2KloostermanLinnikSelbergOddFq.FixedLevel

theorem Conjectures.TwinPrimes.Fqgl2KloostermanLinnikSelbergOddFq : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (Q₀ : Polynomial F),
      Odd (Fintype.card F) → ψ ≠ 1 → Q₀.Monic → 1 ≤ Q₀.natDegree →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      ∀ (a b : Polynomial F), a ≠ 0 → b ≠ 0 → IsCoprime Q₀ a →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ), Q₀.natDegree ≤ d →
          ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q₀ ∣ mkM d c),
            Kl (mkM d c) a b / (q ^ d : ℂ)‖ ≤
          C * q ^ (ε * (d : ℝ))) := by
  classical
  intro F _ _ ψ Q ho hψ hQ hr q mkV mkM resChar modInv Kl a b _ hb _ ε hε
  obtain ⟨C, hC, h⟩ := FixedLevelLS.bound ψ ho hψ hQ hr a hb hε
  refine ⟨C, hC, fun d _ => ?_⟩
  exact (congrArg norm (FixedLevelLS.entry_sum ψ Q a b d)).trans_le (h d)
