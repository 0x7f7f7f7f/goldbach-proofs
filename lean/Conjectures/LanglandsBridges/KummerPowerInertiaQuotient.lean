import Conjectures.LanglandsBridges.KummerPowerInertiaQuotient.Irr
import Conjectures.LanglandsBridges.KummerPowerInertiaQuotient.Act
import Conjectures.LanglandsBridges.KummerPowerInertiaQuotient.Character

theorem Conjectures.LanglandsBridges.KummerPowerInertiaQuotient : (by
  classical
  exact
    ∀ (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      (p m r : ℕ) [Fact p.Prime] [CharP K p]
      (v : Kˣ →* Multiplicative ℤ) (t : Kˣ) (ζ : K),
      0 < m → Nat.Coprime m p → IsPrimitiveRoot ζ m →
      Multiplicative.toAdd (v t) = 1 →
      let d : ℕ := m * p ^ r
      Irreducible ((Polynomial.X : Polynomial K) ^ d - Polynomial.C (t : K)) ∧
      Nat.card (rootsOfUnity m K) = m ∧
      ∃! χ : (Ω ≃ₐ[K] Ω) →* (rootsOfUnity m K),
        Function.Surjective χ ∧
        IsOpen {σ : Ω ≃ₐ[K] Ω | χ σ = 1} ∧
        ∀ u : Ω, u ^ d = algebraMap K Ω (t : K) →
          ∀ σ : Ω ≃ₐ[K] Ω,
            σ u = algebraMap K Ω ((χ σ : Kˣ) : K) * u ∧
            (χ σ = 1 ↔ σ (u ^ (p ^ r)) = u ^ (p ^ r))) := by
  intro K Ω _ _ _ _ p m r _ _ v t ζ hm _ hz hv d
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : 0 < d := Nat.mul_pos hm (pow_pos hp _)
  let : NeZero m := ⟨hm.ne'⟩
  have hi := InQuot.irr v t hv d hd
  obtain ⟨⟨u,hu⟩,act⟩ := InQuot.orbit (Ω := Ω) d t hd hi
  exact ⟨hi,hz.card_rootsOfUnity,InQuot.charExists p m r t ζ hm hz u hu (act u · hu)⟩
