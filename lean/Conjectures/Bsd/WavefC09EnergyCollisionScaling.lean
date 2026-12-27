import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09EnergyCollisionScaling :
    ((∀ {Bv : Conjectures.Bsd.SeedC07.EvalBase} {G : Conjectures.Bsd.SeedC07.QGroup} (R : Conjectures.Bsd.SeedC07.Rotation Bv G) (h : Conjectures.Bsd.LowerWaveFV1.Price G) (c : Conjectures.Bsd.LowerWaveFV1.Charge G), Conjectures.Bsd.LowerWaveFV1.CollisionLaw R h c → (∀ {P Q : Conjectures.Bsd.SeedC08.Profile G}, P =ᵐ[Conjectures.Bsd.SeedC07.kappa G] Q → ∀ {w : ℝ}, 0 < w → h w P = h w Q) ∧ (∀ {w : ℝ}, 0 < w → h w 0 = 0) ∧ (∀ {P : Conjectures.Bsd.SeedC08.Profile G}, P.Lsc → ∀ {A : Conjectures.Bsd.SeedC04.Box}, P ≤ A.profile → Filter.Tendsto (fun w => h w P - ↑(w * P.comass : ℝ)) Filter.atTop (nhds (c A P))) ∧ (∀ A : Conjectures.Bsd.SeedC04.Box, LowerSemicontinuous (c A)) ∧ (∀ (A : Conjectures.Bsd.SeedC04.Box) (P Q : Conjectures.Bsd.SeedC08.Profile G), c A (P ⊔ Q) + c A (P ⊓ Q) ≤ c A P + c A Q) ∧ (∀ A : Conjectures.Bsd.SeedC04.Box, c A A.profile ≠ ⊤)) ∧ (∀ {G : Conjectures.Bsd.SeedC07.QGroup} (h : Conjectures.Bsd.LowerWaveFV1.Price G), Conjectures.Bsd.LowerWaveFV1.ScalingLaw h → (∀ {P : Conjectures.Bsd.SeedC08.Profile G}, P.Lsc → ∀ {w : ℝ}, P.mass < w → ↑((w - P.mass) * P.comass : ℝ) ≤ h w P) ∧ (∀ {P : Conjectures.Bsd.SeedC08.Profile G}, P.Lsc → ∀ {w : ℝ}, P.mass < w → ∀ {r : ℝ}, 0 < r → h (r * w) (P.scale r) = ↑(r ^ 2 : ℝ) * h w P)) ∧ (Conjectures.Bsd.LowerWaveFV1.EnergyStatement ↔ ∀ ⦃tr : Nat.Primes → ℤ⦄ ⦃a : ℕ⦄ ⦃G : Conjectures.Bsd.SeedC07.QGroup⦄ ⦃Bv : Conjectures.Bsd.SeedC07.EvalBase.{0}⦄ ⦃R : Conjectures.Bsd.SeedC07.Rotation Bv G⦄ ⦃h : Conjectures.Bsd.LowerWaveFV1.Price G⦄ ⦃c : Conjectures.Bsd.LowerWaveFV1.Charge G⦄, Conjectures.Bsd.LowerWaveFV1.RampLaw tr a → G.Full → R.Trace tr → Conjectures.Bsd.LowerWaveFV1.CollisionLaw R h c → Conjectures.Bsd.LowerWaveFV1.ScalingLaw h → Conjectures.Bsd.LowerWaveFV1.PacketBound a h) ∧ ∀ (tr : Nat.Primes → ℤ) (a : ℕ), Conjectures.Bsd.LowerWaveFV1.RampLaw tr a → 0 < a ∧ ∀ p : Nat.Primes, |(tr p : ℝ)| ≤ 2 * Real.sqrt p.val) := by
  refine ⟨?_, ?_, Iff.rfl, ?_⟩
  · intro Bv G R h c hlaw
    refine ⟨?_, ?_, ?_, fun A => hlaw.lsc A,
      fun A P Q => hlaw.lattice A P Q, fun A => hlaw.box A⟩
    · intro P Q heq w hw
      exact hlaw.ae heq hw
    · intro w hw
      exact hlaw.zero hw
    · intro P hP A hA
      exact hlaw.limit hP hA
  · intro G h hlaw
    refine ⟨?_, ?_⟩
    · intro P hP w hw
      exact hlaw.lower hP hw
    · intro P hP w hw r hr
      exact hlaw.scale hP hw hr
  · intro tr a hramp
    exact ⟨hramp.order_pos, fun p => hramp.hasse p⟩
