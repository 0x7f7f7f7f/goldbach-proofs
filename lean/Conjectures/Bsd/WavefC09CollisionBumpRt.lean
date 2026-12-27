import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09CollisionBumpRt :
    ((∀ {Bv : Conjectures.Bsd.SeedC07.EvalBase} {G : Conjectures.Bsd.SeedC07.QGroup} (R : Conjectures.Bsd.SeedC07.Rotation Bv G) (h : Conjectures.Bsd.LowerWaveFV1.Price G) (c : Conjectures.Bsd.LowerWaveFV1.Charge G), Conjectures.Bsd.LowerWaveFV1.CollisionLaw R h c → (∀ {U : Set (Conjectures.Bsd.SeedC07.Z G)}, U ∈ nhds (1 : Conjectures.Bsd.SeedC07.Z G) → ∃ P : Conjectures.Bsd.SeedC08.Profile G, P.Lsc ∧ P.support ⊆ U ∧ 0 < P 1 ∧ ∃ A : Conjectures.Bsd.SeedC04.Box, P ≤ A.profile ∧ c A P ≠ ⊤) ∧ ∀ {P Q : Conjectures.Bsd.SeedC08.Profile G}, P.Lsc → Q.Lsc → P ⊓ Q = 0 → ∀ {A : Conjectures.Bsd.SeedC04.Box}, Q ≤ A.profile → c A Q ≠ ⊤ → ∀ {w : ℝ}, (P + Q).mass < w → h w P ≠ ⊤ → ∀ T : Finset Bv.good, h w (P + Q) ≤ h w P + ↑(w * Q.comass : ℝ) + c A Q - ↑(∑ p ∈ T, Conjectures.Bsd.LowerWaveFV1.savings R P Q p)) ∧ (∀ {G : Conjectures.Bsd.SeedC07.QGroup} (h : Conjectures.Bsd.LowerWaveFV1.Price G), Conjectures.Bsd.LowerWaveFV1.ScalingLaw h → ∀ {P : Conjectures.Bsd.SeedC08.Profile G}, P.Lsc → ∀ {w : ℝ}, P.mass < w → ∀ y : Conjectures.Bsd.SeedC07.Z G, h w (P.weight (fun _ => Real.exp (-y.t / 2)) continuous_const (fun _ => (Real.exp_pos _).le)) = ↑y.R * h w P) ∧ (Conjectures.Bsd.LowerWaveFV1.C09EnergyTransferTheory ↔ (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {h k : Conjectures.Bsd.LowerWaveFV1.Price G} {a : ℕ}, (∀ w, ∀ {P : Conjectures.Bsd.SeedC08.Profile G}, P.Lsc → h w P = k w P) → (Conjectures.Bsd.LowerWaveFV1.ScalingLaw h → Conjectures.Bsd.LowerWaveFV1.PacketBound a h) → Conjectures.Bsd.LowerWaveFV1.ScalingLaw k → Conjectures.Bsd.LowerWaveFV1.PacketBound a k) ∧ Conjectures.Bsd.LowerWaveFV1.EnergyStatement) ∧ ∀ (hth : Conjectures.Bsd.LowerWaveFV1.C09EnergyTransferTheory) ⦃tr : Nat.Primes → ℤ⦄ ⦃a : ℕ⦄ ⦃G : Conjectures.Bsd.SeedC07.QGroup⦄ ⦃Bv : Conjectures.Bsd.SeedC07.EvalBase.{0}⦄ ⦃R : Conjectures.Bsd.SeedC07.Rotation Bv G⦄ ⦃h : Conjectures.Bsd.LowerWaveFV1.Price G⦄ ⦃c : Conjectures.Bsd.LowerWaveFV1.Charge G⦄, Conjectures.Bsd.LowerWaveFV1.RampLaw tr a → G.Full → R.Trace tr → Conjectures.Bsd.LowerWaveFV1.CollisionLaw R h c → Conjectures.Bsd.LowerWaveFV1.ScalingLaw h → Conjectures.Bsd.LowerWaveFV1.PacketBound a h) := by
  refine ⟨?_, ?_, Iff.rfl, ?_⟩
  · intro Bv G R h c hlaw
    refine ⟨fun hU => hlaw.bump hU, ?_⟩
    intro P Q hP hQ hd A ha hq w hw hfin T
    exact hlaw.collision hP hQ hd ha hq hw hfin T
  · intro G h hlaw P hP w hw y
    exact hlaw.rt hP hw y
  · intro hth tr a G Bv R h c hramp hfull htrace hcoll hscale
    exact hth.2 hramp hfull htrace hcoll hscale
