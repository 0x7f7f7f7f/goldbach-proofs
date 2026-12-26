import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_01Clutch

/- SPDX-License-Identifier: Apache-2.0
   Constructor signatures from ClosureUpperAirBudgetV1.AbLedgerAirIfaces,
   based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   The consumer supplies just the public record constructors. No record
   is redeclared here. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.PatchUpperBalletAirV4.Air (airspace)

/-- All the data of the provide field, including the conditional second color.
    The witnesses for fuel and overhead are G.charge and 1. -/
def provision (e : SeedEc.Env) : Prop :=
  ∀ G : Gear (e.r : ℝ),
    ∃ (R : Tracks (airspace e) e.θ) (fuel overhead K : ℝ),
      0 ≤ fuel ∧ 0 ≤ overhead ∧
      (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
        L.Legal (airspace e) →
        (∃ scores, ledgerFields L G R clear K scores) ∧
        ((L.d.rank = true → e.flip = clear) →
          ∃ scores, ledgerFields L G R e.flip K scores))

/-- Plug in the consuming module's LedgerCert, LedgerCert.mk and AirClutchFamily.mk. -/
theorem pack_provision (e : SeedEc.Env) (h : provision e)
    (Cert : ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
      {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ},
      Gear r → Tracks S θ → Color → ℝ → (I × Bool → Reg L.d → ℝ) → Prop)
    (mkCert : ∀ {I E : Type} [Fintype I] [Fintype E] {L : Layout I E}
      {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
      {G : Gear r} {R : Tracks S θ} {χ : Color} {K : ℝ}
      {scores : I × Bool → Reg L.d → ℝ},
      (∀ i : I × Bool, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) →
      (∀ i : I × Bool, let q := L.slot i
        buy q * scores i none ≤
          G.charge * rush L.d none + K * (blemish q + buy q * loss q L.d) -
            recipeEdge L.d G * q.mass) →
      (∀ j : Run L.d,
        tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scores i (some j)) ≤
          G.charge * rush L.d (some j) + pulse L.d (some j) * (K * layoutBlemish L) +
            load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ)) →
      Cert L G R χ K scores)
    {Family : Prop}
    (mkFamily : (∀ G : Gear (e.r : ℝ),
      ∃ (R : Tracks (airspace e) e.θ) (fuel overhead K : ℝ),
        0 ≤ fuel ∧ 0 ≤ overhead ∧
        (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
          L.Legal (airspace e) →
          (∃ scores, Cert L G R clear K scores) ∧
          ((L.d.rank = true → e.flip = clear) →
            ∃ scores, Cert L G R e.flip K scores))) → Family) :
    Family := by
  apply mkFamily
  intro G
  obtain ⟨R, f, o, k, hf, ho, book⟩ := h G
  refine ⟨R, f, o, k, hf, ho, ?_⟩
  intro I E fi fe L leg
  obtain ⟨u, v⟩ := book L leg
  constructor
  · obtain ⟨s, net, bank, pay⟩ := u
    exact ⟨s, mkCert net bank pay⟩
  · intro rank
    obtain ⟨s, net, bank, pay⟩ := v rank
    exact ⟨s, mkCert net bank pay⟩

/-- The provision quantifier has a genuine gear at every positive rank. -/
theorem env_gear (e : SeedEc.Env) : ∃ G : Gear (e.r : ℝ), G.charge < 4 * G.g := by
  have pos : 0 < (e.r : ℝ) := by exact_mod_cast e.r_pos
  obtain ⟨G, h⟩ := Gear.choose pos pos
  exact ⟨G, by linarith only [h]⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
