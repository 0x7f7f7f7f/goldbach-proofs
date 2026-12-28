import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

import Conjectures.Bsd.ClosureHwLegalStepPrimeLowSlotBankCapFloorControlledCharge

theorem Conjectures.Bsd.ClosureHwLegalStepLowSlotIntrinsicBoundCharge : (∀ {I E : Type} [Fintype I] [Fintype E] [Nonempty I] (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (χ : Conjectures.Bsd.SeedTests.Window.Color) (T : Finset Nat.Primes) (δ : ℝ) (Ξ : ℝ) (Ω : ℝ) (Φ : ℝ) {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), L.Legal S → (∀ a, (L.step a).q.1 ∈ T) → L.d.rank = true → |L.reward R χ| ≤ ∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ → (0 < δ) → (∀ i, δ ≤ (L.slot (i, false)).ℓ) → (∀ i, δ ≤ |(L.slot (i, false)).b|) → (0 ≤ Φ) → (∀ i, |(L.slot (i, false)).m| ≤ Φ * |(L.slot (i, false)).b|) → (∀ i, (L.slot (i, false)).ℓ ≤ Ω) → ((∑ i, |(L.slot (i, false)).b|) ≤ Ξ) → ((2 : ℝ) ≤ L.d.N) → (∀ p ∈ T, ∃ a, (L.step a).q.1 = p ∧ (L.step a).low.2 = false) → (∀ a b, (L.step a).low.2 = false → (L.step b).low.2 = false → (L.step a).low.1 = (L.step b).low.1 → (L.step a).q.1 = (L.step b).q.1) → 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass + (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ * ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤ (1 + Real.exp (-L.ret.gap / 2)) * G.g → ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| / (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤ (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) / (1 - Real.exp (-δ))) ∧ ((∑ i, |(L.slot (i, false)).m|) ≤ Φ * (∑ i, |(L.slot (i, false)).b|)) ∧ ((Fintype.card I : ℝ) ≤ (∑ i, |(L.slot (i, false)).b|) / δ) ∧ ((T.card : ℝ) ≤ (∑ i, |(L.slot (i, false)).b|) / δ) ∧ (∃ f : Nat.Primes → I, Set.InjOn f ↑T) ∧ (∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ ≤ 24 * (Φ * (∑ i, |(L.slot (i, false)).b|)) * (∑ i, |(L.slot (i, false)).b|) * (((∑ i, |(L.slot (i, false)).b|) / δ) * (2 * ((∑ i, |(L.slot (i, false)).b|) / δ) - 1)) * ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) / (1 - Real.exp (-δ))) * L.mass) ∧ (L.cover + |L.reward R χ| ≤ L.debit G) ∧ (L.reward R χ - L.cover ≤ L.debit G) ∧ 0 ≤ L.cover ∧ ((∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) ≤ Ω * (∑ i, |(L.slot (i, false)).b|)) ∧ (0 ≤ Φ) ∧ (∀ i, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ i, δ ≤ |(L.slot (i, false)).b|) ∧ (∀ i, |(L.slot (i, false)).m| ≤ Φ * |(L.slot (i, false)).b|) ∧ (∃ μ ρ β : ℝ, 0 < μ ∧ (∀ i, μ ≤ (L.slot (i, false)).ℓ) ∧ 0 ≤ ρ ∧ (∀ i, |(L.slot (i, false)).m| ≤ ρ * |(L.slot (i, false)).b|) ∧ 0 < β ∧ (∀ i, β ≤ |(L.slot (i, false)).b|) ∧ ρ ≤ Φ ∧ δ ≤ β ∧ δ ≤ μ) ∧ ((∑ i, |(L.slot (i, false)).b|) ≤ Ξ) ∧ (∃ u v y z : ℝ, u ≤ L.ret.gap ∧ L.ret.gap ≤ v ∧ (L.ret.p.val : ℝ) ≤ y ∧ L.mass ≤ z ∧ u ≤ v ∧ 0 ≤ y ∧ 0 ≤ z ∧ 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ * ((Ω * Ξ) / (1 - Real.exp (-δ))) * z + (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ * ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤ (1 + Real.exp (-v / 2)) * G.g) ∧ ((2 : ℝ) ≤ L.d.N) ∧ (0 ≤ G.g)) := by
  intro I E iI iE hI S θ R L χ T δ Ξ Ω Φ r G hL hT hrank hR
    hδ hlo hb hΦ hm hΩ hΞ hN hhit hinj hbudget
  have hm0 : 0 ≤ L.mass := by
    apply Finset.sum_nonneg
    intro j _
    apply MeasureTheory.integral_nonneg
    exact fun x => mul_nonneg (L.slot j).weight.le (Real.exp_pos _).le
  have hge : G.g ≤ (2 - 2 / L.d.N) * G.g := by
    have hh : (1:ℝ) ≤ 2 - 2 / L.d.N := by
      have := (div_le_one (by linarith : 0 < (L.d.N : ℝ))).mpr hN
      linarith
    exact le_mul_of_one_le_left G.hg.le hh
  have hbudget' :
      2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-δ))) * L.mass +
      (1 + Real.exp (-L.ret.gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / δ) * (2 * (Ξ / δ) - 1)) * ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) := by
    exact hbudget.trans (mul_le_mul_of_nonneg_left hge (by positivity))
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩ :=
    Conjectures.Bsd.ClosureHwLegalStepPrimeLowSlotBankCapFloorControlledCharge
      S θ R L χ T δ Φ δ Ω Φ δ Ξ δ G hL hT hrank hR hδ hlo hΦ hm hδ hb
      hΩ le_rfl hδ le_rfl hΞ
      hδ (le_refl δ) (le_refl δ) hhit hinj hbudget'
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,?_,hΦ,hlo,hb,hm,⟨δ,Φ,δ,hδ,hlo,hΦ,hm,hδ,hb,le_rfl,le_rfl,le_rfl⟩,hΞ,⟨L.ret.gap,L.ret.gap,_,L.mass,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,by positivity,hm0,hbudget⟩,hN,G.hg.le⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_pos (hδ.trans_le (hlo j)), mul_comm Ω]
  exact mul_le_mul_of_nonneg_left (hΩ j) (abs_nonneg _)
