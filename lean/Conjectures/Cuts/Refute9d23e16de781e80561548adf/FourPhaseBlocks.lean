import Conjectures.Cuts.Refute9d23e16de781e80561548adf.FourPhase
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockCoefficients

open Finset ComplexConjugate

namespace P61.Base
noncomputable section

structure PhaseBlockEstimate (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ)
    (E : Finset (ℕ × ℤ)) (W : ℕ × ℤ → ℝ) (R : ℝ) (L : ℕ) : Prop where
  radius : 0 < R
  weight : ∀ i ∈ E, 1 ≤ W i
  even : ∀ i ∈ E, W (barFreq i) = W i
  initial : ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ * W i ≤ R / 3
  remainder : ∀ s : ℕ × ℤ → ℂ, (∀ i ∈ E, FourPhase.Axis (s i)) →
    (∀ i ∈ E, s (barFreq i) = conj (s i)) →
    ∃ H A, SmallBlocks H δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p H L i - B.blockCoeff v p 0 L i - (R / W i) • s i‖ * W i ≤ R / 3

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {δ κ R : ℝ}
  {E : Finset (ℕ × ℤ)} {W : ℕ × ℤ → ℝ} {L Q : ℕ}

theorem PhaseBlockEstimate.one (h : B.PhaseBlockEstimate v p δ κ E W R L)
    (h₀ : B.Initial v p δ κ) (s : ℕ × ℤ → ℂ) (ha : ∀ i ∈ E, FourPhase.Axis (s i))
    (hc : ∀ i ∈ E, s (barFreq i) = conj (s i)) :
    ∃ ρ : WordDensity, (∀ Q, B.Consistent ρ Q) ∧
      ∀ i ∈ E, ‖B.coeff ρ L i - (R / W i) • s i‖ * W i ≤ 2 / 3 * R := by
  obtain ⟨H, A, hs, he⟩ := h.remainder s ha hc
  exact h₀.realize_one (a := fun i => (R / W i) • s i) hs
    (fun i hi => zero_le_one.trans (h.weight i hi)) h.initial he

theorem PhaseBlockEstimate.realizes (h : B.PhaseBlockEstimate v p δ κ E W R L)
    (h₀ : B.Initial v p δ κ) (hL : L ≤ Q) : B.PhaseRealizes E W R L Q := by
  refine ⟨h.radius, h.weight, h.even, hL, ?_⟩
  intro s ha hc
  obtain ⟨ρ, hρ, he⟩ := h.one h₀ s ha hc
  exact ⟨ρ, hρ Q, he⟩

def PhaseBlockEstimates (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ) : Prop :=
  ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ W R, B.PhaseBlockEstimate v p δ κ E W R L

theorem PhaseBlockEstimates.phaseLaws (h : B.PhaseBlockEstimates v p δ κ)
    (h₀ : B.Initial v p δ κ) : B.PhaseLaws := by
  intro E hE hv hb L₀
  obtain ⟨L, hL, W, R, he⟩ := h E hE hv hb L₀
  exact ⟨L, hL, W, R, fun _ hQ => he.realizes h₀ hQ⟩

theorem PhaseBlockEstimates.densityLaws (h : B.PhaseBlockEstimates v p δ κ)
    (h₀ : B.Initial v p δ κ) : B.DensityLaws :=
  (h.phaseLaws h₀).densityLaws

end
end P61.Base
