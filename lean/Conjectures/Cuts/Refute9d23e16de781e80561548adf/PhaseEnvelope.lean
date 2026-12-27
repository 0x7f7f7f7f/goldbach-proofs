import Conjectures.Cuts.Refute9d23e16de781e80561548adf.FourPhaseBlocks

open Finset ComplexConjugate

namespace P61.Base
noncomputable section

structure PhaseEnvelope (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ)
    (E : Finset (ℕ × ℤ)) (T : ℕ × ℤ → ℝ) (L : ℕ) : Prop where
  pos : ∀ i ∈ E, 0 < T i
  even : ∀ i ∈ E, T (barFreq i) = T i
  initial : ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ ≤ T i / 3
  remainder : ∀ s : ℕ × ℤ → ℂ, (∀ i ∈ E, FourPhase.Axis (s i)) →
    (∀ i ∈ E, s (barFreq i) = conj (s i)) →
    ∃ H A, SmallBlocks H δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p H L i - B.blockCoeff v p 0 L i - T i • s i‖ ≤ T i / 3

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {δ κ : ℝ}
  {E : Finset (ℕ × ℤ)} {T : ℕ × ℤ → ℝ} {L : ℕ}

theorem PhaseEnvelope.rescale (h : B.PhaseEnvelope v p δ κ E T L) {R : ℝ}
    (hr : 0 < R) (ht : ∀ i ∈ E, T i ≤ R) :
    B.PhaseBlockEstimate v p δ κ E (fun i => R / T i) R L := by
  have mul {i} (hi : i ∈ E) {a : ℝ} (ha : a ≤ T i / 3) :
      a * (R / T i) ≤ R / 3 := by
    have hp := h.pos i hi
    calc
      _ ≤ T i / 3 * (R / T i) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by field_simp
  refine ⟨hr, fun i hi => (one_le_div (h.pos i hi)).mpr (ht i hi),
    fun i hi => by rw [h.even i hi], fun i hi => mul hi (h.initial i hi), ?_⟩
  intro s ha hc
  obtain ⟨H, A, hs, he⟩ := h.remainder s ha hc
  refine ⟨H, A, hs, ?_⟩
  intro i hi
  have hp := h.pos i hi
  have heq : R / (R / T i) = T i := by field_simp
  rw [heq]
  exact mul hi (he i hi)

theorem PhaseEnvelope.toEstimate (h : B.PhaseEnvelope v p δ κ E T L) :
    ∃ W R, B.PhaseBlockEstimate v p δ κ E W R L := by
  have hn : ∀ i ∈ E, 0 ≤ T i := fun i hi => (h.pos i hi).le
  let R := 1 + ∑ i ∈ E, T i
  have hr : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg hn)
  refine ⟨_, _, h.rescale hr ?_⟩
  intro i hi
  exact (single_le_sum hn hi).trans (le_add_of_nonneg_left zero_le_one)

def PhaseEnvelopes (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ) : Prop :=
  ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ T, B.PhaseEnvelope v p δ κ E T L

theorem PhaseEnvelopes.estimates (h : B.PhaseEnvelopes v p δ κ) :
    B.PhaseBlockEstimates v p δ κ := by
  intro E hE hv hb L₀
  obtain ⟨L, hL, T, he⟩ := h E hE hv hb L₀
  exact ⟨L, hL, he.toEstimate⟩

theorem PhaseEnvelopes.densityLaws (h : B.PhaseEnvelopes v p δ κ)
    (h₀ : B.Initial v p δ κ) : B.DensityLaws := h.estimates.densityLaws h₀

end
end P61.Base
