import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockSigned
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.MixTargets

open MeasureTheory Finset

namespace P61.Base
noncomputable section

structure SmallBlocks (H : ℕ → ℝ → ℝ) (δ κ : ℝ) (A : ℕ → ℝ) : Prop where
  meas : ∀ n, Measurable (H n)
  support : ∀ n y, H n y ≠ 0 → |y| ≤ 1 / 2
  majorant : ∀ n y, |H n y| ≤ A n
  budget : ∀ n : ℕ, (∑ j ∈ range n, (2 / κ) ^ (j+1) * A (j+1)) ≤ κ * δ / 2

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {H : ℕ → ℝ → ℝ}
  {δ κ : ℝ} {A : ℕ → ℝ}

theorem SmallBlocks.correction (s : SmallBlocks H δ κ A) (B : Base)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    B.Correction H δ κ (fun n => A n / (κ ^ (n+1) * δ)) where
  meas := s.meas
  support := s.support
  nonneg n := div_nonneg ((abs_nonneg _).trans (s.majorant n 0)) (by positivity)
  budget n := by
    have he (j : ℕ) : A j / (κ ^ (j+1) * δ) * 2 ^ j = ((2 / κ) ^ j * A j) / (κ * δ) := by
      rw [div_pow, pow_succ]
      field_simp
    simp only [he, ← sum_div]
    rw [div_le_iff₀ (by positivity : 0 < κ * δ)]
    linarith [s.budget n]
  size n y := by
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity : κ ^ (n+1) * δ ≠ 0)]
    exact (mul_le_of_le_one_left (abs_nonneg _) B.q_lt_one.le).trans (s.majorant n y)

theorem Initial.consistent_of_small (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (Q : ℕ) : B.Consistent (B.alternating v p H).density Q :=
  h.consistent (s.correction B h.δpos h.κpos) Q

def blockCoeff (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (H : ℕ → ℝ → ℝ)
    (L : ℕ) (i : ℕ × ℤ) : ℂ :=
  B.coeff (B.alternating v p H).density L i

structure BlockEstimate (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ)
    (E : Finset (ℕ × ℤ)) (W : ℕ × ℤ → ℝ) (R : ℝ) (L : ℕ) : Prop where
  radius : 0 < R
  weight : ∀ i ∈ E, 1 ≤ W i
  initial : ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ * W i ≤ R / 3
  remainder : ∀ a, InBall E W R a → ∃ H A, SmallBlocks H δ κ A ∧
    ∀ i ∈ E, ‖B.blockCoeff v p H L i - B.blockCoeff v p 0 L i - a i‖ * W i ≤ R / 3

theorem BlockEstimate.realizes {E W R L Q} (h : B.BlockEstimate v p δ κ E W R L)
    (h₀ : B.Initial v p δ κ) (hL : L ≤ Q) : B.Realizes E W R L Q := by
  apply Realizes.of_remainder h.radius h.weight hL _ h.initial
  intro a ha
  obtain ⟨H, A, hs, he⟩ := h.remainder a ha
  exact ⟨_, h₀.consistent_of_small hs Q, he⟩

def BlockEstimates (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ) : Prop :=
  ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ W R, B.BlockEstimate v p δ κ E W R L

theorem BlockEstimates.targetLaws (h : B.BlockEstimates v p δ κ) (h₀ : B.Initial v p δ κ) :
    B.TargetLaws := by
  intro E hE hv hb L₀
  obtain ⟨L, hL, W, R, hw⟩ := h E hE hv hb L₀
  exact ⟨L, hL, fun _ hQ => ⟨W, R, hw.realizes h₀ hQ⟩⟩

theorem BlockEstimates.densityLaws (h : B.BlockEstimates v p δ κ) (h₀ : B.Initial v p δ κ) :
    B.DensityLaws :=
  (h.targetLaws h₀).densityLaws

end
end P61.Base
