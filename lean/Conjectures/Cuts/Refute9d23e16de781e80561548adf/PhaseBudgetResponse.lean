import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real ComplexConjugate

namespace P61.Base.PhaseBudget.Params
noncomputable section

variable (P : Params) {B : Base} {L : ℕ} {E : Finset (ℕ × ℤ)}
    {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {δ κ : ℝ}

theorem axis_inBall (B : Base) (s : ℕ × ℤ → ℂ)
    (ha : ∀ i ∈ E, FourPhase.Axis (s i))
    (hc : ∀ i ∈ E, s (barFreq i) = conj (s i)) :
    InBall E (P.weight B) (P.radius B) (fun i => P.target B i • s i) := by
  constructor
  · intro i hi
    dsimp only
    rw [hc i hi, target, target, P.weight_bar]
    apply Complex.ext <;> simp
  · intro i hi
    have hs : ‖s i‖ = 1 := by
      rcases ha i hi with h | h | h | h <;> simp [h]
    have hw := zero_lt_one.trans_le (P.weight_ge B i)
    rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos (P.target_pos B i),
      target, div_mul_cancel₀ _ hw.ne']

theorem rpow_le (B : Base) :
    P.D * P.radius B * (B.α⁻¹) ^ (15 / 16 : ℝ) ≤ P.D * √(B.α⁻¹) * P.radius B := by
  have h : (B.α⁻¹) ^ (15 / 16 : ℝ) ≤ √(B.α⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge B.r_pos B.r_lt_one.le (by norm_num)
  rw [mul_right_comm P.D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h P.Dnonneg) (P.radius_pos B).le

def BallAt (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ)
    (E : Finset (ℕ × ℤ)) (L : ℕ) : Prop :=
  ∀ a, InBall E (P.weight B) (P.radius B) a →
    ∃ G A, SmallBlocks G δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p G L i - B.blockCoeff v p 0 L i - a i‖ * P.weight B i ≤
        P.D * P.radius B * (B.α⁻¹) ^ (15 / 16 : ℝ)

theorem response_of_ball (h : P.BallAt B v p δ κ E L) :
    P.ResponseAt B v p δ κ E L := by
  intro s ha hc
  obtain ⟨G, A, hg, he⟩ := h _ (P.axis_inBall B s ha hc)
  exact ⟨G, A, hg, fun i hi => (he i hi).trans (P.rpow_le B)⟩

theorem responses_of_balls
    (h : ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) →
      (∀ i ∈ E, barFreq i ∈ E) → ∃ L₁, ∀ L ≥ L₁, P.BallAt B v p δ κ E L) :
    P.Responses B v p δ κ := by
  intro E hE hv hb L₀
  obtain ⟨L₁, he⟩ := h E hE hv hb
  exact ⟨max (max L₀ 2) L₁, le_max_left _ _,
    P.response_of_ball (he _ (le_max_right _ _))⟩

theorem block_of_ball (hB : P.cutoff ≤ B.α) (hv : ∀ i ∈ E, B.Valid i)
    (hm : ∀ i ∈ E, SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖)
    (hr : P.BallAt B v p δ κ E L) :
    B.BlockEstimate v p δ κ E (P.weight B) (P.radius B) L := by
  refine ⟨P.radius_pos B, fun i _ => P.weight_ge B i,
    fun i hi => P.initial hB (hv i hi) (hm i hi), ?_⟩
  intro a ha
  obtain ⟨G, A, hg, he⟩ := hr a ha
  exact ⟨G, A, hg, fun i hi => (he i hi).trans ((P.rpow_le B).trans (P.error_le hB))⟩

end
end P61.Base.PhaseBudget.Params
