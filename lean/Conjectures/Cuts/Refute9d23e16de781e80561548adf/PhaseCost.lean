import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupAtom27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftCost27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseBudgetResponse

open Real

namespace P61.Base.PhaseCost
noncomputable section

open PhaseBudget

def errorFactor (τ U T c₀ c₁ : ℝ) : ℝ :=
  2 * π + Packet.transfer τ * U * Packet.fourierLoss * (16 * c₀ + 128 * c₁ * T)

structure Plan (P : Params) (δ κ T c₀ c₁ : ℝ) where
  U : ℝ
  one_le : 1 ≤ U
  δpos : 0 < δ
  κpos : 0 < κ
  Tnonneg : 0 ≤ T
  zero_nonneg : 0 ≤ c₀
  tail_nonneg : 0 ≤ c₁
  width : 24 ≤ 7 * π / P.τ ^ 2
  envelope : ∀ (B : Base) (i : ℕ × ℤ), B.Valid i →
    B.mass i ^ 5 * (ShiftHat.cost B i * ShiftHat.bumpCost) ≤
      U * exp (√(Packet.scale B P.τ i) / 4)
  β_le : P.β ≤ 1
  budget : 24 * (2 / κ) * U * P.β ≤ κ * δ / 2
  error : errorFactor P.τ U T c₀ c₁ ≤ P.D

namespace Plan

variable {H C τ δ κ T c₀ c₁ : ℝ} {P : Params} {B : Base}

theorem exists_plan (hh : 0 < H) (hc : 0 ≤ C) (ht : 0 < τ)
    (hr : τ ≤ (√H)⁻¹ / 2) (hw : 24 ≤ 7 * π / τ ^ 2)
    (hd : 0 < δ) (hk : 0 < κ) (hT : 0 ≤ T) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) :
    ∃ P : Params, P.H = H ∧ P.C = C ∧ P.τ = τ ∧ Nonempty (Plan P δ κ T c₀ c₁) := by
  obtain ⟨U, hu, hg⟩ := ShiftHat.cost_envelope ht
  have hU := zero_lt_one.trans_le hu
  let β := min 1 (κ * δ / 2 / (24 * (2 / κ) * U))
  have hb : 0 < β := by unfold β; positivity
  have hcost : 24 * (2 / κ) * U * β ≤ κ * δ / 2 :=
    (le_div_iff₀' (by positivity : 0 < 24 * (2 / κ) * U)).mp (min_le_right _ _)
  have he : 0 ≤ errorFactor τ U T c₀ c₁ := by
    have hl := Packet.transfer_pos τ
    have hf : 0 < Packet.fourierLoss := by norm_num [Packet.fourierLoss]
    unfold errorFactor
    positivity
  refine ⟨⟨H, C, τ, β, errorFactor τ U T c₀ c₁, hh, hc, ht, hr, hb, he⟩,
    rfl, rfl, rfl, ⟨⟨U, hu, hd, hk, hT, h₀, h₁, hw, hg, min_le_left _ _, hcost, le_rfl⟩⟩⟩

def threshold (_Q : Plan P δ κ T c₀ c₁) : ℝ :=
  max (max P.cutoff (ShiftHat.phaseThreshold P.τ)) (max (2 / κ) (8 * T))

variable (Q : Plan P δ κ T c₀ c₁)

theorem thresholds (hB : Q.threshold ≤ B.α) :
    (P.cutoff ≤ B.α ∧ ShiftHat.phaseThreshold P.τ ≤ B.α) ∧
    (2 / κ ≤ B.α ∧ 8 * T ≤ B.α) := by
  simpa only [threshold, max_le_iff] using hB

theorem upper_ratio (hB : Q.threshold ≤ B.α) : 4 * T * B.α⁻¹ ≤ 1 / 2 := by
  rw [mul_inv_le_iff₀ B.alpha_pos]
  linarith only [(Q.thresholds hB).2.2]

theorem last_phase (hB : Q.threshold ≤ B.α) (i : ℕ × ℤ) :
    |B.mu i| * B.α⁻¹ ^ (Packet.interior B P.τ i + 1) ≤ 1/4 :=
  ShiftHat.last_phase P.τpos B (Q.thresholds hB).1.2 i

theorem radius_cost (B : Base) :
    24 * (2 / κ) * B.α * Q.U * P.radius B ≤ κ * δ / 2 := by
  unfold Params.radius
  have ha := B.alpha_pos
  calc
    _ = 24 * (2 / κ) * Q.U * P.β := by field_simp
    _ ≤ _ := Q.budget

theorem gain (B : Base) : B.α⁻¹ * exp (log B.α / 16) = (B.α⁻¹) ^ (15 / 16 : ℝ) := by
  rw [Real.rpow_def_of_pos B.r_pos, Real.log_inv,
    show B.α⁻¹ = exp (-log B.α) by rw [exp_neg, exp_log B.alpha_pos], ← exp_add]
  congr 1
  ring

theorem remainder (B : Base) :
    P.radius B * (2 * π * B.α⁻¹) +
      16 * (Packet.multiplier B P.τ (P.radius B) Q.U * (c₀ * B.α⁻¹)) +
      32 * (Packet.multiplier B P.τ (P.radius B) Q.U * c₁) * (4 * T * B.α⁻¹) ≤
        P.D * P.radius B * (B.α⁻¹) ^ (15 / 16 : ℝ) := by
  have hR := P.radius_pos B
  have hr := B.r_pos
  have he : 1 ≤ exp (log B.α / 16) :=
    one_le_exp (div_nonneg (log_nonneg (by linarith [B.alpha_ge])) (by norm_num))
  rw [← gain]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Q.error hR.le) (by positivity))
  unfold errorFactor Packet.multiplier Packet.lossFactor
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * π * P.radius B * B.α⁻¹ by positivity)]

end Plan
end
end P61.Base.PhaseCost
