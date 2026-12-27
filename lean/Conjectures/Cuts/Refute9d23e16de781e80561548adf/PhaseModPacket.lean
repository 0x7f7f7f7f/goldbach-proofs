import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModProduct
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpTailParams
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseBudgetFirst
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupBuild27

open Real

namespace P61.Base.Seed.First
noncomputable section

open Packet PhaseBudget

variable {B : Base} {j : ℕ} {T τ : ℝ} {H₀ : ℕ → ℝ → ℝ} {A : ℕ → ℝ}
  {g : ℕ × ℤ → ℝ → ℂ} {G : ℕ × ℤ → ℝ} {i t : ℕ × ℤ}

theorem packet_widths (B : Base) (τ : ℝ) :
    7*π/τ^2 ≤ (19/2)*π/τ^2 ∧
    B.q * largeWidth τ ≤ (19/2)*π/τ^2 ∧
    B.q * ((19/2)*π/τ^2) ≤ 7*π/τ^2 := by
  unfold largeWidth
  rw [← mul_div_assoc, ← mul_div_assoc]
  have h := mul_le_mul_of_nonneg_right B.hq₂ Real.pi_pos.le
  refine ⟨?_, ?_, ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ (sq_nonneg τ) <;> linarith only [h, Real.pi_pos]

theorem packet_product (hf : FourierData B j) (ht : 0 < τ)
    (hH : errorScale ≤ 7*π/τ^2) (hs : (errorScale/(7*π/τ^2))*waveCost ≤ margin/2)
    (hT : 1 ≤ T) (hM : waveCost ≤ T) (hd : 2/margin ≤ T) (hr : 8*T ≤ B.α)
    (s : SmallBlocks H₀ margin 0.0001 A)
    (hh : ∀ n, gevrey (largeWidth τ) (fun y => (H₀ n y : ℂ)) (A n))
    (hg : gevrey (7*π/τ^2) (g i) (G i)) (hsu : ∀ y, g i y ≠ 0 → |y| ≤ 1/2) :
    ProductEstimate (B.alternating (corrected B j) (kernel B (corrected B j)) H₀) τ g G i t
      (4*(8*π*T)*(1+(7*π/τ^2))*B.α⁻¹) ((2*π+2*(8*π*T))*T^2) (4*T*B.α⁻¹) := by
  have hv : realGevrey errorScale (corrected B j) waveCost :=
    hf.density.mono (le_max_left _ _)
  have hp (a : Bool) : realGevrey errorScale (kernel B (corrected B j) a) waveCost :=
    (hf.prob a).mono (le_max_right _ _)
  have hl : 0 < 7*π/τ^2 := by positivity
  obtain ⟨h₁, h₂, h₃⟩ := packet_widths B τ
  have hs' : (errorScale/((19/2)*π/τ^2))*waveCost ≤ margin/2 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left errorScale_pos.le hl h₁)
      waveCost_pos.le).trans hs
  have hK := hf.prepared.initial.factorBounds s hv hp hh (hH.trans h₁) h₂ hs' hT hM
  have hr' : 4*T*B.α⁻¹ ≤ 1/2 := by
    rw [mul_inv_le_iff₀ B.alpha_pos]
    linarith only [hr]
  intro k u b d
  exact hf.prepared.initial.packet_of_factors (t := t) s hv hp hH hs hM hd hK hr' h₃ hg hsu u b d

end
end P61.Base.Seed.First
