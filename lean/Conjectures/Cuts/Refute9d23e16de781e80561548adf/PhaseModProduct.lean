import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModFactors
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModPrefix
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModResponse
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupAtom27

open Real

namespace P61.Base
noncomputable section

open Seed Packet

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {δ κ T H J M τ : ℝ}
  {W : ℕ → ℝ → ℝ} {A : ℕ → ℝ}
  {g : ℕ × ℤ → ℝ → ℂ} {G : ℕ × ℤ → ℝ} {i t : ℕ × ℤ}

theorem Initial.packet_of_factors (h : B.Initial v p δ κ)
    (s : SmallBlocks W δ κ A)
    (hv : realGevrey H v M) (hp : ∀ a, realGevrey H (p a) M)
    (hH : H ≤ 7*π/τ^2) (hs : (H/(7*π/τ^2))*M ≤ δ/2) (hM : M ≤ T) (hc : 2/δ ≤ T)
    (hf : (B.alternating v p W).FactorBounds (gevrey J) T)
    (hr : 4*T*B.α⁻¹ ≤ 1/2) (hJ : B.q*J ≤ 7*π/τ^2)
    (hg : gevrey (7*π/τ^2) (g i) (G i)) (hsu : ∀ y, g i y ≠ 0 → |y| ≤ 1/2) :
    ProductEstimate (B.alternating v p W) τ g G i t
      (4*(8*π*T)*(1+(7*π/τ^2))*B.α⁻¹) ((2*π+2*(8*π*T))*T^2) (4*T*B.α⁻¹) := by
  let D := B.alternating v p W
  have hd : D.Deletes := h.deletes (s.correction B h.δpos h.κpos)
  intro k u b d
  by_cases hk : k = 0
  · subst k
    have he : amplitude D (g i) u b (interior B τ i) d t =
        fun y => g i y * (D.response 0 (interior B τ i) d t y -
          D.response 0 (interior B τ i) d t 0) := by
      funext y
      by_cases hy : g i y = 0
      · simp only [amplitude, hy, zero_mul]
      · simp only [amplitude, center, ite_true, D, List.ofFn_zero,
          h.prefixWeight_nil W b (hsu y hy), Complex.ofReal_one, one_mul]
    have hz := (hf.response_centered hd hr hJ hg hsu 0 (interior B τ i) d t).mono_parameter
      (B.le_prefix_width hg.pos 0)
    rw [he]
    apply hz.mono
    simp only [gain, cost, ite_true, Nat.zero_add]
    exact le_of_eq (by ring)
  · have h₁ := h.prefix_gevrey hv hp hg hsu hH hs hM hc W (List.ofFn u) b
    rw [List.length_ofFn] at h₁
    have h₂ := (hf.response_gevrey hd hr hJ k (interior B τ i) d t).mono_parameter
      (B.le_prefix_width hg.pos k)
    have he : amplitude D (g i) u b (interior B τ i) d t =
        fun y => (g i y * (D.prefixWeight (List.ofFn u) b y : ℂ)) *
          D.response k (interior B τ i) d t y := by
      funext y
      rw [amplitude, center, ite_eq_right hk, sub_zero, mul_assoc]
    rw [he]
    apply (h₁.mul h₂).mono
    simp only [gain, cost, ite_eq_right hk, mul_one]
    rw [show 4*T*B.α⁻¹/2 = 2*T*B.α⁻¹ by ring, mul_pow (2*T) B.α⁻¹]
    exact le_of_eq (by ring)

end
end P61.Base
