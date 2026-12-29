import Conjectures.TriangleLogSaving.Ec03.QLayer
import Conjectures.TriangleLogSaving.Ec03.QWindow

open Finset ArithmeticFunction Filter
noncomputable section
namespace EC03.Q

def debt (j : ℕ) : ℝ := 1/4 - 1/2^(j+2)
def fee (j : ℕ) : ℝ := 1/2^(j+3)

theorem debt_zero : debt 0 = 0 := by norm_num [debt]

theorem debt_le (j : ℕ) : debt j ≤ 1/4 :=
  sub_le_self _ (by positivity)

theorem debt_step (j : ℕ) : debt (j+1) = debt j + fee j := by
  unfold debt fee
  rw [show j+1+2 = (j+2)+1 by omega, show j+3 = (j+2)+1 by omega, pow_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

def factor (j : ℕ) : ℝ := 2^(1999*j)

theorem factor_step (j : ℕ) : factor (j+1) = factor j * 2^1999 := by
  rw [factor, factor, Nat.mul_succ, pow_add]

theorem factor_nn (j : ℕ) : 0 ≤ factor j := by unfold factor; positivity

theorem price (j : ℕ) : 4 * factor (j+1) * width j ≤ fee j := by
  have hr (x y : ℝ) : 4*x*10000*y = 40000*(x*y) := by ring
  rw [width, fee, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = 40000 * ( (2:ℝ)^(1999*(j+1)) * 2^(j+3)) := hr _ _
    _ ≤ 2^16 * ( (2:ℝ)^(1999*(j+1)) * 2^(j+3)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

def bill (R : ℕ) (S T : Parts) : ℝ :=
  ∑ p ∈ T, ((collisions R (S ∪ T.erase p) p).card:ℝ)

theorem weighted_bill {U j : ℕ} {S : Parts} (hu : 1 ≤ U)
    (hS : Pr S) (hc : S.card = 1999*j) (hr : Rich (boxP U j)) :
    2 * (∑ T ∈ (boxP U j).powersetCard 1999, wt T * bill (2^U) S T) ≤
      layer (boxP U j) 1999 * (fee j * factor (j+1)) := by
  let P := boxP U j
  let f (T : Parts) (p : ℕ) : ℝ := (collisions (2^U) (S ∪ T) p).card
  let A := factor (j+1) * factor (j+1) * width j
  have hf (T : Parts) (ht : T ∈ P.powersetCard 1998) :
      (∑ p ∈ P \ T, (p:ℝ)⁻¹ * f T p) ≤ A := by
    obtain ⟨hp,hk⟩ := mem_powersetCard.mp ht
    have h : Pr (S ∪ T) := by
      intro p h
      exact (mem_union.mp h).elim (hS p) ((box_prime U j).sub hp p)
    have hb : (2:ℝ)^(S ∪ T).card ≤ factor (j+1) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      exact (card_union_le _ _).trans (by omega)
    have hw := width_nonneg j
    refine (sum_le_sum_of_subset_of_nonneg (show P \ T ⊆ P from sdiff_subset)
      (fun p _ _ => by unfold f; positivity)).trans ?_
    refine (collision_sum hu j h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hb hb (by positivity) (factor_nn _)) hw
  have he := sum_erase P 1998 f
  change (∑ T ∈ P.powersetCard 1999, wt T * bill (2^U) S T) = _ at he
  rw [he]
  have hsum : (∑ T ∈ P.powersetCard 1998, wt T * ∑ p ∈ P \ T, (p:ℝ)⁻¹ * f T p) ≤
      layer P 1998 * A := by
    rw [layer, Finset.sum_mul]
    exact sum_le_sum fun T ht => mul_le_mul_of_nonneg_left (hf T ht) (wt_nonneg _)
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg (factor_nn _) (factor_nn _)) (width_nonneg _)
  calc
    _ ≤ 2 * ((2 * layer P 1999) * A) :=
      mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hr.prev ha)) (by norm_num)
    _ = layer P 1999 * (4 * factor (j+1) * width j * factor (j+1)) := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (price j)
      (factor_nn _)) (layer_nonneg _ _)

end EC03.Q
