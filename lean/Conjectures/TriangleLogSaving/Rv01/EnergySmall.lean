import Conjectures.TriangleLogSaving.Rv01.EnergyRepeat

noncomputable section
namespace TriangleRv01.Energy
open Finset Real MeasureTheory
open scoped Classical
variable {c : Case} {u v y t : ℝ} {i : ℕ}

def sampleSq (m : Modes c) (y : ℝ) (i : ℕ) (t : ℝ) := ‖plain m (y+i*t)‖^2

lemma sampleSq_ct (m : Modes c) (y : ℝ) (i : ℕ) : Continuous (sampleSq m y i) :=
  ((plain_ct m).comp (continuous_const.add (continuous_const.mul continuous_id))).norm.pow 2

lemma future_ct (m : Modes c) (y : ℝ) : Continuous (future m y) :=
  continuous_finsetSum _ fun i _ => sampleSq_ct m y i

namespace Ready
variable (h : Ready c) (m : Modes c)
include h

lemma range_step (hy : y ∈ Set.Icc 0 (c.Y+c.Z)) (hi : i ∈ Icc 1 4) :
    c.Y ≤ y+i*(c.H/32) ∧ y+i*(c.H/32) ≤ y+i*(c.H/16) ∧ c.Z+(y+i*(c.H/16)) ≤ c.H := by
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have h2 : (i:ℝ) ≤ 4 := by exact_mod_cast (mem_Icc.mp hi).2
  have h3 := mul_le_mul_of_nonneg_right h1 h.H_pos.le
  have h4 := mul_le_mul_of_nonneg_right h2 h.H_pos.le
  constructor
  · linarith [hy.1,h.yh]
  constructor
  · linarith [h.H_pos]
  linarith [hy.2,h.zy,h.yh,h.zn]

lemma sampleSq_bound (hy : y ∈ Set.Icc 0 (c.Y+c.Z)) (hi : i ∈ Icc 1 4) :
    (∫ t in c.H/32..c.H/16, sampleSq m y i t) ≤ area m 0 := by
  have hp : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have hi0 : 0 < (i:ℝ) := zero_lt_one.trans_le hp
  obtain ⟨ha,hb,hc⟩ := h.range_step hy hi
  have he : (∫ z in y+i*(c.H/32)..y+i*(c.H/16), ‖plain m z‖^2) =
      ∫ z in y+i*(c.H/32)..y+i*(c.H/16), ‖m.value z‖^2 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hb] at hz
    dsimp only
    rw [value_plain m (by linarith [hz.2] : c.Z+z ≤ c.H)]
  have ht : (∫ z in y+i*(c.H/32)..y+i*(c.H/16), ‖m.value z‖^2) ≤ area m 0 := by
    rw [h.area_eq]
    exact intervalIntegral.integral_mono_interval ha hb (by linarith [h.zn])
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (sq_interval m (by linarith [h.Y_room]))
  unfold sampleSq
  rw [intervalIntegral.integral_comp_add_mul (fun z => ‖plain m z‖^2) hi0.ne' y,he,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left ht (inv_pos.mpr hi0).le).trans
    (mul_le_of_le_one_left (area_nonneg m 0) (inv_le_one_of_one_le₀ hp))

lemma future_bound (hy : y ∈ Set.Icc 0 (c.Y+c.Z)) :
    (∫ t in c.H/32..c.H/16, future m y t) ≤ 4*area m 0 := by
  change (∫ t in c.H/32..c.H/16, ∑ i ∈ Icc 1 4, sampleSq m y i t) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (sampleSq_ct m y i).intervalIntegrable _ _)]
  apply (sum_le_sum fun i hi => h.sampleSq_bound m hy hi).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  norm_num

lemma small_point (hy : y ∈ Set.Icc 0 (c.Y+c.Z)) :
    c.H * ‖m.value y‖^2 ≤ 128 * cost * area m 0 := by
  have hd : c.H/32 ≤ c.H/16 := by linarith [h.H_pos]
  have he : (∫ _ in c.H/32..c.H/16, ‖plain m y‖^2) ≤
      ∫ t in c.H/32..c.H/16, cost * future m y t := by
    apply intervalIntegral.integral_mono_on hd intervalIntegrable_const
      ((continuous_const.mul (future_ct m y)).intervalIntegrable _ _)
    intro t ht
    exact evasion m y (abs_le.mpr ⟨by linarith [ht.1,h.H_pos],by linarith [ht.2,h.H_pos]⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left (h.future_bound m hy) cost_pos.le)
  rw [value_plain m (by linarith [hy.2,h.zy,h.yh,h.zn] : c.Z+y ≤ c.H)]
  linarith

lemma small_price (hy : y ∈ Set.Icc 0 (c.Y+c.Z)) :
    ‖m.value y‖^2 ≤ (c.b.x*(1+m.energy c.Y 0)/4)/(1+c.Y) := by
  have hp : 0 < 1+c.Y := by linarith [h.Y_pos]
  have hh : 512*cost*(1+c.Y) ≤ c.H := by
    linarith [h.room,cost_pos,h.Y_pos,mul_pos cost_pos h.Y_pos]
  have he : area m 0 ≤ c.b.x * (1+m.energy c.Y 0) := by
    have ht : c.b.x⁻¹ * area m 0 ≤ 1+m.energy c.Y 0 :=
      (mul_le_mul_of_nonneg_right h.sv.densLo (area_nonneg m _)).trans (h.area_bound m)
    exact (inv_mul_le_iff₀ h.x_pos).mp ht
  rw [le_div_iff₀ hp,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply le_trans _ he
  apply le_of_mul_le_mul_left _ h.H_pos
  have he' := mul_le_mul_of_nonneg_right (h.small_point m hy) hp.le
  have ht := mul_le_mul_of_nonneg_right hh (area_nonneg m 0)
  linarith

end Ready
end TriangleRv01.Energy
end
