import Conjectures.TriangleLogSaving.Zc03.Count
import Conjectures.TriangleLogSaving.Zc03.RealProd

noncomputable section
open Filter Finset
open scoped Topology
namespace ZC

theorem compare_width (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ b ≤ 2 ∧ ∀ g : ℝ, hit g →
    Summable (fun y : Roots g => (mu y.val : ℝ) * weight y.val) ∧
    0 < full 1 g ∧ barrier g (full 1 g) ∧ 0 < full b g ∧
    full 1 g ≤ full b g * (Real.exp ε * (1+g)^ε) := by
  classical
  obtain ⟨K,hK,hr⟩ := ratio
  obtain ⟨C,hC,hw⟩ := localMass
  let b := 1 + min 1 (ε/(K*C))
  have hb : 1 < b := by unfold b; linarith [lt_min (by norm_num : (0:ℝ) < 1) (by positivity : 0 < ε/(K*C))]
  have h2 : b ≤ 2 := by unfold b; linarith [min_le_left (1:ℝ) (ε/(K*C))]
  have hbc : K*(b-1)*C ≤ ε := by
    have hx : b-1 ≤ ε/(K*C) := by unfold b; linarith [min_le_right (1:ℝ) (ε/(K*C))]
    have h := (le_div_iff₀ (by positivity : 0 < K*C)).mp hx
    linarith
  refine ⟨b,hb,h2,fun g hg => ?_⟩
  have hgp := hg.1
  have h0 : Summable (fun y : Roots g => (mu y.val : ℝ) * weight y.val) := by
    simpa only [zero_sub,weight,abs_neg] using (hw g 0 le_rfl).1
  obtain ⟨hs,hwg⟩ := hw g g hgp.le
  obtain ⟨h1,hs1⟩ := product_ok (b := 1) le_rfl (by norm_num) hg hs
  obtain ⟨h3,hsb⟩ := product_ok hb.le h2 hg hs
  refine ⟨h0,h1,barrier_ok hg hs,h3,?_⟩
  let D := Real.exp ε * (1+g)^ε
  have hd : Tendsto (fun E : Finset (Roots g) => (∏ y ∈ E, pair b g y.val) * D)
      atTop (𝓝 (full b g * D)) := Tendsto.mul_const D hsb
  refine le_of_tendsto_of_tendsto hs1 hd (Eventually.of_forall fun E => ?_)
  change (∏ y ∈ E, pair 1 g y.val) ≤ (∏ y ∈ E, pair b g y.val) * D
  calc
    _ ≤ ∏ y ∈ E, (pair b g y.val * Real.exp (K*(b-1)*((mu y.val:ℝ)*weight (g-y.val)))) :=
      Finset.prod_le_prod₀ (fun y _ => (pairBounds (b:=1) le_rfl (by norm_num) hg y).1.le) (fun y _ => hr hb.le h2 hg y)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun y _ => (pairBounds hb.le h2 hg y).1.le)
      have hlt : 0 ≤ K * (b-1) := mul_nonneg hK.le (sub_nonneg.mpr hb.le)
      have hgg : 0 < 1+g := by linarith
      have hlog : 0 ≤ Real.log (1+g) := Real.log_nonneg (by linarith)
      unfold D
      rw [Real.rpow_def_of_pos hgg, ← Real.exp_add,Real.exp_le_exp]
      refine (mul_le_mul_of_nonneg_left (hwg E) hlt).trans ?_
      linarith [mul_le_mul_of_nonneg_right hbc (show 0 ≤ 1+Real.log (1+g) by linarith)]

end ZC
