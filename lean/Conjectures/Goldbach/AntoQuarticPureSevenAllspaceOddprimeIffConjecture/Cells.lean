import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Jacobian

-- SPDX-License-Identifier: Apache-2.0
-- The product-grid interface and finite-union lemmas are adapted from dhw1225,
-- AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715), Apache-2.0.

/-! # Half-open boxes in logarithmic coordinates -/
noncomputable section
open MeasureTheory Finset Real
open scoped Classical
namespace Quartic7.Semi

def covol : ℝ := 56 * Real.sqrt 7
theorem covol_pos : 0 < covol := by unfold covol; positivity

def vol (Ω : Set Space) : ℝ := volume.real Ω / covol
theorem vol_mono {U V : Set Space} (h : U ⊆ V) (hf : Bornology.IsBounded V) :
    vol U ≤ vol V :=
  div_le_div_of_nonneg_right (measureReal_mono h hf.measure_lt_top.ne) covol_pos.le
theorem vol_nonneg (Ω : Set Space) : 0 ≤ vol Ω :=
  div_nonneg measureReal_nonneg covol_pos.le

def rect (a b : ℝ) : Set Space := Set.pi Set.univ fun _ => Set.Ico a b
def square (a b : ℝ) : Set Space := Set.Icc (fun _ => a) (fun _ => b)
variable {s : Space} {a b c d : ℝ}

theorem mem_rect : s ∈ rect a b ↔ ∀ i, a ≤ s i ∧ s i < b :=
  ⟨fun h i => h i (Set.mem_univ i),fun h i _ => h i⟩
theorem rect_mono (h : a ≤ b) (k : c ≤ d) : rect b c ⊆ rect a d := by
  intro s hs
  exact mem_rect.mpr fun i =>
    ⟨h.trans (mem_rect.mp hs i).1,(mem_rect.mp hs i).2.trans_le k⟩
theorem rect_sub (a b : ℝ) : rect a b ⊆ square a b := fun _ h =>
  ⟨fun i => (mem_rect.mp h i).1, fun i => (mem_rect.mp h i).2.le⟩
theorem square_compact (a b : ℝ) : IsCompact (square a b) := isCompact_Icc
theorem rect_measurable (a b : ℝ) : MeasurableSet (rect a b) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
theorem rect_vol (h : a ≤ b) : volume.real (rect a b) = (b-a)^4 := by
  rw [measureReal_def,rect,volume_pi_pi,ENNReal.toReal_prod]
  simp [Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
theorem rect_principal (ha : -3 ≤ a) (hb : b ≤ 3) (hs : s ∈ rect a b) : principal s :=
  ⟨lt_of_lt_of_le (neg_lt_neg Real.pi_gt_three) (ha.trans (mem_rect.mp hs 3).1),
    (mem_rect.mp hs 3).2.le.trans (hb.trans Real.pi_gt_three.le)⟩
theorem rate_bounds (hs : s ∈ rect a b) : 4*a ≤ rate s ∧ rate s ≤ 4*b := by
  obtain ⟨h₀,k₀⟩ := mem_rect.mp hs 0
  obtain ⟨h₁,k₁⟩ := mem_rect.mp hs 1
  obtain ⟨h₂,k₂⟩ := mem_rect.mp hs 2
  unfold rate
  constructor <;> linarith
theorem weight_cont : Continuous weight :=
  ((continuous_apply 0).abs.mul (continuous_apply 1).abs).mul (cx_cont.norm.pow 2)
theorem integrable_rect {f : Space → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntegrableOn f (rect a b) :=
  (hf.continuousOn.integrableOn_compact (square_compact a b)).mono_set (rect_sub a b)

end Quartic7.Semi

namespace Quartic7.LogGrid
open Semi

def cell (v : Space) (r : ℝ) : Set Space := chart v '' rect 0 r
def patch (V : Finset Space) (r : ℝ) : Set Space := ⋃ v ∈ V, cell v r

variable {v w : Space} {r t : ℝ} {V : Finset Space}

theorem cell_mono (v : Space) (h : r ≤ t) : cell v r ⊆ cell v t :=
  Set.image_mono (rect_mono le_rfl h)

theorem mem_patch : w ∈ patch V r ↔ ∃ v ∈ V, w ∈ cell v r := by simp [patch]

theorem cell_mul {x y : Space} (hx : x ∈ cell v r) (hy : y ∈ cell w t) :
    cmul x y ∈ cell (cmul v w) (r+t) := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨u,hu,rfl⟩ := hy
  refine ⟨s+u,mem_rect.mpr fun i => ?_,(chart_mul _ _ _ _).symm⟩
  exact ⟨add_nonneg (mem_rect.mp hs i).1 (mem_rect.mp hu i).1, add_lt_add (mem_rect.mp hs i).2 (mem_rect.mp hu i).2⟩

theorem cell_closure (v : Space) (r : ℝ) : closure (cell v r) ⊆ chart v '' square 0 r :=
  closure_minimal (Set.image_mono (rect_sub 0 r))
    ((square_compact 0 r).image (chart_cont v)).isClosed
theorem cell_bounded (_hv : solid v) (r : ℝ) : Bornology.IsBounded (cell v r) :=
  ((square_compact 0 r).image (chart_cont v)).isBounded.subset (Set.image_mono (rect_sub 0 r))

theorem cell_measurable (hv : solid v) (hr : r ≤ 3) : MeasurableSet (cell v r) :=
  chart_measurable hv (rect_measurable _ _) fun _ => rect_principal (by norm_num) hr

def simpleVol (v : Space) (r : ℝ) := weight v * r^4 / covol
lemma simple_nonneg (v : Space) (hr : 0 ≤ r) : 0 ≤ simpleVol v r :=
  div_nonneg (mul_nonneg (weight_nonneg v) (pow_nonneg hr _)) covol_pos.le

lemma cell_squeeze (hv : solid v) (hr : 0 ≤ r) (hu : r ≤ 3) :
    simpleVol v r ≤ vol (cell v r) ∧ vol (cell v r) ≤ simpleVol v r * exp (4*r) := by
  have h₁ := integrable_rect (weight_cont.comp (chart_cont v)) 0 r
  have h₂ := integrable_rect (continuous_const (y:=weight v)) 0 r
  have h₃ := integrable_rect (continuous_const (y:=weight v * exp (4*r))) 0 r
  have hlow := setIntegral_mono_on h₂ h₁ (rect_measurable _ _) <| by
    intro s hs
    rw [Function.comp_apply,weight_chart]
    exact le_mul_of_one_le_right (weight_nonneg v)
      (one_le_exp_iff.mpr (by simpa using (rate_bounds hs).1))
  have hhigh := setIntegral_mono_on h₁ h₃ (rect_measurable _ _) <| by
    intro s hs
    rw [Function.comp_apply,weight_chart]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (rate_bounds hs).2) (weight_nonneg v)
  simp only [setIntegral_const,smul_eq_mul,rect_vol hr,sub_zero,Function.comp_apply] at hlow hhigh
  rw [vol,cell,chart_volume hv (rect_measurable _ _) (fun _ => rect_principal (by norm_num) hu)]
  unfold simpleVol
  constructor
  · rw [mul_comm (weight v)]
    exact div_le_div_of_nonneg_right hlow covol_pos.le
  exact (div_le_div_of_nonneg_right hhigh covol_pos.le).trans_eq (by ring)

theorem cell_vol_pos (hv : solid v) (hr : 0 < r) : 0 < vol (cell v r) := by
  have hp := lt_min hr (by norm_num : (0:ℝ)<3)
  refine lt_of_lt_of_le ?_ (vol_mono (cell_mono v (min_le_left r 3)) (cell_bounded hv r))
  exact lt_of_lt_of_le (div_pos (mul_pos (weight_pos hv) (pow_pos hp _)) covol_pos)
    (cell_squeeze hv hp.le (min_le_right r 3)).1

theorem patch_volume (hv : ∀ v ∈ V, solid v) (hr : r ≤ 3)
    (hd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u r) (cell v r)) :
    vol (patch V r) = ∑ v ∈ V, vol (cell v r) := by
  unfold vol patch
  rw [measureReal_biUnion_finset (f:=fun v => cell v r)
    (fun u hu v hv' h => hd u hu v hv' h)
    (fun u hu => cell_measurable (hv u hu) hr)
    (fun u hu => (cell_bounded (hv u hu) r).measure_lt_top.ne),sum_div]

end Quartic7.LogGrid
