import Conjectures.TriangleLogSaving.Rv01.CWeighted

noncomputable section
namespace TriangleRv01.Low
open Osc Finset Real
open scoped Classical
variable {c : Case} {d : Room c} {e : Setup c} {x : Point c}

lemma Room.ratio_cap (d : Room c) {a u : ℝ} {i : ℤ}
    (ha : a ≤ d.b.w i) (hi : i ≤ 1020) (hu : 0 ≤ u) :
    a * (u/c.H) ≤ d.b.w 1000 * (d.b.w 20 / c.H) * u := by
  rw [← mul_div_assoc,← mul_div_assoc, d.b.prod,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha.trans (d.b.le hi)) hu) d.H_pos.le

namespace Setup

lemma component_move (e : Setup c) (x : Point c) (j k : ℝ) (r : ℕ) (i : Index c) :
    e.component x j r i - e.component x k r i =
      e.component x k r i • (cis (-(slide c j - slide c k) * Real.log (Many.part i))-1) := by
  rw [component,component,smul_eq_mul]
  split
  · rw [(e.main.short x).term_move (slide c j) (slide c k),mul_sub,mul_one]
    rfl
  simp

variable (h : e.Fit d x)
include h

lemma Fit.sum_move (j k : ℝ) {r : ℕ} (hr : 0 < r) (hj : |j-k| ≤ 10) :
    ‖∑ i, e.component x j r i - ∑ i, e.component x k r i‖ ≤ d.b.w 18/c.H := by
  let v := slide c j - slide c k
  have he : |v| ≤ 10/c.H := by
    refine (slide_lip d k j).trans (div_le_div_of_nonneg_right ?_ d.H_pos.le)
    rwa [abs_sub_comm]
  rw [← Finset.sum_sub_distrib]
  simp_rw [e.component_move x j k]
  have hL : 0 ≤ 2*c.Z := by linarith [d.zlo]
  refine (d.weighted (h.component_prefix k r) hL le_rfl (abs_nonneg v)
    (fun _ hi => (component_support hr hi d).1)
    (fun t => cis (-v*t)-1) ?_ ?_).trans ?_
  · intro t ht
    refine le_trans (b:=|-v*t-0|) ?_ ?_
    · simpa only [cis_zero] using cis_lip (-v*t) 0
    rw [sub_zero,abs_mul,abs_neg,abs_of_nonneg ht.1,mul_comm]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  · intro s t _ hst _
    rw [sub_sub_sub_cancel_right]
    refine (cis_lip _ _).trans_eq ?_
    rw [← mul_sub,abs_mul,abs_neg,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr hst)]
  · refine (mul_le_mul_of_nonneg_left he (d.b.nn _)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (d.b.mul_le le_rfl
      (d.rich.num (by norm_num)) (by norm_num) le_rfl) d.H_pos.le

lemma Fit.tag_lip {j k : ℝ} {r : ℕ} (hr : r ∈ e.right) (hj : |j-k| ≤ 10) :
    ‖e.tag x j r - e.tag x k r‖ ≤ d.b.w 1000 * (d.b.w 20/c.H) := by
  obtain ⟨hax,hl⟩ := mem_filter.mp hr
  obtain ⟨hp,hk,_⟩ := Many.axes_mem.mp hax
  have hr' := zero_lt_one.trans hp
  obtain ⟨h₁,h₂,h₃⟩ := d.late hk hl hr'
  have hs : ‖e.spin j r - e.spin k r‖ ≤ d.b.w 5/c.H := by
    rw [spin,spin,← mul_sub,norm_mul,e.eta_norm,one_mul]
    refine (cis_lip _ _).trans ?_
    rw [← sub_mul,abs_mul,h₃,abs_of_nonneg (div_nonneg h₁ d.H_pos.le),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (d.b.mul_le
      (hj.trans (d.rich.num (by norm_num))) (h₂.trans d.twice_Z) h₁ le_rfl) d.H_pos.le
  rw [tag,tag,show ∀ a b c d : ℂ, a*b-c*d=a*(b-d)+(a-c)*d by intros; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,e.spin_norm,one_mul]
  refine (add_le_add (h.sum_move j k hr' hj)
    (mul_le_mul hs (h.component_prefix k r).total (norm_nonneg _) (by have := d.H_pos;have := d.b.nn 5;positivity))).trans ?_
  rw [div_mul_eq_mul_div,← add_div,← mul_div_assoc,d.b.prod,d.b.prod]
  exact div_le_div_of_nonneg_right (d.b.add (by decide) (by decide)) d.H_pos.le

end Setup
end TriangleRv01.Low
