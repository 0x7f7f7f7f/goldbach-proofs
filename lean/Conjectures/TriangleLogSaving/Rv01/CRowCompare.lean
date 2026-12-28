import Conjectures.TriangleLogSaving.Rv01.CRowNorm

noncomputable section
namespace TriangleRv01.Low
open MeasureTheory Finset Osc Real
open scoped Classical
variable {c : Case} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {B : ℝ} {f : ℝ → E}

def flipAt (c : Case) (f : ℝ → E) (x : ℝ) := f (1-x/c.H)

namespace Room
variable (d : Room c)
include d

lemma flip_bd (hf : Tame c.H B f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) c.H) :
    ‖flipAt c f x‖ ≤ B := by
  refine hf.val _ ⟨sub_nonneg.mpr ?_,sub_le_self _ (div_nonneg hx.1 d.H_pos.le)⟩
  exact (div_le_one d.H_pos).mpr hx.2

lemma flip_lip (hf : Tame c.H B f) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) c.H)
    (hy : y ∈ Set.Icc (0:ℝ) c.H) : ‖flipAt c f x-flipAt c f y‖ ≤ B*|x-y| := by
  have h : ∀ z ∈ Set.Icc (0:ℝ) c.H, z/c.H ∈ Osc.interval :=
    fun _ hz => ⟨div_nonneg hz.1 d.H_pos.le,(div_le_one d.H_pos).mpr hz.2⟩
  refine (hf.reflect.lip _ (h x hx) _ (h y hy)).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos d.H_pos]
  have := d.H_pos
  field_simp

lemma sum_band (e : Setup c) (sv : c.SieveLaw) (hf : Tame c.H B f) :
    ‖(∑ m ∈ e.body, e.rise m ^ 2 • f (freq c.H m)) -
      e.rate • ∫ t in start c..finish c, flipAt c f t‖ ≤ e.rate * B := by
  have h : Set.Icc (start c) (finish c) ⊆ Set.Icc 0 c.H :=
    Set.Icc_subset_Icc d.start_pos.le d.finish_lt.le
  have hc : Continuous (flipAt c f) :=
    hf.ct.comp (continuous_const.sub (continuous_id.div_const _))
  refine (integrate_layers e sv le_rfl d.inside d.finish_lt.le hc hf.nn
    (fun _ hx => d.flip_bd hf (h hx)) (fun _ hx _ hy => d.flip_lip hf (h hx) (h hy))).trans ?_
  rw [mul_comm B,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d.tiny sv) (zero_le_one.trans e.one_mass)) hf.nn

lemma integral_all (f : ℝ → E) :
    (∫ t in (0:ℝ)..c.H, flipAt c f t) = c.H • ∫ t in Osc.interval, f t := by
  unfold flipAt
  rw [intervalIntegral.integral_comp_div (fun y => f (1-y)) d.H_pos.ne',
    zero_div,div_self d.H_pos.ne',intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero,Osc.interval,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

lemma edge (hf : Tame c.H B f) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ c.H) : ‖∫ t in u..v, flipAt c f t‖ ≤ B*(v-u) := by
  nth_rw 1 [← abs_of_nonneg (sub_nonneg.mpr huv)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [Set.uIoc_of_le huv] at ht
  exact d.flip_bd hf ⟨hu.trans ht.1.le,ht.2.trans hv⟩

lemma middle_integral (hf : Tame c.H B f) :
    ‖(∫ t in start c..finish c, flipAt c f t) - c.H • ∫ t in Osc.interval, f t‖ ≤
      B * (start c+2*c.Z) := by
  have hc : Continuous (flipAt c f) :=
    hf.ct.comp (continuous_const.sub (continuous_id.div_const _))
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0:ℝ) (start c)) (hc.intervalIntegrable _ (finish c))
  have h' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0:ℝ) (finish c)) (hc.intervalIntegrable _ c.H)
  rw [← d.integral_all,← h',← h]
  have hx := d.edge hf (le_refl (0:ℝ)) d.start_pos.le (d.inside.trans d.finish_lt.le)
  have hy := d.edge hf (d.start_pos.le.trans d.inside) d.finish_lt.le le_rfl
  rw [show ∀ u v w : E, v-(u+v+w) = -(u+w) by intros;abel,norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add hx hy).trans_eq ?_)
  unfold finish
  ring

lemma survey (e : Setup c) (sv : c.SieveLaw) (hf : Tame c.H B f) :
    ‖(∑ m ∈ e.body, e.rise m ^ 2 • f (freq c.H m)) -
      e.rate • c.H • ∫ t in Osc.interval, f t‖ ≤
        e.rate * (B * (1+start c+2*c.Z)) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (e.rate • ∫ t in start c..finish c, flipAt c f t) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (e.rate_pos sv).le]
  exact (add_le_add (d.sum_band e sv hf)
    (mul_le_mul_of_nonneg_left (d.middle_integral hf) (e.rate_pos sv).le)).trans_eq (by ring)

end Room
end TriangleRv01.Low
