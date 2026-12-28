import Conjectures.TriangleLogSaving.Rv01.CRowCompare
import Conjectures.TriangleLogSaving.Rv01.CPrice

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Real MeasureTheory Osc
open scoped Classical
variable {c : Case} (e : Setup c) (d : Room c) (sv : c.SieveLaw)
include d sv

lemma quadrature {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : ℝ} {f : ℝ → E} (hf : Tame c.H B f) :
    ‖(∑ m ∈ e.body, (e.scale * (Real.sqrt c.H)⁻¹ * e.rise m)^2 • f (freq c.H m)) -
      bandMean f‖ ≤ d.b.w 20 / c.H * B := by
  let a := e.scale ^ 2 / c.H
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) d.H_pos.le
  have hscale : (e.scale * (Real.sqrt c.H)⁻¹)^2 = a := by
    rw [mul_pow,inv_pow,Real.sq_sqrt d.H_pos.le,← div_eq_mul_inv]
  have he : a*e.rate*c.H = 1/2 := by
    unfold a
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ d.H_pos.ne',e.scale_rate sv]
  have hm : bandMean f = a • (e.rate • c.H • ∫ x in Osc.interval, f x) := by
    rw [bandMean,smul_smul,smul_smul,he]
  simp only [mul_pow (e.scale * (Real.sqrt c.H)⁻¹),hscale,mul_smul,← Finset.smul_sum]
  rw [hm,← smul_sub,norm_smul,Real.norm_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left (d.survey e sv hf) ha).trans ?_
  have hs : 1+start c+2*c.Z ≤ d.b.w 20 :=
    d.b.add_le (d.b.add_le d.b.w0.ge d.start_le (k:=7) (by decide) le_rfl)
      d.twice_Z (by decide) (by decide)
  rw [← mul_assoc,show a*e.rate = (1/2)/c.H by
    exact (eq_div_iff d.H_pos.ne').mpr he]
  have hu : (1/2:ℝ)*(1+start c+2*c.Z) ≤ d.b.w 20 := by
    linarith only [hs,d.b.nn 20]
  refine le_trans (b:=(1/2:ℝ)*(1+start c+2*c.Z) / c.H * B) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu d.H_pos.le) hf.nn)
  ring

lemma total_mass :
    ∑ m ∈ e.body, (e.scale * (Real.sqrt c.H)⁻¹ * e.rise m)^2 ≤ 2 := by
  have ht : Tame c.H 1 (fun _ => (1:ℝ)) := by
    refine ⟨zero_le_one,continuous_const,fun _ _ => by simp,?_⟩
    intro x _ y _
    rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg d.H_pos.le zero_le_one) (abs_nonneg _)
  have hh := e.quadrature d sv ht
  simp only [bandMean,Osc.interval,setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,
    smul_eq_mul,sub_zero,mul_one,Real.norm_eq_abs] at hh
  have hu : d.b.w 20 / c.H ≤ 1 := (div_le_one d.H_pos).mpr
    ((d.b.le (by decide : (20:ℤ) ≤ 5760000000000)).trans_eq d.scale.symm)
  linarith only [(le_abs_self _).trans hh,hu]

def build (budget flaw : ℝ) (hb : 0 < budget) (hf : 0 ≤ flaw) : Rising.Grid c.K where
  Q := e.q
  lo := e.legal.lo.trans e.Q_le
  log := d.H_one
  rise := e.rise
  rise_nn := e.rise_nn
  rise_one := e.rise_one
  scale := e.scale
  scale_pos := e.scale_pos sv
  scale_min := e.scale_ge sv
  gain := gain c
  gain_ge := d.gain_ge
  fieldRate := 1
  rate_ge := le_rfl
  budget := budget
  budget_pos := hb
  flaw := flaw
  flaw_nn := hf
  debt := d.b.w 20
  debt_large := (d.rich.num (by norm_num : (4:ℝ) ≤ 10^80)).trans (d.b.le (by decide : (1:ℤ) ≤ 20))
  stop := stop c
  stop_le := d.stop_le
  stop_gt := d.stop_gt
  body := e.body
  left := e.left
  right := e.right
  body_sub := e.body_sub d
  left_sub := filter_subset _ _
  right_sub := filter_subset _ _
  body_lt m hm := (d.before (e.body_mem.mp hm).1).mpr (e.body_mem.mp hm).2.2.2.2
  left_lt m hm := by
    obtain ⟨hp,hl⟩ := mem_filter.mp hm
    exact (d.before (zero_lt_one.trans (Many.axes_mem.mp hp).1)).mpr (hl.le.trans d.inside)
  right_iff _ := e.right_mem d
  split := e.split d
  sep := e.sep
  left_cost := e.left_cost d
  right_cost := e.right_cost d sv
  total_cost := e.total_cost d
  total_mass := e.total_mass d sv
  integral := fun {_} _ _ _ {_} {_} hf => e.quadrature d sv hf

def gridAt (k j : ℤ) : Rising.Grid c.K :=
  e.build d sv _ _ (d.b.p k) (c.b.nn j)

def grid : Rising.Grid c.K :=
  e.gridAt d sv 1000 (-5000000000000)

lemma ready (h : Rich c.b) : Rising.Ready (e.grid d sv) c.b where
  toRich := h
  log := d.legal.scale
  debt := d.debt_le
  size := fun _ hm => d.rise_tiny e hm
  tiny := le_rfl
  cap := d.budget_le
  scale := e.scale_le sv
  period := d.gain_le

end TriangleRv01.Low.Setup
