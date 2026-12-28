import Conjectures.TriangleLogSaving.Rv01.CLowSplit

noncomputable section
namespace TriangleRv01.Low
open Finset Osc PrimeRows Real
open scoped Classical
variable {c : Case} (d : Room c)
include d

lemma Room.log_gain : Real.log (4*c.p:ℝ) ≤ (depth c + (1:ℝ))/5 := by
  have hp : (0:ℝ) < c.p := Nat.cast_pos.mpr d.legal.prime.pos
  rw [Real.log_mul (by norm_num) hp.ne']
  have h : 1000 ≤ Real.log c.H := by linarith only [d.log_lo]
  have h' : 1000 ≤ (Real.log c.H)^2 := by nlinarith
  have he : 1000 * Real.log c.H ≤ c.Z := by
    unfold Case.Z
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h' (by linarith)
  linarith only [he,d.depth_lo,h,d.log_prime,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma Room.geometric : ((4:ℝ)/5)^(depth c+1) ≤ (4*c.p:ℝ)⁻¹ := by
  have h : (4:ℝ)/5 ≤ Real.exp (-(1/5:ℝ)) := by
    linarith only [Real.one_sub_le_exp_neg ((1:ℝ)/5)]
  have hp : (0:ℝ) < c.p := Nat.cast_pos.mpr d.legal.prime.pos
  refine (pow_le_pow_left₀ (by norm_num) h (depth c+1)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_log (by positivity : (0:ℝ)<4*c.p),← Real.exp_neg,
    Real.exp_le_exp]
  push_cast
  linarith only [d.log_gain]

lemma Room.overhead :
    ((P c.p).card:ℝ) * ((4:ℝ)/5)^(depth c+1) ≤ 1/2 := by
  have hp : (1:ℝ) ≤ c.p := by exact_mod_cast d.legal.prime.pos
  have hc : ((P c.p).card:ℝ) ≤ 2*c.p := by
    have h := sum_count (p:=c.p)
    rw [Fintype.card_coe] at h
    have hh : ((P c.p).card:ℝ) ≤ (c.p:ℝ)+1 := by exact_mod_cast h
    linarith
  refine (mul_le_mul hc d.geometric (by positivity) (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

namespace Setup
variable (e : Setup c)

lemma undo_bound (x : Point c) (s : ℝ) :
    1/2 ≤ ‖(e.remote.full x).val s‖ * ‖(e.inverse.full x).val s‖ := by
  let v := ((4:ℝ)/5)^(depth c+1)
  have hv : 0 ≤ 1-v :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  rw [← norm_mul,remote,inverse,e.val_tape,e.val_tape,← Finset.prod_mul_distrib,norm_prod]
  refine le_trans (b:=∏ _ ∈ P c.p, (1-v)) ?_ (prod_le_prod₀ (fun _ _ => hv) ?_)
  · rw [prod_const]
    have h := one_add_mul_le_pow (show -2 ≤ -v by linarith) (P c.p).card
    rw [← sub_eq_add_neg] at h
    exact le_trans (by unfold v;linarith only [d.overhead]) h
  intro l hl
  rw [e.prod_factor x s l d.depth_pos]
  split
  · rw [norm_one]
    exact sub_le_self _ (by unfold v; positivity)
  refine le_trans ?_ (norm_sub_norm_le (1:ℂ) _)
  rw [norm_one,norm_pow,e.ratio_norm]
  exact sub_le_sub_left (pow_le_pow_left₀ (e.β_nn _) (e.β_bound (mem_prime.mp hl).1) _) _

end Setup
end TriangleRv01.Low
