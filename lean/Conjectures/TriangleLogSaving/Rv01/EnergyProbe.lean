import Conjectures.TriangleLogSaving.Rv01.EnergySetup
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace TriangleRv01.Energy
open Finset MeasureTheory Real
open scoped Classical RealInnerProductSpace
variable {c : Case} {x y u v : ℝ} {l k : ℕ}

def stop (c : Case) (l k : ℕ) (v : ℝ) :=
  min (c.H-log l-v) (c.H-log k-v)

def cross (m : Modes c) (l k : ℕ) (v y : ℝ) :=
  inner ℝ (line m l (y+v)) (line m k (y+v))

def pair (m : Modes c) (l k : ℕ) (v y : ℝ) :=
  inner ℝ (clip m l (y+v)) (clip m k (y+v))

lemma cross_ct (m : Modes c) (l k : ℕ) (v : ℝ) : Continuous (cross m l k v) :=
  ((line_ct m l).comp (continuous_id.add continuous_const)).inner
    ((line_ct m k).comp (continuous_id.add continuous_const))

lemma pair_cut (m : Modes c) (l k : ℕ) (v : ℝ) :
    pair m l k v = (Set.Iic (stop c l k v)).indicator (cross m l k v) := by
  funext y
  simp only [Set.indicator,pair,clip,Set.mem_Iic,stop,le_min_iff,cross]
  by_cases hl : log l + (y+v) ≤ c.H
  · by_cases hk : log k + (y+v) ≤ c.H
    · rw [ite_eq_left hl,ite_eq_left hk,ite_eq_left ⟨by linarith,by linarith⟩]
    rw [ite_eq_right hk,inner_zero_right,ite_eq_right (fun he : y ≤ c.H-log l-v ∧ y ≤ c.H-log k-v => hk (by linarith [he.2]))]
  rw [ite_eq_right hl,inner_zero_left,ite_eq_right (fun he : y ≤ c.H-log l-v ∧ y ≤ c.H-log k-v => hl (by linarith [he.1]))]

lemma norm_expand (m : Modes c) (v y : ℝ) :
    ‖m.value (y+v)‖^2 = ∑ l ∈ m.s, ∑ k ∈ m.s, pair m l k v y := by
  rw [← real_inner_self_eq_norm_sq,value_eq,sum_inner]
  exact sum_congr rfl fun l _ => inner_sum ..

namespace Ready
variable (h : Ready c) (m : Modes c)
include h

lemma cap4 : 4*(exp (3*c.Z)*(200*exp 5)) ≤ exp (6*c.Z) := by
  rw [show 4*(exp (3*c.Z)*(200*exp 5)) = 800*(exp (3*c.Z)*exp 5) by ring]
  apply (mul_le_mul_of_nonneg_right (h.expZ (show (800:ℝ) ≤ 1000000 by norm_num))
    (by positivity : 0 ≤ exp (3*c.Z)*exp 5)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [h.Zlarge]

lemma line_size (hl : l ∈ m.s) (hy : |y| ≤ c.H) :
    ‖line m l y‖ ≤ exp (6*c.Z) := by
  rw [line]
  apply (norm_sum_le ..).trans
  have ht (i : Fin 4) : ‖m.coeff l i * tone m i y‖ ≤ exp (3*c.Z)*(200*exp 5) := by
    rw [norm_mul]
    have he := tone_bound m i hy
    exact mul_le_mul (m.size l hl i) (he.trans (le_mul_of_one_le_left (exp_pos _).le
      (by norm_num))) (norm_nonneg _) (exp_pos _).le
  apply (sum_le_sum (fun i _ => ht i)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  exact h.cap4

lemma line_diff (hl : l ∈ m.s) (hx : |x| ≤ c.H) (hy : |y| ≤ c.H) :
    ‖line m l x-line m l y‖ ≤ exp (6*c.Z)*|x-y| := by
  rw [line,line,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  have ht (i : Fin 4) :
      ‖m.coeff l i*tone m i x - m.coeff l i*tone m i y‖ ≤
        exp (3*c.Z)*(200*exp 5*|x-y|) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (m.size l hl i) (tone_lip m i hx hy) (norm_nonneg _) (exp_pos _).le
  apply (sum_le_sum (fun i _ => ht i)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ← mul_assoc (exp _),← mul_assoc _ _ |x-y|]
  exact mul_le_mul_of_nonneg_right h.cap4 (abs_nonneg _)

lemma value_size (hy : 0 ≤ y) : ‖m.value y‖ ≤ exp (7*c.Z) := by
  rcases le_or_gt y c.H with he|he
  · have ht (l) (hl : l ∈ m.s) : ‖clip m l y‖ ≤ exp (6*c.Z) := by
      unfold clip
      split
      · exact h.line_size m hl ((abs_of_nonneg hy).trans_le he)
      rw [norm_zero]
      exact (exp_pos _).le
    rw [value_eq]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum ht).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (h.card m) (exp_pos _).le).trans_eq
    rw [← exp_add];congr 1;ring
  rw [value_out m he,norm_zero]
  exact (exp_pos _).le

lemma tiny (hv : v ∈ Set.Icc 0 c.Z) (hy : y ∈ Set.Icc c.Y c.H) :
    exp (-y/2) * ‖m.value (y+v)‖ ≤ 1/1000 := by
  apply (mul_le_mul_of_nonneg_left (h.value_size m
    (by linarith [h.Y_pos,hy.1,hv.1] : 0 ≤ y+v)) (exp_pos _).le).trans
  rw [← exp_add]
  refine le_trans (b := exp (-c.Z)) (exp_le_exp.mpr ?_) ?_
  · linarith [hy.1,h.zy,h.zn]
  rw [exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (h.expZ (by norm_num))

end Ready
end TriangleRv01.Energy
end
