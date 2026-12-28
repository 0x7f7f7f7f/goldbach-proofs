import Conjectures.TriangleLogSaving.Rv01.EnergyDefs
import Conjectures.TriangleLogSaving.Rv01.SieveBudget
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace TriangleRv01.Energy
open Finset Real MeasureTheory
open scoped Classical RealInnerProductSpace

/-- Loss from the translation identity for four frequencies. -/
def cost : ℝ := (16 * exp 20)^2
lemma cost_pos : 0 < cost := by unfold cost; positivity

structure Ready (c : Case) : Prop extends Sieve.Stage c where
  sv : c.SieveLaw
  extra : 6^6 * 2 * (10000*(1+cost)) ≤ log c.H

variable {c : Case} {v u y : ℝ}

lemma eventually_ready (sv : SieveGoal) : EventuallyFor Ready := by
  let M := 6^6 * 2 * (10000*(1+cost))
  apply ((Sieve.large_stage.and sv).and (EventuallyFor.log (exp M))).imp
  intro c hc h
  exact ⟨h.1.1,h.1.2,(le_log_iff_exp_le h.1.1.H_pos).mpr h.2⟩

namespace Ready
variable (h : Ready c)
include h

lemma x_floor : 20 ≤ c.b.x := by
  linarith [h.big, log_le_sub_one_of_pos h.x_pos]
lemma rho : 0 < c.density := (inv_pos.mpr h.x_pos).trans_le h.sv.densLo
lemma Zlarge : 1000000 ≤ c.Z := by linarith [h.Z_floor,h.huge]
lemma zn : 0 < c.Z := by linarith [h.Zlarge]
lemma zy : 100*c.Z ≤ c.Y := by
  have hx : 100 ≤ log c.H ^ 2 := by nlinarith [h.huge]
  have ht := mul_le_mul_of_nonneg_right hx h.zn.le
  unfold Case.Z at ht
  unfold Case.Z Case.Y
  linarith
lemma room : 10000*(1+cost)*(1+c.Y) ≤ c.H := by
  let a := log c.H
  have ha : 1 ≤ a := by unfold a; linarith [h.huge]
  have hh : a/6 ≤ exp (a/6) := by linarith [Real.add_one_le_exp (a/6)]
  have he := pow_le_pow_left₀ (by linarith) hh 6
  rw [← exp_nat_mul,show (↑(6:ℕ):ℝ)*(a/6) = a by norm_num;ring] at he
  have hx : (10000*(1+cost))*(1+a^5) ≤ (10000*(1+cost))*(2*a^5) :=
    mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ ha (n := 5)])
      (by have := cost_pos;positivity)
  have ht := mul_le_mul_of_nonneg_right h.extra (show 0 ≤ a^5 by positivity)
  have hd : exp a = c.H := exp_log h.H_pos
  change (10000*(1+cost))*(1+a^5) ≤ c.H
  change (6^6 * 2 * (10000*(1+cost))) * a^5 ≤ a*a^5 at ht
  linarith
lemma yh : 128*c.Y ≤ c.H := by
  nlinarith [h.room,h.Y_pos,cost_pos,mul_pos cost_pos h.Y_pos]
lemma hot {v : ℝ} (hv : v ∈ Set.Icc 0 c.Z) : c.Y+v ≤ c.H := by
  linarith [h.yh,h.zy,hv.2,h.zn]
lemma expZ {N : ℝ} (hn : N ≤ 1000000) : N ≤ exp c.Z :=
  (by linarith [h.Zlarge] : N ≤ c.Z + 1).trans (add_one_le_exp _)

lemma card (m : Modes c) : (m.s.card:ℝ) ≤ exp c.Z := by
  have hs : m.s ⊆ Icc 1 ⌊exp c.Z⌋₊ := by
    intro l hl
    have hi := (mem_Icc.mp (m.mem l hl)).1
    exact mem_Icc.mpr ⟨hi,Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr hi)).mp
      (m.short l hl))⟩
  have hc := card_le_card hs
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le)

end Ready

def tone (m : Modes c) (i : Fin 4) (t : ℝ) := Complex.exp (m.rates i*(t:ℂ))
def line (m : Modes c) (l : ℕ) (t : ℝ) :=
  ∑ i : Fin 4, m.coeff l i * tone m i t
def plain (m : Modes c) (t : ℝ) := ∑ l ∈ m.s, line m l t
def clip (m : Modes c) (l : ℕ) (t : ℝ) :=
  if log l + t ≤ c.H then line m l t else 0

lemma line_ct (m : Modes c) (l : ℕ) : Continuous (line m l) := by
  unfold line tone
  fun_prop

lemma plain_ct (m : Modes c) : Continuous (plain m) :=
  continuous_finsetSum _ (fun l _ => line_ct m l)

lemma value_eq (m : Modes c) (t : ℝ) : m.value t = ∑ l ∈ m.s, clip m l t := rfl

lemma value_plain (m : Modes c) (ht : c.Z+y ≤ c.H) : m.value y = plain m y := by
  unfold Modes.value plain
  refine sum_congr rfl fun l hl => ?_
  rw [ite_eq_left (by linarith [m.short _ hl] : log l + y ≤ c.H)]
  rfl

lemma value_out (m : Modes c) (ht : c.H < y) : m.value y = 0 := by
  unfold Modes.value
  refine sum_eq_zero fun l hl => ?_
  rw [ite_eq_right (by linarith [log_natCast_nonneg l] : ¬log l + y ≤ c.H)]

lemma energy_nn (m : Modes c) (u v : ℝ) : 0 ≤ m.energy u v :=
  sum_nonneg fun _ _ => by positivity

lemma exp_diff {x y : ℂ} {A : ℝ} (hx : ‖Complex.exp x‖ ≤ A) (hy : ‖Complex.exp y‖ ≤ A) :
    ‖Complex.exp x - Complex.exp y‖ ≤ 2*A*‖x-y‖ := by
  rcases lt_or_ge ‖x-y‖ 1 with ht|ht
  · apply (Complex.locally_lipschitz_exp zero_le_one le_rfl y x ht).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  apply (norm_sub_le ..).trans
  exact le_trans (by linarith : ‖Complex.exp x‖ + ‖Complex.exp y‖ ≤ 2*A)
    (le_mul_of_one_le_right (by linarith [norm_nonneg (Complex.exp x)]) ht)

lemma tone_bound (m : Modes c) (i : Fin 4) (hy : |y| ≤ c.H) :
    ‖tone m i y‖ ≤ exp 5 := by
  rw [tone,Complex.norm_exp,exp_le_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans (m.growth i)

lemma tone_lip (m : Modes c) (i : Fin 4) (hu : |u| ≤ c.H) (hy : |y| ≤ c.H) :
    ‖tone m i u - tone m i y‖ ≤ 200*exp 5*|u-y| := by
  apply (exp_diff (tone_bound m i hu) (tone_bound m i hy)).trans
  rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (m.bounded _) (abs_nonneg _))
    (by positivity : 0 ≤ 2*exp 5)).trans_eq
  ring

end TriangleRv01.Energy
end
