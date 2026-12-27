import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Interface
import Conjectures.Cuts.Refute00d052e310529964f4462881.Signs.Carrier

noncomputable section
open scoped Real
namespace Mesh.Repair.AxisSign

open Slow Mix

variable {κ T C : ℝ} {M f : ℝ → ℝ} {N : ℕ}

/- At the center the sine disappears and the two parity factors cancel. -/
theorem observation (f A : ℝ → ℝ) (n : ℕ) :
    reading f A n 0 = (-1:ℝ)^n * (observe f (Real.sqrt n) / A (Real.sqrt n)) := by
  rw [reading, observe, add_zero, Real.log_sqrt (Nat.cast_nonneg n)]
  ring

theorem parity_model (κ : ℝ) (M : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    (-1:ℝ)^n * model κ M T (Real.sqrt n) =
      carrier κ (Real.sqrt n) * adjust T (Real.sqrt n) * shift κ (Real.sqrt n) -
        knob T (Real.sqrt n) * slopeH κ (Real.sqrt n) := by
  rw [model, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm π (n:ℝ),
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_add, mul_left_comm,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

theorem at_node (hf : ExactTail κ M N T C f) {n : ℕ} (hn : 21*T/20 ≤ Real.sqrt n) :
    |reading f (amp T) n 0 -
      (carrier κ (Real.sqrt n) * adjust T (Real.sqrt n) * shift κ (Real.sqrt n) -
        knob T (Real.sqrt n) * slopeH κ (Real.sqrt n))| ≤
      C * (size T (Real.sqrt n) / base T) := by
  rw [observation, ← parity_model κ M T n, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
  exact hf.late _ hn

theorem opposite {R J u s : ℝ} (hs : 0 < s) (hu : s/2 ≤ u)
    (hj : 4 ≤ |J|) (he : |R + u*J| ≤ s) : R*J < 0 := by
  have hp : 0 < u := by linarith
  rcases le_total 0 J with h | h
  · rw [abs_of_nonneg h] at hj
    have ht := mul_le_mul_of_nonneg_left hj hp.le
    exact mul_neg_of_neg_of_pos (by linarith [(abs_le.mp he).2]) (by linarith)
  · rw [abs_of_nonpos h] at hj
    have ht := mul_le_mul_of_nonneg_left hj hp.le
    exact mul_neg_of_pos_of_neg (by linarith [(abs_le.mp he).1]) (by linarith)

end Mesh.Repair.AxisSign

end

noncomputable section
open scoped Real
namespace Mesh.Repair.AxisSign

open Slow Mix

variable {κ T x C D V : ℝ} {M f : ℝ → ℝ} {N : ℕ}

theorem base_threshold (ht : 1 ≤ T) {B : ℝ} (hb : B^8 ≤ T) : B ≤ base T := by
  by_contra! he
  have hp := pow_lt_pow_left₀ he (base_pos ht).le (by decide : (8:ℕ) ≠ 0)
  rw [base_pow ht] at hp
  linarith

theorem shift_bound (ht : 1 ≤ T) (hm : |M x| ≤ D) :
    |highShift M T x| ≤ 10*D / base T := by
  have hb := base_pos ht
  have hr : base T ≤ rad T x ^ 6 := by
    refine (base_le ht x).trans ?_
    simpa using pow_le_pow_right₀ (rad_one ht x) (by decide : 1 ≤ (6:ℕ))
  have ha := (adjust_abs ht x).trans (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 10) hb hr)
  rw [highShift, abs_mul]
  exact (mul_le_mul ha hm (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem carrier_bound (h : |carrier κ x + highShift M T x| ≤ 100/x) :
    |carrier κ x| ≤ 100/x + |highShift M T x| := by
  have he := abs_sub (carrier κ x + highShift M T x) (highShift M T x)
  rw [add_sub_cancel_right] at he
  exact he.trans (add_le_add h le_rfl)

/- One factor of the adjustment is paid by the grid scale, the other by its square. -/
theorem cross_bound (ht : 1 ≤ T) (hx : T ≤ x)
    (hm : |M x| ≤ D) (hv : |shift κ x| ≤ V)
    (h : |carrier κ x + highShift M T x| ≤ 100/x) :
    |carrier κ x * adjust T x * shift κ x| ≤
      (2000+100*D)*V * (size T x/base T) := by
  have hD := (abs_nonneg _).trans hm
  have hV := (abs_nonneg _).trans hv
  have hc : |carrier κ x| ≤ 100/x + |adjust T x| * D := by
    refine (carrier_bound h).trans (add_le_add le_rfl ?_)
    rw [highShift, abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have hb : |carrier κ x| * |adjust T x| ≤ (2000+100*D) * (size T x/base T) := by
    calc
      _ ≤ (100/x + |adjust T x| * D) * |adjust T x| :=
        mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ = 100 * (|adjust T x| / x) + D * |adjust T x|^2 := by ring
      _ ≤ 100 * (20*(size T x/base T)) + D*(100*(size T x/base T)) :=
        (add_le_add (mul_le_mul_of_nonneg_left (adjust_linear ht hx) (by norm_num))
          (mul_le_mul_of_nonneg_left (adjust_square ht x) hD))
      _ = _ := by ring
  rw [abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ |carrier κ x| * |adjust T x|)).trans ?_
  exact (mul_le_mul_of_nonneg_right hb hV).trans_eq (by ring)

theorem total_bound (ht : 1 ≤ T) (hf : ExactTail κ M N T C f)
    (hB : C + (2000+100*D)*V ≤ base T) {n : ℕ}
    (hn : 21*T/20 ≤ Real.sqrt n) (hm : |M (Real.sqrt n)| ≤ D)
    (hv : |shift κ (Real.sqrt n)| ≤ V)
    (h : |carrier κ (Real.sqrt n) + highShift M T (Real.sqrt n)| ≤ 100 / Real.sqrt n) :
    |reading f (amp T) n 0 + knob T (Real.sqrt n) * slopeH κ (Real.sqrt n)| ≤
      size T (Real.sqrt n) := by
  let x := Real.sqrt n
  let u := carrier κ x * adjust T x * shift κ x
  let v := knob T x * slopeH κ x
  let R := reading f (amp T) n 0
  have hx : T ≤ Real.sqrt n := by linarith
  have hp := base_pos ht
  have hs := size_pos ht x
  change |R + v| ≤ size T x
  calc
    _ = |(R-(u-v)) + u| := by rw [show R-(u-v)+u = R+v by ring]
    _ ≤ |R-(u-v)| + |u| := abs_add_le _ _
    _ ≤ C*(size T x/base T) + (2000+100*D)*V * (size T x/base T) :=
      (add_le_add (at_node hf hn) (cross_bound ht hx hm hv h))
    _ ≤ base T * (size T x/base T) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hB (div_pos hs hp).le
    _ = _ := mul_div_cancel₀ _ hp.ne'

end Mesh.Repair.AxisSign

end

noncomputable section
open scoped Real
namespace Mesh.Repair

open Slow Mix

open AxisSign

theorem central {κ : ℝ} (hk : 1/100 ≤ κ) (hk' : κ ≤ 1/50)
    {M : ℝ → ℝ} (hm : Mix.Tame M) {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ L : ℝ, ∀ (T : ℝ) (N : ℕ) (f : ℝ → ℝ), L ≤ T → 2 ≤ T →
      ExactTail κ M N T C f → ∀ n : ℕ, 11*T/10 ≤ Real.sqrt n →
        |highShift M T (Real.sqrt n)| ≤ δ ∧
        (|carrier κ (Real.sqrt n) + highShift M T (Real.sqrt n)| ≤ 100 / Real.sqrt n →
          reading f (Slow.amp T) n 0 * slopeH κ (Real.sqrt n) < 0) := by
  obtain ⟨D, hD, hM, _⟩ := hm
  obtain ⟨V, hV, hv, _⟩ := tame_V κ
  let ε := min δ (1/4)
  have hp : 0 < ε := lt_min hd (by norm_num)
  let B := C + (2000+100*D)*V + 10*D/ε
  refine ⟨max 400 (B^8), fun T N f hL hT hf n hn => ?_⟩
  have ht : 1 ≤ T := by linarith
  have hB := base_threshold ht ((le_max_right _ _).trans hL)
  have he : C + (2000+100*D)*V ≤ base T := by
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 10*D/ε)).trans hB
  have ha : 10*D/ε ≤ base T :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ C + (2000+100*D)*V)).trans hB
  have hs : |highShift M T (Real.sqrt n)| ≤ ε := by
    apply (shift_bound ht (hM _)).trans
    rw [div_le_iff₀ (base_pos ht), mul_comm ε]
    exact (div_le_iff₀ hp).mp ha
  refine ⟨hs.trans (min_le_left _ _), fun h => ?_⟩
  have h400 : 400 ≤ T := (le_max_left _ _).trans hL
  have hx : T ≤ Real.sqrt n := by linarith
  have hl : 21*T/20 ≤ Real.sqrt n := by linarith
  have hn' : 100 / Real.sqrt n ≤ 1/4 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.sqrt n)]
    linarith
  have hh : |carrier κ (Real.sqrt n)| ≤ 1/2 := by
    refine (carrier_bound h).trans ?_
    exact (add_le_add hn' (hs.trans (min_le_right _ _))).trans (by norm_num)
  exact opposite (size_pos ht _) (knob_lower ht hx) (Signs.slope_lower hk hk' hh)
    (total_bound ht hf he hl (hM _) (hv _) h)

end Mesh.Repair

end
