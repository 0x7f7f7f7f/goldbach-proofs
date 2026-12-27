import Conjectures.SampleCompression.QuadraticBound.GuidedBuild
import Conjectures.SampleCompression.QuadraticBound.RateWindow
import Conjectures.SampleCompression.QuadraticBound.TransferScale

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.SegmentScale
open Real Finish QueryScale TransferScale StepTails RateWindow
  GuidedBuild GuardedWalk

variable {N d j l : ℕ} {C L t R m : ℝ} (h : Scale C d L t R m N)

private lemma cap {k : ℕ} (ht : 0 < t) (hd : 0 < (d:ℝ)) (hn : 0 < (N:ℝ))
    (hj : j ≤ ticks (tick d N) (1/t^k)) :
    duration N j (1/d^20) ≤ 1/t^k := by
  have hp : 0 < tick d N := by unfold tick; positivity
  have hj' := (Nat.cast_le.mpr hj : (j:ℝ) ≤ (ticks (tick d N) (1/t^k):ℝ)).trans (Nat.floor_le
    (by positivity : 0 ≤ 1/t^k / tick d N))
  refine le_trans (le_of_eq ?_) ((le_div_iff₀ hp).mp hj')
  unfold duration tick
  rw [div_pow, one_pow, ← pow_mul]
  ring

private theorem eqB (d L : ℝ) : scaleB d L = speedBound (1/d^20) (10*L) := by
  unfold scaleB speedBound
  ring

include h

lemma small : Small (1/(d:ℝ)^20) (10*L) (t^150) := by
  have hd := h.dp
  have hl := h.lp
  have ht := h.tp
  have h1 : 2000*L ≤ (d:ℝ)^20 := by
    have hp := le_self_pow₀ h.d1 (show 19 ≠ 0 by decide)
    have hh : 2 ≤ (d:ℝ)^19 := by linarith only [hp,h.td,h.t6]
    rw [show 20 = 19+1 from rfl,pow_succ]
    exact (show 2000*L ≤ 2*d by linarith only [h.lm,h.td]).trans
      (mul_le_mul_of_nonneg_right hh hd.le)
  have h2 : 480*L*t^150 ≤ (d:ℝ)^20 := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [h.lm,hl] : 480*L ≤ t)
      (pow_pos ht _).le).trans ?_
    rw [← pow_succ',h.root,← pow_mul]
    exact pow_le_pow_right₀ h.tpos (by decide)
  exact ⟨by positivity, by positivity, by positivity,
    by field_simp; linarith only [h1], by field_simp; linarith only [h2]⟩

lemma params : Params (12*scaleB d L) (t^150) := by
  rw [eqB]
  exact (small h).params

set_option maxRecDepth 16000 in
lemma variance_ok (hj : j ≤ ticks (tick d N) (1/t^880)) :
    RateWindow.variance N j (1/d^20) (10*L) (t^510) (t^150) ≤ t^150/4 := by
  have ht := h.tp
  have hl := h.lp
  have ho : 0 < log 2 := log_pos (by norm_num)
  have hq : log 2 ≤ t^510 := le_trans
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] : log 2 ≤ 1)
    (one_le_pow₀ h.tpos)
  have hu : (N:ℝ) ≤ t^1004 := by
    rw [show 1004=1003+1 from rfl,pow_succ']
    exact h.aux.trans (mul_le_mul_of_nonneg_right (by linarith only [h.cm,h.cp]) (by positivity))
  have hr : (t^150)^2 * (t^510+log 2) ≤ 2*t^1004 := by
    refine (mul_le_mul_of_nonneg_left (by linarith only [hq] : t^510+log 2 ≤ 2*t^510)
      (sq_nonneg _)).trans ?_
    rw [mul_left_comm,← pow_mul,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.tpos (by decide)) (by norm_num)
  have hc : 2304*N + 46080*(t^150)^2*(t^510+log 2) ≤ 100000*t^1004 := by
    linarith only [hu,hr,pow_pos ht 1004]
  unfold RateWindow.variance
  refine (mul_le_mul (mul_le_mul (cap ht h.dp h.np hj) (le_refl ((10*L)^2))
    (sq_nonneg _) (by positivity)) hc (by positivity) (by positivity)).trans ?_
  have hL : (10*L)^2 ≤ t^2 := by gcongr; linarith only [hl,h.lm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
    (by positivity : (0:ℝ) ≤ 1/t^880)) (by positivity : 0 ≤ 100000*t^1004)).trans ?_
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [show t^2*(100000*t^1004)*4 = 400000*t^(2+1004) by rw [pow_add]; ring,
    ← pow_add]
  refine (mul_le_mul_of_nonneg_right (by linarith only [large h] : 400000 ≤ t)
    (pow_pos ht _).le).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h.tpos (by decide)

theorem tail (hj : j ≤ ticks (tick d N) (1/t^880)) :
    Exceptional.tail N j (t^510) (scaleB d L) (t^150) ≤ 1/(d:ℝ)^10 := by
  rw [eqB]
  apply (tail_bound (Nat.cast_pos.mp h.np) (small h) (variance_ok h hj)).trans
  have hd := h.dp
  have he : exp (-(t^150 / 4)) ≤ 1/(d:ℝ)^11 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by positivity),← log_le_log_iff
      (by positivity) (exp_pos _),log_pow,Real.log_exp,Nat.cast_ofNat]
    linarith only [h.log_le,h.lm,h.lp,le_self_pow₀ h.tpos (show 150 ≠ 0 by decide)]
  apply (mul_le_mul (by linarith only [h.t6,h.td] : 2 ≤ (d:ℝ)) he
    (exp_pos _).le hd.le).trans
  rw [show 11=10+1 from rfl,pow_succ]
  field_simp; norm_num

theorem flag (hj : j ≤ ticks (tick d N) (1/t^880)) :
    Exceptional.tail N j (t^510) (scaleB d L) (t^150) / tol t ≤ 1/(d:ℝ)^8 := by
  have ht := h.tp
  have hd := h.dp
  have tt : t^390 ≤ (d:ℝ)^2 := by
    rw [h.root,← pow_mul]; exact pow_le_pow_right₀ h.tpos (by decide)
  rw [tol,one_div,div_inv_eq_mul]
  refine (mul_le_mul (tail h hj) tt (pow_pos ht _).le (by positivity)).trans ?_
  rw [show 10 = 8+2 from rfl, pow_add]
  field_simp; norm_num

open FrozenBudget SegmentBudget
omit h in
private theorem calculate (hn : 0 < (N:ℝ)) (u : ℝ) :
    costBound N j (8800*d) (t^510) (scaleB d L) (factor d)
       (j * (t^290/t^510 + u) + l) =
    duration N j (1/d^20) * (1441792000*d +
      L^2 * (3686400 * (t^510 + log 2) + 12800*N*(t^290/t^510 + u))) +
    12800 * N * L^2 * duration N l (1/d^20) := by
  unfold costBound factor scaleB activeCost SegmentBudget.rate duration
  push_cast
  field_simp
  ring

set_option maxRecDepth 16000 in
theorem drift (largeC : 2000000000 ≤ C)
    (hj : j ≤ ticks (tick d N) (1/t^880))
    (hl : l ≤ ticks (tick d N) (1/t^1013)) :
    GuardedWalk.budget N j (8800*d) l (t^290) (t^510) (scaleB d L) (factor d) (t^150)
       ≤ fee C d L t N := by
  let u := Exceptional.tail N j (t^510) (scaleB d L) (t^150)
  have ht := h.tp
  have hd := h.dp
  have hp := h.lp
  have hn := h.np
  have hu : 0 < u := mul_pos (by norm_num) (exp_pos _)
  have ho : 0 < log 2 := log_pos (by norm_num)
  have ho' : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hR : t^290/t^510 + u ≤ 2/t^220 := by
    have eq : t^290/t^510 = 1/t^220 := by
      rw [show 510=290+220 from rfl,pow_add]
      field_simp
    have hr : u ≤ 1/t^220 := by
      apply (tail h hj).trans
      apply one_div_le_one_div_of_le (pow_pos ht _)
      rw [h.root,← pow_mul]
      exact pow_le_pow_right₀ h.tpos (by decide)
    rw [eq,show 2/t^220 = 1/t^220 + 1/t^220 by ring]; exact add_le_add_right hr _
  have hh : 12800*N*(t^290/t^510 + u) ≤ 25600*(N/t^220) := by
    apply (mul_le_mul_of_nonneg_left hR (show (0:ℝ) ≤ 12800*N by positivity)).trans
    apply le_of_eq; ring
  have hL : 3686400 * (t^510 + log 2) + 12800*N*(t^290/t^510 + u) ≤
      C * (1 + t^510 + N/t^220) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right largeC (by positivity))
    linarith only [hh,ho',pow_pos ht 510,show 0 ≤ N/t^220 by positivity]
  have hM : 1441792000*d + L^2 * (3686400 * (t^510 + log 2) +
      12800*N*(t^290/t^510 + u)) ≤ C * (d+L^2*(1+t^510+N/t^220)) := by
    linarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg L),
      mul_le_mul_of_nonneg_right largeC hd.le,hd]
  unfold GuardedWalk.budget
  rw [calculate hn]
  apply (add_le_add (mul_le_mul (cap ht hd hn hj) hM (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [largeC] : 12800 ≤ C) hn.le)
      (sq_nonneg L)) (cap ht hd hn hl) (by unfold duration; positivity)
        (by have := h.cp; positivity))).trans
  apply le_of_eq
  unfold fee
  ring

end SampleCompression.SegmentScale
end
