import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveFamily
-- SPDX-License-Identifier: Apache-2.0

/- Bound both tests on the difference between a prime product
and a mixture of periodic divisor models. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

namespace Family
variable (F : Family) {L U T D : ℕ} {V W R θ C : ℝ}

def primeCost (U : ℕ) (V : ℝ) := 2 * V * ((3+toll U) * Real.log U)

def cost (U : ℕ) (V W : ℝ) := primeCost U V + F.normMass * (2*((1+toll U)*W))

def majorCost (C W R : ℝ) (D T : ℕ) :=
  F.mass * ((1+64*R*T^2) * (2*rowError C W D F.high))

lemma primes_single (h : F.s = {1}) :
    F.primes = fun n => F.β 1 * clip F.low F.high mang n := by
  funext n
  rw [primes_eq,h,sum_singleton]
  simp [clip,onMultiples]

lemma primes_tested (ht : 0 < T) (hl : T < L) (hu : 1 < U)
    (hlo : T ≤ F.low) (hsp : F.splitAt T)
    (hv : 0 < V) (hb : ∀ b ∈ F.s, ‖F.β b‖ ≤ V) :
    Tested L U T (primeCost U V) F.primes := by
  have hlog : 0 < Real.log U := Real.log_pos (by exact_mod_cast hu)
  have htl := zero_lt_one.trans_le (toll_one U)
  rcases hsp with h|h
  · rw [F.primes_single h]
    have h1 := hb 1 (by simp [h])
    have ht' := (tested_mang ht hl hu).clip F.low F.high
    constructor
    · unfold primeCost
      positivity
    intro g ε hs l hL
    simp only [mul_assoc]
    rw [← mul_sum,norm_mul]
    refine (mul_le_mul h1 (ht'.bound hs l hL) (norm_nonneg _) hv.le).trans_eq ?_
    unfold primeCost
    ring
  · have h1 (a : ℕ) (ha : a < T) : F.active a = 0 :=
      ite_eq_right (fun h' => ha.not_ge (h _ h'))
    have h2 (b : ℕ) (hb : b < T) : clip F.low F.high mang b = 0 :=
      ite_eq_right (fun h' => hb.not_ge (hlo.trans (mem_Icc.mp h').1))
    have ht' := tested_conv (f:=F.active) (w:=clip F.low F.high mang) ht (ht.trans hl) hv hlog
      (fun a _ => F.active_le hv hb a) (fun _ ha => F.mang_cap (by omega : 0 < U) ha) h1 h2
    refine ht'.mono ?_
    unfold primeCost
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hlog.le
    nlinarith [mul_pos htl hv]

lemma smooth_tested (ht : 0 < T) (hl : 0 < L) (hdl : T*D ≤ L)
    (hw : 0 < W) (hs : ∀ d, ‖sieveC D d‖ ≤ W) :
    Tested L U T (F.normMass * (2*((1+toll U)*W))) (F.smooth D) := by
  have ht' := tested_divWeight (U:=U) (f:=sieveC D) ht hl hdl hw
    (fun d _ => hs d) (fun d hd => sieveC_zero hd)
  exact Tested.mix F.s (fun b => F.β b / (b:ℂ)) (F:=fun b =>
    clip (b*F.low) (b*F.high) (model D)) (fun b _ => ht'.clip _ _)

lemma rem_tested (ht : 0 < T) (hl : T < L) (hu : 1 < U) (hdl : T*D ≤ L)
    (hlo : T ≤ F.low) (hsp : F.splitAt T)
    (hv : 0 < V) (hb : ∀ b ∈ F.s, ‖F.β b‖ ≤ V)
    (hw : 0 < W) (hs : ∀ d, ‖sieveC D d‖ ≤ W) :
    Tested L U T (F.cost U V W) (F.rem D) :=
  (F.primes_tested ht hl hu hlo hsp hv hb).sub (F.smooth_tested ht (ht.trans hl) hdl hw hs)

lemma major (i : ℕ) (hc : LambdaAP C) (ht : T^2 ≤ D) (hbq : F.rough D)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W) (hr : 0 < R) (hu : 0 < U)
    (h : ¬ Minor U T R θ) :
    ‖∑ n ∈ Icc i U, F.rem D n * phaseLine θ n‖ ≤ F.majorCost C W R D T := by
  simp_rw [rem_eq,sum_mul,mul_assoc]
  rw [sum_comm,majorCost,mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  rw [← mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left (major_row _ hc ht F.positive (F.pos b hb)
    (hbq b hb) hw hr hu h) (norm_nonneg _)

lemma fourier {N : ℕ} [NeZero N] (k : ZMod N)
    (hc : LambdaAP C) (ht : T^2 ≤ D) (hbq : F.rough D)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W) (hr : 2 ≤ R) (hu : 0 < U)
    (hT : 16*(8*R^2)^9 ≤ T) (hts : Tested L U T (F.cost U V W) (F.rem D)) :
    ‖∑ n ∈ Icc L U, F.rem D n * character k n‖ ≤
      max (F.cost U V W * (1/R*U)) (F.majorCost C W R D T) := by
  by_cases h : Minor U T R (fraction k)
  · exact le_max_of_le_left (hts.bound (linear_strip hu hr hT k h) L le_rfl)
  simp_rw [character_rep]
  exact le_max_of_le_right (F.major L hc ht hbq hw (by linarith) hu h)

end Family
end Conjectures.Goldbach.Maynard11over21.Single
