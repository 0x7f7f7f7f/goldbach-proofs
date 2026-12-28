import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.SquareMeasure
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalMomentWeights
-- SPDX-License-Identifier: Apache-2.0

/-! Prime powers and spectral parameters for the discriminant. -/

section
namespace HeckeShadow.Square

open ArithmeticFunction Finset Filter Complex

noncomputable section

theorem tail_bound {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) (x : ℝ) :
    let S := ∑ i ∈ Icc 0 ⌊x⌋₊, coeff a i
    let P := ∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, coeff a p
    S - 4 * (Chebyshev.psi x - Chebyshev.theta x) ≤ P ∧ P ≤ S := by
  dsimp only
  rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,sum_filter,sum_filter,
    ← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun i _ => ?_
    split
    next hi => rw [vonMangoldt_apply_prime hi]; simp
    simpa only [sub_zero,sub_nonpos] using (bounds ha i).2
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  exact (bounds ha i).1

theorem prime_pnt {a : Nat.Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1)
    (ht : ∀ p, a p + star (a p) = ShimuraPos.traceP p.val) :
    Tendsto (fun x : ℝ => (∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, coeff a p) / x)
      atTop (nhds 1) := by
  have hu := power_pnt ha ht
  have hl := hu.sub ((Chebyshev.tendsto_psi_div_atTop.sub
    Chebyshev.tendsto_theta_div_atTop).const_mul 4)
  rw [sub_self,mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← sub_div,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (tail_bound ha x).1 hx.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact div_le_div_of_nonneg_right (tail_bound ha x).2 hx.le

theorem tau_eq {p : ℕ} (hp : 0 < p) :
    HeckeNormalization.frozenTau p = ShimuraPos.tau p := by
  cases p with
  | zero => omega
  | succ p =>
    unfold HeckeNormalization.frozenTau ShimuraPos.tau
    rw [Polynomial.coeff_X_mul,Nat.add_sub_cancel]

theorem trace_eq {p : ℕ} (hp : 0 < p) :
    ShimuraPos.traceP p = ((4 * val p ^ 2 - 2 : ℝ) : ℂ) := by
  have h : (ShimuraPos.tau p : ℝ)^2 / (p:ℝ)^11 = 4 * val p ^ 2 := by
    rw [← tau_eq hp,← Int.cast_pow,val_num hp,denSq_cast]
    have h0 : (0:ℝ) < p := by exact_mod_cast hp
    field_simp
  have h' := congrArg (fun x : ℝ => ((x-2:ℝ):ℂ)) h
  unfold ShimuraPos.traceP
  push_cast at h' ⊢
  exact h'

theorem prime_value {a : Nat.Primes → ℂ} (ht : ∀ p, a p + star (a p) = ShimuraPos.traceP p.val)
    {p : ℕ} (hp : p.Prime) :
    coeff a p = 4 * (wt p * val p ^ 2) := by
  let q : Nat.Primes := ⟨p,hp⟩
  have h := ht q
  rw [trace_eq hp.pos] at h
  have he := congrArg Complex.re h
  simp only [add_re,star_def,conj_re,ofReal_re] at he
  have hq : coeff a p = Real.log p * (2 + 2 * (a q).re) := coeff_prime a q
  rw [hq,wt]
  change (a q).re + (a q).re = 4 * val p ^ 2 - 2 at he
  linarith only [congrArg (fun y => Real.log p * y) he]

/-- The true second moment of normalized Ramanujan coefficients.
All limits here are unconditional. -/
theorem second_moment :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, wt p * val p ^ 2) / (n:ℝ))
      atTop (nhds (1/4:ℝ)) := by
  choose a ha ht using ShimuraPos.root
  have h := ((prime_pnt ha ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))).div_const 4
  refine h.congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [Nat.floor_natCast,Nat.primesLE_eq_filter_range,Nat.range_succ_eq_Icc_zero]
  have he : (∑ p ∈ (Icc 0 n).filter Nat.Prime, coeff a p) =
      4 * ∑ p ∈ (Icc 0 n).filter Nat.Prime, wt p * val p ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp => prime_value ht (mem_filter.mp hp).2
  rw [he]
  ring

end

end HeckeShadow.Square
end
section
namespace HeckeShadow.Square

open Finset Filter

noncomputable section

theorem val_sq_le {p : ℕ} (hp : p.Prime) : val p ^ 2 ≤ 1 := by
  obtain ⟨a,ha,ht⟩ := ShimuraPos.root ⟨p,hp⟩
  change a + star a = ShimuraPos.traceP p at ht
  rw [trace_eq hp.pos] at ht
  have h := congrArg Complex.re ht
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.ofReal_re] at h
  linarith [(le_abs_self _).trans (Complex.abs_re_le_norm a)]

theorem val_all {p : ℕ} (hp : p.Prime) : |val p| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  simpa only [sq_abs,one_pow] using val_sq_le hp
end
end HeckeShadow.Square
end
section
namespace HeckeShadow.Linear

open Complex MordellHecke Filter
open scoped ComplexConjugate

noncomputable section

def alpha (p : Nat.Primes) := cexp ((Real.arccos (val p.val):ℂ) * I)

theorem norm_alpha (p : Nat.Primes) : ‖alpha p‖ = 1 := norm_exp_ofReal_mul_I _

theorem alpha_pair (p : Nat.Primes) :
    alpha p + conj (alpha p) = ((2 * val p.val:ℝ):ℂ) := by
  obtain ⟨hl,hr⟩ := abs_le.mp (Square.val_all p.property)
  rw [add_conj,alpha,exp_ofReal_mul_I_re,Real.cos_arccos hl hr]

theorem alpha_conj (p : Nat.Primes) : alpha p * conj (alpha p) = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,norm_alpha,one_pow,ofReal_one]

theorem alpha_trace (p : Nat.Primes) :
    alpha p ^ 2 + conj (alpha p ^ 2) = ShimuraPos.traceP p.val := by
  rw [Square.trace_eq p.property.pos,map_pow, show
    (4 * val p.val ^ 2 - 2:ℝ) = (2 * val p.val)^2 - 2 by ring,
    ofReal_sub,ofReal_pow,← alpha_pair,ofReal_ofNat]
  linear_combination -2 * alpha_conj p


theorem prime_rec (p : Nat.Primes) (n : ℕ) :
    a (p.val^(n+2)) = a p.val * a (p.val^(n+1)) - (p.val:ℂ)^11 * a (p.val^n) := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  have h := fourierRecurrence p.property (p.val^(n+1))
  rw [ite_eq_left (dvd_pow_self _ (Nat.succ_ne_zero _)),pow_succ' p.val n,
    Nat.mul_div_cancel_left _ p.property.pos] at h
  rw [pow_succ' p.val (n+1),pow_succ' p.val n]
  exact eq_sub_of_add_eq h
end
end HeckeShadow.Linear
end
section
namespace HeckeShadow.Linear

open Complex Filter ShimuraPos
open scoped ComplexConjugate

noncomputable section

theorem invert_log {F G : ℂ → ℂ} (hu : ∀ w ∈ U, F w * G w = 1)
    {s : ℂ} (hs : s ∈ U) (hd : DifferentiableAt ℂ G s) :
    logDeriv G s = -logDeriv F s := by
  have hn : G s ≠ 0 := (mul_ne_zero_iff.mp (show F s * G s ≠ 0 by
    rw [hu s hs]; exact one_ne_zero)).2
  have hh : F =ᶠ[nhds s] fun w => (G w)⁻¹ := by
    filter_upwards [op.mem_nhds hs] with w hw
    exact eq_inv_of_mul_eq_one_left (hu w hw)
  rw [logDeriv_apply,logDeriv_apply,hh.deriv_eq,hh.eq_of_nhds,deriv_fun_inv'' hd hn]
  field_simp


def beta (p : Nat.Primes) := alpha p ^ 2

theorem norm_beta (p : Nat.Primes) : ‖beta p‖ = 1 := by
  rw [beta,norm_pow,norm_alpha,one_pow]
end
end HeckeShadow.Linear
end
section
namespace HeckeShadow.Linear

open Finset Filter

noncomputable section

theorem theta :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, wt p) / (n:ℝ))
      atTop (nhds 1) := by
  have h := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact h.congr fun n => by simp [Function.comp_apply,Chebyshev.theta_eq_sum_primesLE_log,wt]
end
end HeckeShadow.Linear
end
