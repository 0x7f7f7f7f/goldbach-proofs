import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartSums
import Mathlib.Analysis.Complex.RealDeriv

open Finset
open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

variable {B : Base} {v w f : ℝ → ℝ} {A H : ℝ}

theorem ofReal_smooth_iff :
    ContDiff ℝ ∞ (fun x => (f x : ℂ)) ↔ ContDiff ℝ ∞ f := by
  constructor
  · intro h
    exact Complex.reCLM.contDiff.comp h
  · intro h
    exact Complex.ofRealCLM.contDiff.comp h

theorem ofReal_deriv (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    iteratedDeriv i (fun x => (f x : ℂ)) = fun x => Complex.ofReal (iteratedDeriv i f x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd := (contDiff_infty.mp hf (i+1)).differentiable_iteratedDeriv i
      (Nat.cast_lt.mpr i.lt_succ_self) x
    exact hd.hasDerivAt.ofReal_comp.deriv

theorem ofReal_deriv_norm (hf : ContDiff ℝ ∞ f) (i : ℕ) (x : ℝ) :
    ‖iteratedDeriv i (fun y => (f y : ℂ)) x‖ = |iteratedDeriv i f x| := by
  rw [ofReal_deriv hf]
  simp

theorem ofReal_sum (hf : ContDiff ℝ ∞ f) (H x : ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), ‖iteratedDeriv i (fun y => (f y : ℂ)) x‖ /
      (H^i * (i.factorial : ℝ)^2)) =
    ∑ i ∈ range (N+1), |iteratedDeriv i f x| / (H^i * (i.factorial : ℝ)^2) := by
  simp only [ofReal_deriv_norm hf]

theorem gStar_complex_sum_le (B : Base) (hA : 0 ≤ A) (hH : 0 < H)
    (h : ∀ i y, ‖iteratedDeriv i (fun t =>
      (pair B (seed B (bump 0.04)) false true t : ℂ)) y‖ ≤ A * (H^i * (i.factorial : ℝ)^2))
    (x : ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), ‖iteratedDeriv i (fun y => (gStar B y : ℂ)) x‖ /
      ((8*H)^i * (i.factorial : ℝ)^2)) ≤ 32 * H * A * B.α⁻¹ := by
  rw [ofReal_sum (gStar_spec B).2.2.2]
  apply gStar_sum_le B hA hH _ x N
  intro i y
  rw [← ofReal_deriv_norm ((prepared_seed B).pair_smooth false true)]
  rw [mul_assoc]
  exact h _ _

theorem Prepared.defect_smooth (p : Prepared B v) : ContDiff ℝ ∞ (defect B v) :=
  (period_smooth (p.two_radius.mono (by norm_num)) p.two_smooth).sub
    (period_smooth p.balance.support p.smooth)

theorem Prepared.defect_complex_sum_le (p : Prepared B v) (q : Prepared B w)
    (hA : 0 ≤ A) (hH : 0 < H)
    (h : ∀ i y, ‖iteratedDeriv i (fun t => ((pair B v false true - pair B w false true) t : ℂ)) y‖ ≤
      A * (H^i * (i.factorial : ℝ)^2))
    (x : ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), ‖iteratedDeriv i (fun y => ((defect B v - defect B w) y : ℂ)) x‖ /
      ((8*H)^i * (i.factorial : ℝ)^2)) ≤ 32 * H * A * B.α⁻¹ := by
  have hs : ContDiff ℝ ∞ (defect B v - defect B w) := p.defect_smooth.sub q.defect_smooth
  have ht : ContDiff ℝ ∞ (pair B v false true - pair B w false true) :=
    (p.pair_smooth _ _).sub (q.pair_smooth _ _)
  rw [ofReal_sum hs]
  apply p.defect_sum_le q hA hH _ x N
  intro i y
  rw [← ofReal_deriv_norm ht]
  rw [mul_assoc]
  exact h _ _

end
end P61.Base.Seed
