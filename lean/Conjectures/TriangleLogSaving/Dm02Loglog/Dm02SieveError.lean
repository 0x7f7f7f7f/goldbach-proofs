import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Mertens
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Loss

/-! 互素和估计的误差控制。允许整数 M 随 D 在四次方范围内变化。 -/

open Finset Real Filter Topology
namespace DM02
noncomputable section

variable {η δ : ℝ} {D : ℕ}

theorem few_factors (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ M : ℕ, 0 < M → M ≤ D^4 →
      (M.primeFactors.card:ℝ) ≤ δ*log D := by
  obtain ⟨B,hB,hB'⟩ := ((logD_top.eventually_gt_atTop (8/δ)).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [logD_top.eventually_ge_atTop (2*B/δ),eventually_gt_atTop 0]
    with D hD hd M hm hM
  have hu : (B:ℝ)^(M.primeFactors.card-B) ≤ (D:ℝ)^4 := by
    exact_mod_cast (omega_large_bound B hm).trans hM
  have h := log_le_log (by positivity) hu
  rw [log_pow,log_pow,Nat.cast_ofNat] at h
  have hv := mul_le_mul_of_nonneg_left hB.le (Nat.cast_nonneg (α:=ℝ) (M.primeFactors.card-B))
  rw [← mul_div_assoc,div_le_iff₀ hδ] at hv
  have hx : (M.primeFactors.card:ℝ) ≤ B + ↑(M.primeFactors.card-B : ℕ) := by
    exact_mod_cast (show M.primeFactors.card ≤ B + (M.primeFactors.card-B) by omega)
  have hB0 := (div_le_iff₀ hδ).mp hD
  linarith [mul_le_mul_of_nonneg_right h hδ.le]

theorem factors_vs_cut (he : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ M : ℕ, 0 < M → M ≤ D^4 →
      (M.primeFactors.card:ℝ) ≤ δ*cut η D := by
  filter_upwards [few_factors (show 0 < δ*η/2 by positivity),
    (cut_top he).eventually_ge_atTop 1] with D h hd M hm hM
  have hy : 1 ≤ (cut η D:ℝ) := by exact_mod_cast hd
  have hc : η*log D ≤ 2*cut η D := by
    have h' : η*log D < (cut η D:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  linarith [h M hm hM,mul_le_mul_of_nonneg_left hc hδ.le]

theorem modest_error :
    ∀ᶠ D : ℕ in atTop, ∀ M : ℕ, 0 < M → M ≤ D^4 →
      (2:ℝ)^M.primeFactors.card ≤ √(D:ℝ) := by
  filter_upwards [few_factors (by norm_num : (0:ℝ) < 1/2),eventually_gt_atTop 0]
    with D h hd M hm hM
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_sqrt (by positivity)]
  have hl := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) M.primeFactors.card)
    (show log 2 ≤ 1 by linarith [log_two_lt_d9])
  linarith [h M hm hM]

theorem loglog_vs_sqrt (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, log (log D) ≤ δ*√(D:ℝ) := by
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound hδ)
  filter_upwards [hh] with D h
  rw [← Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact (log_le_self (log_natCast_nonneg _)).trans h

theorem mass_uniform (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ M : ℕ, 0 < M → M ≤ D^4 →
      |(coprimeSum M D:ℝ)*log (log D) -
        (D:ℝ)^2/2*(log (log D)*proportion M)| ≤ δ*D^2 := by
  filter_upwards [modest_error,loglog_vs_sqrt (show 0 < δ/3 by positivity),
    loglogD_top.eventually_ge_atTop 0] with D h hl hp M hm hM
  rw [show (D:ℝ)^2/2*(log (log D)*proportion M) =
    (D:ℝ)^2/2*proportion M*log (log D) by ring,← sub_mul,abs_mul,abs_of_nonneg hp]
  apply (mul_le_mul (coprime_sum_estimate hm D) hl hp (by positivity)).trans
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h M hm hM)
    (show 0 ≤ 3*(D:ℝ) by positivity)) (show 0 ≤ δ/3*√(D:ℝ) by positivity)
  apply he.trans
  rw [show 3*(D:ℝ)*√(D:ℝ)*(δ/3*√(D:ℝ)) = δ*D*(√(D:ℝ))^2 by ring,
    Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

theorem loglog_vs_cut (he : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, log (log D) ≤ δ*cut η D := by
  have hh := logD_top.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1)).bound (show 0 < δ*η/2 by positivity))
  filter_upwards [hh,(cut_top he).eventually_ge_atTop 1,loglogD_top.eventually_ge_atTop 0]
    with D h hd h0
  rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,
    abs_of_nonneg (log_natCast_nonneg _)] at h
  have hy : 1 ≤ (cut η D:ℝ) := by exact_mod_cast hd
  have ht : η*log D < (cut η D:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [mul_le_mul_of_nonneg_left (show η*log D ≤ 2*cut η D by linarith) hδ.le]

end
end DM02
