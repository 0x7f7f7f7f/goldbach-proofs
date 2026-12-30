import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Core
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.AreaDyadic

noncomputable section
open Finset
namespace PotentialRange

private theorem kernel_multichoose_step (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.multichoose a (n + 1) =
      (a + n) * Ring.multichoose a n := by
  simpa only [Ring.multichoose_eq, Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ,
    ← add_assoc, add_sub_cancel_right, Nat.add_sub_cancel, Ring.choose_one_right,
    Nat.cast_zero, zero_add]
    using Ring.choose_smul_choose (a + n) (n := n + 1) (k := 1) (by omega)

private theorem kernel_multichoose_pos {a c : ℝ} (ha : -1 < a) (hc : 0 < c * a) (n : ℕ) :
    0 < c * Ring.multichoose a (n + 1) := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have h : 0 < a + ((n+1 : ℕ) : ℝ) := by
      rw [Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply pos_of_mul_pos_right _ (show 0 ≤ ((n + 1 : ℕ) : ℝ) + 1 by positivity)
    rw [mul_left_comm, kernel_multichoose_step, mul_left_comm]
    exact mul_pos h ih

private theorem kernel_arg {r : ℝ} (hr : 0 < r) (h2 : r ≤ 2) :
    |1 - r^2 / 4| < 1 := by
  rw [abs_of_nonneg (by nlinarith : 0 ≤ 1 - r^2 / 4)]
  nlinarith

private theorem kernel_rpow_sum (s : ℝ) {r : ℝ} (hr : 0 < r) (h2 : r ≤ 2) :
    HasSum (fun n : ℕ => (2:ℝ)^(-s) * Ring.multichoose (s/2) n * (1 - r^2/4)^n)
      (r^(-s)) := by
  let q := 1 - r^2 / 4
  have hmem : q ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using kernel_arg hr h2
  have h : HasSum (fun n => Ring.multichoose (s/2) n * q^n) (1 / (1-q)^(s/2)) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
      Ring.multichoose_eq] using
      (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (s/2)).hasSum hmem
  have he : (2:ℝ)^(-s) * (1 / (1-q)^(s/2)) = r^(-s) := by
    rw [show 1 - q = (r/2)^2 by unfold q; ring, Real.rpow_div_two_eq_sqrt _ (sq_nonneg _),
      Real.sqrt_sq (by positivity), one_div, ← Real.rpow_neg (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), show 2 * (r/2) = r by ring]
  simpa only [← mul_assoc, he] using h.mul_left ((2:ℝ)^(-s))

private theorem kernel_log_sum {r : ℝ} (hr : 0 < r) (h2 : r ≤ 2) :
    HasSum (fun n : ℕ => (if n = 0 then -Real.log 2 else (1/2)/(n:ℝ)) * (1 - r^2/4)^n)
      (-Real.log r) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, ite_true, pow_zero, mul_one, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
  convert (Real.hasSum_pow_div_log_of_abs_lt_one (kernel_arg hr h2)).mul_left (1/2) using 1
  · ext n
    ring
  · rw [show 1 - (1 - r^2/4) = (r/2)^2 by ring, Real.log_pow, Real.log_div hr.ne' (by norm_num)]
    push_cast
    ring

private theorem kernel_series_interior {s : ℝ} (hs : -2 < s) :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 < n → 0 < a n) ∧
      ∀ r : ℝ, 0 < r → r ≤ 2 → HasSum (fun n : ℕ => a n * (1 - r^2/4)^n) (kernel s r) := by
  by_cases h0 : s = 0
  · subst s
    refine ⟨fun n => if n = 0 then -Real.log 2 else (1/2)/(n:ℝ), ?_, ?_⟩
    · intro n hn
      simp only [ite_eq_right hn.ne']
      positivity
    · intro r hr h2
      simpa [kernel] using kernel_log_sum hr h2
  let c : ℝ := if 0 < s then (2:ℝ)^(-s) else -((2:ℝ)^(-s))
  have hc : 0 < c * (s/2) := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [show c = -((2:ℝ)^(-s)) from ite_eq_right hn.not_gt]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) (by linarith)
    · rw [show c = (2:ℝ)^(-s) from ite_eq_left hp]
      positivity
  refine ⟨fun n => c * Ring.multichoose (s/2) n, ?_, ?_⟩
  · rintro (_ | n) hn
    · omega
    · exact kernel_multichoose_pos (by linarith) hc n
  · intro r hr h2
    by_cases h : 0 < s
    · simpa [kernel, c, h] using kernel_rpow_sum s hr h2
    · simpa [kernel, c, h, h0] using (kernel_rpow_sum s hr h2).neg

theorem kernel_series {s : ℝ} (hs : -2 < s) :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 < n → 0 < a n) ∧
      (∀ r : ℝ, 0 < r → r ≤ 2 → HasSum (fun n : ℕ => a n * (1 - r^2 / 4)^n) (kernel s r)) ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ 2 → (0 ≤ s → 0 < r) → ∀ M : ℕ, 1 ≤ M →
        (∑ n ∈ range M, a n * (1 - r^2 / 4)^n) ≤ kernel s r) := by
  obtain ⟨a, ha, hsum⟩ := kernel_series_interior hs
  refine ⟨a, ha, hsum, ?_⟩
  intro r hr h2 hadm M hM
  let P (x : ℝ) := ∑ n ∈ range M, a n * (1 - x^2 / 4)^n
  have hsub : Set.Ioc (0:ℝ) 2 ⊆ { x | P x ≤ kernel s x } := by
    intro x hx
    obtain ⟨hx0, hx2⟩ := hx
    refine sum_le_hasSum _ ?_ (hsum x hx0 hx2)
    intro n hn
    rw [mem_range] at hn
    exact mul_nonneg (ha n (by omega)).le (pow_nonneg (by nlinarith) _)
  by_cases hr0 : 0 < r
  · exact hsub ⟨hr0, h2⟩
  have hs0 : s < 0 := lt_of_not_ge fun h => hr0 (hadm h)
  have hk : Continuous (kernel s) := by
    have e : kernel s = fun x : ℝ => -(x^(-s)) := by
      ext x
      simp [kernel, hs0.not_gt, hs0.ne]
    rw [e]
    exact (continuous_id.rpow_const (p := -s) (fun _ => Or.inr (neg_nonneg.mpr hs0.le))).neg
  have hP : Continuous P := by unfold P; fun_prop
  have hcl := closure_minimal hsub (isClosed_le hP hk)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 2)] at hcl
  exact hcl ⟨hr, h2⟩

end PotentialRange
end

noncomputable section
open Finset MeasureTheory

namespace PotentialRange

/-- Uniform radial moment discrepancy, with a threshold independent of the centre. -/
def MacroMoments {d : ℕ} (μ : Measure (Point d)) (s : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) →
    ∀ x : Fin N → Point d, best s x → ∀ z : Point d, sphere z →
      |(∑ i, (1 - chord z (x i)^2/4)^n) / (N:ℝ) -
        ∫ y, (1 - chord z y^2/4)^n ∂μ| < ε

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ} {s : ℝ}

/- A one-sided polynomial approximation keeps the error out of the lower bound. -/
private theorem density_cutoff {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ r : ℝ, 0 ≤ r → r ≤ 2 →
      (if r ≤ a then (1:ℝ) else 0) ≤ p.eval (1-r^2/4) ∧
      p.eval (1-r^2/4) ≤ (if r ≤ b then (1:ℝ) else 0) + ε := by
  let g := fun u : ℝ => min 1 (max 0 ((b^2 - 4*(1-u))/(b^2-a^2)))
  have hden : 0 < b^2-a^2 := by nlinarith
  have cont : Continuous g := by unfold g; fun_prop
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g cont.continuousOn
    (ε/2) (by positivity)
  refine ⟨p + Polynomial.C (ε/2), fun r hr hr2 => ?_⟩
  let u := 1-r^2/4
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by
    unfold u
    constructor <;> nlinarith
  have hlo : (if r ≤ a then (1:ℝ) else 0) ≤ g u := by
    split_ifs with h
    · refine le_min le_rfl (le_max_of_le_right ((le_div_iff₀ hden).2 ?_))
      unfold u
      nlinarith
    · exact le_min zero_le_one (le_max_left _ _)
  have hhi : g u ≤ (if r ≤ b then (1:ℝ) else 0) := by
    split_ifs with h
    · exact min_le_left _ _
    · refine min_le_of_right_le (max_le le_rfl ((div_le_iff₀ hden).2 ?_))
      unfold u
      nlinarith
  rw [Polynomial.eval_add, Polynomial.eval_C]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hp u hu)
  exact ⟨by linarith only [hlo,h₁], by linarith only [hhi,h₂]⟩

variable (μ : Measure (Point d)) [IsProbabilityMeasure μ]

private theorem density_chord_continuous (z : Point d) : Continuous (chord z) := by
  unfold chord
  fun_prop

private theorem density_poly_integrable (hae : ∀ᵐ y ∂μ, sphere y)
    (p : Polynomial ℝ) {z : Point d} (hz : sphere z) :
    Integrable (fun y => p.eval (1 - chord z y^2 / 4)) μ := by
  have hc : Continuous (fun y => 1 - chord z y^2 / 4) :=
    continuous_const.sub (((density_chord_continuous z).pow 2).div_const 4)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuousOn
  refine (integrable_const M).mono' (p.continuous.comp hc).aestronglyMeasurable ?_
  filter_upwards [hae] with y hy
  exact hM _ ⟨by linarith only [chord_sq_bound hz hy], by linarith only [sq_nonneg (chord z y)]⟩

private theorem density_poly_moments (hae : ∀ᵐ y ∂μ, sphere y) (hm : MacroMoments μ s)
    (p : Polynomial ℝ) : ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) → ∀ x : Fin N → Point d, best s x →
      ∀ z : Point d, sphere z →
      |(∑ i, p.eval (1 - chord z (x i)^2/4)) / (N:ℝ) -
        ∫ y, p.eval (1 - chord z y^2/4) ∂μ| < ε := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro ε he
    obtain ⟨P,hP⟩ := hp (ε/2) (by positivity)
    obtain ⟨Q,hQ⟩ := hq (ε/2) (by positivity)
    refine ⟨max P Q, fun N hn hN x hx z hz => ?_⟩
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hP N hn (lt_of_le_of_lt (le_max_left _ _) hN) x hx z hz)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (hQ N hn (lt_of_le_of_lt (le_max_right _ _) hN) x hx z hz)
    simp only [Polynomial.eval_add, sum_add_distrib, add_div]
    rw [integral_add (density_poly_integrable μ hae p hz) (density_poly_integrable μ hae q hz)]
    exact abs_lt.mpr ⟨by linarith only [h₁,h₃], by linarith only [h₂,h₄]⟩
  | monomial n a =>
    intro ε he
    obtain ⟨T,hT⟩ := hm n (ε / (|a|+1)) (by positivity)
    refine ⟨T, fun N hn hN x hx z hz => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hT N hn hN x hx z hz).le (abs_nonneg a)
    have hb : |a| * (ε / (|a|+1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith
    simp only [Polynomial.eval_monomial, ← mul_sum, integral_const_mul, mul_div_assoc,
      ← mul_sub, abs_mul]
    exact hmul.trans_lt hb

private theorem density_ball_integrable (z : Point d) (r : ℝ) :
    Integrable (fun y => if chord z y ≤ r then (1:ℝ) else 0) μ ∧
    (∫ y, if chord z y ≤ r then (1:ℝ) else 0 ∂μ) = μ.real {y | chord z y ≤ r} := by
  have hm : MeasurableSet {y | chord z y ≤ r} :=
    measurableSet_le (density_chord_continuous z).measurable measurable_const
  constructor
  · refine ((integrable_const (μ := μ) (1:ℝ)).indicator hm).congr ?_
    filter_upwards with y
    simp only [Set.indicator, Set.mem_ofPred_eq]
  · simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
      integral_indicator_one (μ := μ) hm

/- A positive polynomial between two concentric indicators, up to half the
allowed error, compares the two measures in both directions. -/
private theorem density_transfer (hae : ∀ᵐ y ∂μ, sphere y) (hm : MacroMoments μ s)
    {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < ε) :
    ∃ T : ℝ, ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) → ∀ x : Fin N → Point d, best s x →
      ∀ z : Point d, sphere z →
        μ.real {y | chord z y ≤ a} ≤ population x z b / (N:ℝ) + ε ∧
        population x z a / (N:ℝ) ≤ μ.real {y | chord z y ≤ b} + ε := by
  obtain ⟨p,hp⟩ := density_cutoff ha hab (show 0 < ε/2 by positivity)
  obtain ⟨T,hT⟩ := density_poly_moments μ hae hm p (ε/2) (by positivity)
  refine ⟨T, fun N hn hN x hx z hz => ?_⟩
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let f := fun y : Point d => p.eval (1 - chord z y ^ 2 / 4)
  have hf : Integrable f μ := density_poly_integrable μ hae p hz
  have hnear (y : Point d) (hy : sphere y) :
      (if chord z y ≤ a then (1:ℝ) else 0) ≤ f y ∧
      f y ≤ (if chord z y ≤ b then (1:ℝ) else 0) + ε/2 :=
    hp _ (chord_nn z y) (chord_upper hz hy)
  obtain ⟨hia, hma⟩ := density_ball_integrable μ z a
  obtain ⟨hib, hmb⟩ := density_ball_integrable μ z b
  have hlo : μ.real {y | chord z y ≤ a} ≤ ∫ y, f y ∂μ := by
    rw [← hma]
    refine integral_mono_ae hia hf ?_
    filter_upwards [hae] with y hy
    exact (hnear y hy).1
  have hhi : (∫ y, f y ∂μ) ≤ μ.real {y | chord z y ≤ b} + ε/2 := by
    calc
      _ ≤ ∫ y, (if chord z y ≤ b then (1:ℝ) else 0) + ε/2 ∂μ := by
        refine integral_mono_ae hf (hib.add (integrable_const _)) ?_
        filter_upwards [hae] with y hy
        exact (hnear y hy).2
      _ = _ := by rw [integral_add hib (integrable_const _), hmb]; simp
  have hnlo : population x z a / (N:ℝ) ≤ (∑ i, f (x i)) / (N:ℝ) :=
    div_le_div_of_nonneg_right (sum_le_sum (fun i _ => (hnear _ (hx.1.1 i)).1)) hn0.le
  have hnhi : (∑ i, f (x i)) / (N:ℝ) ≤ population x z b / (N:ℝ) + ε/2 := by
    have hsum : (∑ i, f (x i)) ≤ population x z b + (N:ℝ)*(ε/2) := by
      simpa [population, sum_add_distrib] using
        sum_le_sum (s := univ) (fun i _ => (hnear _ (hx.1.1 i)).2)
    refine (div_le_div_of_nonneg_right hsum hn0.le).trans_eq ?_
    rw [add_div, mul_comm (N:ℝ), mul_div_cancel_right₀ _ hn0.ne']
  have heq : |(∑ i, f (x i)) / (N:ℝ) - ∫ y, f y ∂μ| < ε/2 := hT N hn hN x hx z hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp heq
  exact ⟨by linarith only [hlo,hnhi,h₁], by linarith only [hhi,hnlo,h₂]⟩

private theorem density_population_mono {N : ℕ} (x : Fin N → Point d) (z : Point d)
    {a b : ℝ} (hab : a ≤ b) : population x z a ≤ population x z b := by
  refine sum_le_sum (fun i _ => ?_)
  by_cases ha : chord z (x i) ≤ a
  · simp [ha, ha.trans hab]
  · simp only [ite_eq_right ha]
    split <;> norm_num

/- One threshold works throughout an open band of comparable radii. -/
private theorem density_band (hae : ∀ᵐ y ∂μ, sphere y) (hm : MacroMoments μ s)
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (balls : ∀ z : Point d, sphere z → ∀ r : ℝ, 0 < r → r ≤ 2 →
      2*l*r^d ≤ μ.real {y | chord z y ≤ r} ∧ μ.real {y | chord z y ≤ r} ≤ u/2*r^d)
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    ∃ T : ℝ, ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) → ∀ x : Fin N → Point d, best s x →
      ∀ t ∈ Set.Ioo (r/2) (2*r), densityAt x (l/8^d) ((u+2)*8^d) t := by
  obtain ⟨P,hP⟩ := density_transfer μ hae hm (a := r/4) (b := r/2)
    (ε := l*(r/4)^d) (by positivity) (by linarith) (by positivity)
  obtain ⟨Q,hQ⟩ := density_transfer μ hae hm (a := 2*r) (b := 4*r)
    (ε := (4*r)^d) (by positivity) (by linarith) (by positivity)
  refine ⟨max P Q, fun N hn hN x hx t ht z hz => ?_⟩
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht0 : 0 < t := by linarith only [hr,ht.1]
  constructor
  · have hnear := (hP N hn (lt_of_le_of_lt (le_max_left _ _) hN) x hx z hz).1
    have hball := (balls z hz (r/4) (by positivity) (by linarith)).1
    have hmain : l*(r/4)^d ≤ population x z (r/2) / (N:ℝ) := by
      linarith only [hnear,hball]
    have hpow : (t/8)^d ≤ (r/4)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith only [ht.2]) d
    calc
      _ = (l*(t/8)^d)*(N:ℝ) := by rw [div_pow]; ring
      _ ≤ (l*(r/4)^d)*(N:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hl.le) hn0.le
      _ ≤ population x z (r/2) := (le_div_iff₀ hn0).mp hmain
      _ ≤ _ := density_population_mono x z ht.1.le
  · have hfar := (hQ N hn (lt_of_le_of_lt (le_max_right _ _) hN) x hx z hz).2
    have hball : μ.real {y | chord z y ≤ 4*r} ≤ (u+1)*(4*r)^d := by
      rcases le_or_gt (4*r) 2 with h | h
      · refine (balls z hz (4*r) (by positivity) h).2.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · refine measureReal_le_one.trans ?_
        exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
    have hmain : population x z (2*r) / (N:ℝ) ≤ (u+2)*(4*r)^d := by
      linarith only [hfar,hball]
    have hpow : (4*r)^d ≤ (8*t)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith only [ht.1]) d
    calc
      _ ≤ population x z (2*r) := density_population_mono x z ht.2.le
      _ ≤ (u+2)*(4*r)^d*(N:ℝ) := (div_le_iff₀ hn0).mp hmain
      _ ≤ (u+2)*(8*t)^d*(N:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hn0.le
      _ = _ := by rw [mul_pow]; ring

/-- Uniform radial moments and two-sided ball estimates imply density at large scales.
Only finitely many polynomial cutoffs are needed above any given positive scale. -/
theorem large_scale_density_of_moments (hd : 2 ≤ d) (hae : ∀ᵐ y ∂μ, sphere y)
    (hb : ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ z : Point d, sphere z → ∀ r : ℝ, 0 < r → r ≤ 2 →
      2*l*r^d ≤ μ.real {y | chord z y ≤ r} ∧ μ.real {y | chord z y ≤ r} ≤ u/2*r^d)
    (hm : MacroMoments μ s) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ,
      ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) → ∀ x : Fin N → Point d, best s x →
        ∀ r, δ ≤ r → r ≤ 2 → densityAt x l u r := by
  obtain ⟨l,u,hl,hlu,balls⟩ := hb
  have hu := hl.trans hlu
  have hscale : 0 < (8:ℝ)^d := zero_lt_one.trans (one_lt_pow₀ (by norm_num) (by omega))
  refine ⟨l/8^d,(u+2)*8^d,div_pos hl hscale,mul_pos (by positivity) hscale,fun δ hδ => ?_⟩
  let I := Set.Icc δ 2
  let U : I → Set ℝ := fun a => Set.Ioo (a.val/2) (2*a.val)
  have hcov : I ⊆ ⋃ a : I, U a := by
    intro r hr
    have hr0 : 0 < r := hδ.trans_le hr.1
    exact Set.mem_iUnion.mpr ⟨⟨r,hr⟩,show r ∈ Set.Ioo (r/2) (2*r) from
      ⟨by linarith,by linarith⟩⟩
  obtain ⟨F,hF⟩ := (show IsCompact I from isCompact_Icc).elim_finite_subcover U
    (fun _ => isOpen_Ioo) hcov
  choose M hM using fun a : I =>
    density_band μ hae hm hl hu balls (hδ.trans_le a.property.1) a.property.2
  refine ⟨∑ a ∈ F, |M a|, fun N hn hN x hx r hr hr2 => ?_⟩
  obtain ⟨a,ha,har⟩ := Set.mem_iUnion₂.mp (hF (show r ∈ I from ⟨hr,hr2⟩))
  have hbound : M a ≤ ∑ b ∈ F, |M b| :=
    (le_abs_self (M a)).trans (single_le_sum (fun b _ => abs_nonneg (M b)) ha)
  exact hM a N hn (hbound.trans_lt hN) x hx r har

end PotentialRange
end

/-!
# A uniform moment estimate for minimizers

Use a finite tensor expansion of each radial power. Its discrepancy is bounded
by the corresponding difference of pair energies. The scalar power series
allows a fixed finite part of this energy to detect any one moment uniformly.
-/

noncomputable section
open Finset MeasureTheory Filter Topology

namespace PotentialRange
namespace MomentEstimate

variable {d N : ℕ}

def Q (n : ℕ) (z y : Point d) : ℝ := (1 - chord z y ^ 2 / 4) ^ n

theorem Q_continuous (n : ℕ) (z : Point d) : Continuous (Q n z) := by
  unfold Q chord
  fun_prop

@[simp] theorem Q_refl (n : ℕ) (z : Point d) : Q n z z = 1 := by simp [Q, chord_self]

theorem Q_integrable {μ : Measure (Point d)} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, sphere y) (n : ℕ) {z : Point d} (hz : sphere z) :
    Integrable (Q n z) μ := by
  refine (integrable_const (1 : ℝ)).mono' (Q_continuous n z).aestronglyMeasurable ?_
  filter_upwards [hae] with y hy
  have h₀ : 0 ≤ 1 - chord z y ^ 2 / 4 := by linarith [chord_sq_bound hz hy]
  rw [Real.norm_eq_abs, Q, abs_of_nonneg (pow_nonneg h₀ _)]
  exact pow_le_one₀ h₀ (by linarith [sq_nonneg (chord z y)])

theorem Q_radial {μ : Measure (Point d)} {z w : Point d}
    (hr : μ.map (chord z) = μ.map (chord w)) (n : ℕ) :
    (∫ y, Q n z y ∂μ) = ∫ y, Q n w y ∂μ := by
  let F := fun r : ℝ => (1 - r^2 / 4)^n
  have hF : Continuous F := by unfold F; fun_prop
  have h (x : Point d) : (∫ y, Q n x y ∂μ) = ∫ r, F r ∂μ.map (chord x) := by
    have hc : Continuous (chord x) := by unfold chord; fun_prop
    exact (integral_map hc.aemeasurable hF.aestronglyMeasurable).symm
  rw [h z, h w, hr]

/-- A finite real feature representation suffices for each individual degree. -/
def Features (d n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → Point d → ℝ),
    (∀ i, Continuous (f i)) ∧
    ∀ x y, sphere x → sphere y → Q n x y = ∑ i, f i x * f i y

theorem linear_features (d : ℕ) : Features d 1 := by
  let g (x : Point d) : Fin (d+2) → ℝ := Fin.cons 1 x
  let f (i : Fin (d+2)) (x : Point d) := g x i / Real.sqrt 2
  refine ⟨Fin (d+2), inferInstance, f, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [f, g, Fin.cons_zero]
      fun_prop
    · simp only [f, g, Fin.cons_succ]
      fun_prop
  intro x y hx hy
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Q, pow_one, f, div_mul_div_comm, h, ← sum_div]
  rw [Fin.sum_univ_succ, chord_sq_dot hx hy]
  simp only [g, Fin.cons_zero, Fin.cons_succ, dot]
  ring

theorem features (d n : ℕ) : Features d n := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => continuous_const, ?_⟩
    intro x y _ _
    simp [Q]
  | succ n ih =>
    obtain ⟨ι, hi, f, hf, h⟩ := ih
    obtain ⟨κ, hk, g, hg, e⟩ := linear_features d
    refine ⟨ι × κ, inferInstance, fun i x => f i.1 x * g i.2 x,
      fun i => (hf i.1).mul (hg i.2), ?_⟩
    intro x y hx hy
    rw [show Q (n+1) x y = Q n x y * Q 1 x y by simp [Q, pow_succ],
      h x y hx hy, e x y hx hy, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring

/-- The empirical second moment of the finite feature vector. -/
def pair (x : Fin N → Point d) (n : ℕ) : ℝ :=
  (∑ i, ∑ j, Q n (x i) (x j)) / (N:ℝ)^2

private theorem integrate_dot {ι : Type} [Fintype ι] {μ : Measure (Point d)}
    {f : ι → Point d → ℝ} (hf : ∀ i, Integrable (f i) μ) (v : ι → ℝ) :
    (∑ i, v i * ∫ y, f i y ∂μ) = ∫ y, ∑ i, v i * f i y ∂μ := by
  rw [integral_finsetSum _ (fun i _ => (hf i).const_mul (v i))]
  simp only [integral_const_mul]

private theorem average_dot {ι : Type} [Fintype ι] (f : ι → Point d → ℝ)
    (x : Fin N → Point d) (v : ι → ℝ) :
    (∑ i, v i * ((∑ j, f i (x j)) / (N : ℝ))) =
      (∑ j, ∑ i, v i * f i (x j)) / (N : ℝ) := by
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

theorem discrepancy {μ : Measure (Point d)} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, sphere y) {x : Fin N → Point d} (hN : 0 < (N:ℝ))
    (hx : ∀ j, sphere (x j)) (n : ℕ) {z : Point d} (hz : sphere z)
    (J : ℝ) (hJ : ∀ y, sphere y → (∫ w, Q n y w ∂μ) = J) :
    ((∑ j, Q n z (x j)) / (N:ℝ) - J)^2 ≤ pair x n - J := by
  obtain ⟨ι, hi, f, hc, h⟩ := features d n
  have hunit (y : Point d) (hy : sphere y) : ∑ i, (f i y)^2 = 1 := by
    simp only [sq, ← h y y hy hy, Q_refl]
  have hf (i : ι) : Integrable (f i) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hc i).aestronglyMeasurable ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact (single_le_sum (f := fun j => (f j y)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq
      (hunit y hy)
  let a (i : ι) := ∫ y, f i y ∂μ
  let b (i : ι) := (∑ j, f i (x j)) / (N : ℝ)
  have meanA (y : Point d) (hy : sphere y) : ∑ i, f i y * a i = J := by
    unfold a
    rw [integrate_dot hf, ← hJ y hy]
    refine integral_congr_ae ?_
    filter_upwards [hae] with w hw
    exact (h y w hy hw).symm
  have meanB (y : Point d) (hy : sphere y) :
      ∑ i, f i y * b i = (∑ j, Q n y (x j)) / (N:ℝ) := by
    unfold b
    rw [average_dot]
    congr 1
    exact sum_congr rfl (fun j _ => (h y (x j) hy (hx j)).symm)
  have AA : ∑ i, (a i)^2 = J := by
    calc
      _ = ∑ i, a i * ∫ y, f i y ∂μ := by simp only [sq, a]
      _ = ∫ y, ∑ i, a i * f i y ∂μ := integrate_dot hf a
      _ = ∫ _ : Point d, J ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        simpa only [mul_comm] using meanA y hy
      _ = J := by simp
  have AB : ∑ i, a i * b i = J := by
    rw [show (∑ i, a i * b i) = (∑ j, ∑ i, a i * f i (x j)) / (N:ℝ) from average_dot f x a]
    have aux (j : Fin N) : ∑ i, a i * f i (x j) = J := by
      simpa only [mul_comm] using meanA (x j) (hx j)
    simp [aux, hN.ne']
  have BB : ∑ i, (b i)^2 = pair x n := by
    have aux (j : Fin N) : ∑ i, b i * f i (x j) = (∑ k, Q n (x j) (x k)) / (N:ℝ) := by
      simpa only [mul_comm] using meanB (x j) (hx j)
    simp only [sq]
    rw [show (∑ i, b i * b i) = (∑ j, ∑ i, b i * f i (x j)) / (N:ℝ) from average_dot f x b]
    simp only [aux, ← sum_div, pair, sq]
    ring
  have normDiff : ∑ i, (b i - a i)^2 = pair x n - J := by
    calc
      _ = ∑ i, (b i ^ 2 - 2 * (a i * b i) + a i ^ 2) := by
        exact sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, AA, AB, BB]; ring
  have bound := sum_mul_sq_le_sq_mul_sq univ (fun i => f i z) (fun i => b i - a i)
  simp only [mul_sub, sum_sub_distrib, meanA z hz, meanB z hz, hunit z hz, normDiff,
    one_mul] at bound
  exact bound

/-- The zeroth coefficient can have either sign. It contributes the only
possible negative part of every finite truncation. -/
theorem moment_limit {s I : ℝ} {a : ℕ → ℝ} {μ : Measure (Point d)}
    [IsProbabilityMeasure μ] (hae : ∀ᵐ y ∂μ, sphere y)
    {z : Point d} (hz : sphere z) (hi : Integrable (fun y => kernel s (chord z y)) μ)
    (he : (∫ y, kernel s (chord z y) ∂μ) = I) (hp : ∀ᵐ y ∂μ, 0 < chord z y)
    (ha : ∀ n : ℕ, 0 < n → 0 < a n)
    (hsum : ∀ r : ℝ, 0 < r → r ≤ 2 → HasSum (fun n : ℕ => a n * (1 - r^2 / 4)^n) (kernel s r))
    (htr : ∀ r : ℝ, 0 ≤ r → r ≤ 2 → (0 ≤ s → 0 < r) → ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ range M, a n * (1 - r^2 / 4)^n) ≤ kernel s r) :
    Tendsto (fun M => ∑ n ∈ range (M+1), a n * ∫ y, Q n z y ∂μ) atTop (𝓝 I) := by
  let F (M : ℕ) (y : Point d) := ∑ n ∈ range (M+1), a n * Q n z y
  let K (y : Point d) := kernel s (chord z y)
  have hm (M : ℕ) : AEStronglyMeasurable (F M) μ := by
    have h : Continuous (F M) :=
      continuous_finsetSum _ (fun n _ => continuous_const.mul (Q_continuous n z))
    exact h.aestronglyMeasurable
  have hbound (M : ℕ) : ∀ᵐ y ∂μ, ‖F M y‖ ≤ |a 0| + |K y| := by
    filter_upwards [hae, hp] with y hy hpos
    have hl : a 0 ≤ F M y := by
      have h₀ : 0 ≤ 1 - chord z y ^ 2 / 4 := by linarith [chord_sq_bound hz hy]
      unfold F
      rw [sum_range_succ']
      have h : 0 ≤ ∑ n ∈ range M, a (n+1) * Q (n+1) z y :=
        sum_nonneg fun n _ => mul_nonneg (ha _ (Nat.succ_pos _)).le (pow_nonneg h₀ _)
      simpa [Q] using le_add_of_nonneg_left (a := a 0) h
    have hu : F M y ≤ K y := htr _ hpos.le (chord_upper hz hy) (fun _ => hpos) _ (Nat.succ_pos _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_le_abs (a 0), abs_nonneg (K y)],
      by linarith [le_abs_self (K y), abs_nonneg (a 0)]⟩
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun M => F M y) atTop (𝓝 (K y)) := by
    filter_upwards [hae, hp] with y hy hpos
    exact (hsum _ hpos (chord_upper hz hy)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hint (M : ℕ) : (∫ y, F M y ∂μ) =
      ∑ n ∈ range (M+1), a n * ∫ y, Q n z y ∂μ := by
    unfold F
    rw [integral_finsetSum _ (fun n _ => (Q_integrable hae n hz).const_mul (a n))]
    simp only [integral_const_mul]
  have hc := tendsto_integral_of_dominated_convergence (fun y => |a 0| + |K y|) hm
    ((integrable_const _).add hi.abs) hbound hlim
  rw [← he]
  simpa only [hint] using hc

/-- Diagonal terms are bounded at a fixed truncation. The off-diagonal
estimate allows repeated points when the exponent is negative. -/
theorem truncated_pairs {s I : ℝ} {a : ℕ → ℝ} {x : Fin N → Point d}
    (hN : 0 < (N:ℝ)) (hx : admissible s x)
    (hc : cost s x ≤ (N:ℝ) * ((N:ℝ)-1) * I)
    (htr : ∀ r : ℝ, 0 ≤ r → r ≤ 2 → (0 ≤ s → 0 < r) → ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ range M, a n * (1 - r^2 / 4)^n) ≤ kernel s r)
    (M : ℕ) :
    (∑ n ∈ range (M+1), a n * pair x n) ≤
      I + ((∑ n ∈ range (M+1), a n) - I) / (N:ℝ) := by
  let A := ∑ n ∈ range (M+1), a n
  let P (i j : Fin N) := ∑ n ∈ range (M+1), a n * Q n (x i) (x j)
  have entry (i j : Fin N) : P i j ≤
      (if i = j then A else 0) + (if i = j then 0 else kernel s (chord (x i) (x j))) := by
    by_cases e : i = j
    · simp [e, P, A]
    simp only [ite_eq_right e, zero_add]
    exact htr _ (chord_nn _ _) (chord_upper (hx.1 i) (hx.1 j))
      (fun hs => chord_pos ((hx.2 hs).ne e)) _ (Nat.succ_pos _)
  have total : (∑ i, ∑ j, P i j) ≤ (N:ℝ) * A + cost s x := by
    refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => entry i j))).trans_eq ?_
    simp [sum_add_distrib, cost]
  have reorder : (∑ n ∈ range (M+1), a n * pair x n) =
      (∑ i, ∑ j, P i j) / (N:ℝ)^2 := by
    simp only [pair, ← mul_div_assoc, mul_sum, ← sum_div]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [reorder, div_le_iff₀ (sq_pos_of_pos hN)]
  refine (total.trans (add_le_add_right hc _)).trans_eq ?_
  change (N:ℝ) * A + (N:ℝ) * ((N:ℝ)-1) * I = (I + (A - I) / (N:ℝ)) * (N:ℝ)^2
  field_simp
  ring

/-- Every positive-degree summand can be isolated from the truncated energy,
since the constant mode has discrepancy exactly zero. -/
theorem isolate {a J : ℕ → ℝ} {μ : Measure (Point d)} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, sphere y) (ha : ∀ n : ℕ, 0 < n → 0 < a n)
    (hJ : ∀ n y, sphere y → (∫ w, Q n y w ∂μ) = J n)
    {x : Fin N → Point d} (hN : 0 < (N:ℝ)) (hx : ∀ j, sphere (x j))
    {z : Point d} (hz : sphere z) {n M : ℕ} (hn : 0 < n) (hm : n ≤ M) :
    a n * ((∑ j, Q n z (x j)) / (N:ℝ) - J n)^2 ≤
      (∑ k ∈ range (M+1), a k * pair x k) - ∑ k ∈ range (M+1), a k * J k := by
  have hnneg (k : ℕ) : 0 ≤ a k * (pair x k - J k) := by
    rcases k.eq_zero_or_pos with h | h
    · subst k
      have hp : pair x 0 = 1 := by simp [pair, Q, sq, hN.ne']
      have hj : J 0 = 1 := by rw [← hJ 0 z hz]; simp [Q]
      simp [hp, hj]
    exact mul_nonneg (ha _ h).le ((sq_nonneg _).trans
      (discrepancy hae hN hx k hz (J k) (hJ k)))
  refine (mul_le_mul_of_nonneg_left (discrepancy hae hN hx n hz (J n) (hJ n))
    (ha _ hn).le).trans ?_
  have hs := single_le_sum (f := fun k => a k * (pair x k - J k)) (fun k _ => hnneg k)
    (mem_range.mpr (Nat.lt_succ_of_le hm))
  simpa only [mul_sub, sum_sub_distrib] using hs

end MomentEstimate

open MomentEstimate in
theorem large_scale_moments {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ)) :
    MacroMoments (area d) s := by
  obtain ⟨I, hI, hc⟩ := large_scale_energy hd hs hsd
  obtain ⟨a, ha, hsum, htr⟩ := kernel_series hs
  obtain ⟨w, hw⟩ := (ae_sphere (d:=d)).exists
  obtain ⟨hi, he, hp⟩ := hI w hw
  let J (n : ℕ) := ∫ y, Q n w y ∂area d
  have hJ (n : ℕ) (z : Point d) (hz : sphere z) : (∫ y, Q n z y ∂area d) = J n :=
    Q_radial (area_radial hd hz hw) n
  have hlim : Tendsto (fun M => ∑ k ∈ range (M+1), a k * J k) atTop (𝓝 I) :=
    moment_limit ae_sphere hw hi he hp ha hsum htr
  intro n ε hε
  rcases n.eq_zero_or_pos with hn | hn
  · subst n
    refine ⟨0, ?_⟩
    intro N _ hN x _ z _
    simp [hN.ne', hε]
  have ha' := ha n hn
  let B := a n * ε^2 / 2
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨M, hnM, htail⟩ := ((eventually_ge_atTop n).and
    (hlim.eventually (lt_mem_nhds (sub_lt_self I hB)))).exists
  change I - B < ∑ k ∈ range (M+1), a k * J k at htail
  let A := ∑ k ∈ range (M+1), a k
  refine ⟨(A - I) / B, ?_⟩
  intro N hN hT x hx z hz
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdiag : (A - I) / (N:ℝ) < B := by
    rw [div_lt_iff₀ hN', mul_comm]
    exact (div_lt_iff₀ hB).mp hT
  have upper : (∑ k ∈ range (M+1), a k * pair x k) ≤ I + (A - I) / (N:ℝ) :=
    truncated_pairs hN' hx.1 (hc x hx) htr M
  let E := (∑ j, Q n z (x j)) / (N:ℝ) - J n
  have hE : a n * E^2 < a n * ε^2 := by
    refine (isolate ae_sphere ha hJ hN' hx.1.1 hz hn hnM).trans_lt ?_
    rw [show a n * ε ^ 2 = B + B by unfold B; ring]
    linarith only [upper, hdiag, htail]
  have he' : E^2 < ε^2 := (mul_lt_mul_iff_right₀ ha').mp hE
  change |(∑ j, Q n z (x j)) / (N:ℝ) - ∫ y, Q n z y ∂area d| < ε
  rw [hJ n z hz]
  simpa only [abs_of_pos hε] using (sq_lt_sq.mp he')

/-- Uniform constants for all centres and radii above any fixed positive scale. -/
theorem large_scale_density {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ)) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ,
      ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) → ∀ x : Fin N → Point d, best s x →
        ∀ r, δ ≤ r → r ≤ 2 → densityAt x l u r :=
  large_scale_density_of_moments (area d) hd ae_sphere (area_bounds hd) (large_scale_moments hd hs hsd)

end PotentialRange
end
