import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.ExplicitFormula_5

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real ArithmeticFunction

namespace G2C1Beal55Split

section ContourBounds
variable (K : Type) [Field K] [NumberField K]

/-- Linear-in-`log|discr K|` bound on any finite critical-line zero sum
`∑ ρ ∈ S, mult(ρ) * kernel x (√x) ρ`. -/
lemma zero_sum_linear_bound :
    ∃ C_Z > 0, ∀ (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ} (_hg : IsContinuation K g)
      (x : ℝ) (S : Finset ℂ), 2 ≤ x →
      (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ g ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) * G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ ≤
        C_Z * Real.sqrt x * Real.log x *
          ((Module.finrank ℚ K : ℝ) * Real.log x + Real.log |(NumberField.discr K : ℝ)|) := by
  refine ⟨200000, by norm_num, fun K _ _ g hg x S hx hS => ?_⟩
  let n : ℝ := Module.finrank ℚ K
  let logD : ℝ := Real.log |(NumberField.discr K : ℝ)|
  have hn1 : 1 ≤ n := by
    show (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlogD_nn : 0 ≤ logD := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hx0 : 0 < x := by linarith
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le : (1 / 2 : ℝ) ≤ Real.log x := by
    have he : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le hx0).mpr (he.trans hx)
  let M_max : ℕ := S.sup (fun ρ => ⌊|ρ.im|⌋₊) + 1
  let band (j : ℕ) : Finset ℂ := S.filter (fun ρ => ⌊|ρ.im|⌋₊ = j)
  have hpart : ∑ ρ ∈ S, ‖(analyticOrderNatAt g ρ : ℂ) * G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ =
      ∑ j ∈ Finset.range M_max,
        ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ := by
    have hbij := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range M_max)
      (g := fun ρ => ⌊|ρ.im|⌋₊) (f := fun ρ => ‖(analyticOrderNatAt g ρ : ℂ) * G2C1Smoothing.kernel x (Real.sqrt x) ρ‖)
      (fun ρ hρ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun ρ => ⌊|ρ.im|⌋₊) hρ)))
    rw [← hbij]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [norm_mul, Complex.norm_natCast]
  have hband_count : ∀ j : ℕ,
      (∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)) ≤ 100 * (n * Real.log ((j : ℝ) + 10) + logD) := by
    intro j
    have hp := strip_band_zero_count K hg ((j : ℝ) + 1 / 2)
    have hn_neg := strip_band_zero_count K hg (-((j : ℝ) + 1 / 2))
    let Bpos : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 ∧ g z = 0}
    let Bneg : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (-((j : ℝ) + 1 / 2))| ≤ 1 / 2 ∧ g z = 0}
    have hsub : (band j : Set ℂ) ⊆ Bpos ∪ Bneg := by
      intro ρ hρ
      have hρf := Finset.mem_filter.mp hρ
      have hρS := hS ρ hρf.1
      have hfl1 : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      have hfl2 : |ρ.im| < (j : ℝ) + 1 := by rw [← hρf.2]; exact Nat.lt_floor_add_one _
      rcases le_total 0 ρ.im with hnn | hnp
      · left
        rw [abs_of_nonneg hnn] at hfl1 hfl2
        exact ⟨hρS.1, hρS.2.1, abs_le.mpr ⟨by linarith, by linarith⟩, hρS.2.2⟩
      · right
        rw [abs_of_nonpos hnp] at hfl1 hfl2
        exact ⟨hρS.1, hρS.2.1, abs_le.mpr ⟨by linarith, by linarith⟩, hρS.2.2⟩
    let U := hp.1.toFinset ∪ hn_neg.1.toFinset
    have hband_sub : band j ⊆ U := fun ρ hρ => by
      have := hsub hρ
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact this
    have hsupp1 : Function.support (Bpos.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inl (Set.support_indicator_subset hz)
    have hsupp2 : Function.support (Bneg.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inr (Set.support_indicator_subset hz)
    have hle_sum : ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) ≤
        (∑ᶠ z, Bpos.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) +
          (∑ᶠ z, Bneg.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := by
      rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2,
        ← Finset.sum_add_distrib]
      calc
        ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)
          ≤ ∑ ρ ∈ band j, (Bpos.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ +
              Bneg.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rcases hsub hρ with h1 | h2
            · rw [Set.indicator_of_mem h1]
              exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
            · rw [Set.indicator_of_mem h2]
              exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
        _ ≤ ∑ ρ ∈ U, (Bpos.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ +
              Bneg.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hband_sub fun _ _ _ => by
              exact add_nonneg (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
                (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
    have hfw_le : fieldWeight K ((j : ℝ) + 1 / 2) ≤ n * Real.log ((j : ℝ) + 10) + logD := by
      unfold fieldWeight
      have h1 : 8 + |(j : ℝ) + 1 / 2| ≤ (j : ℝ) + 10 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have hlog := Real.log_le_log (by positivity) h1
      dsimp only [n, logD]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
    have hfw_neg : fieldWeight K (-((j : ℝ) + 1 / 2)) = fieldWeight K ((j : ℝ) + 1 / 2) := by
      rw [fieldWeight, fieldWeight, abs_neg]
    linarith [hp.2, hn_neg.2]
  let N : ℕ := ⌈Real.sqrt x⌉₊
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hsqx_pos).ne'
  have hsqx_le_N : Real.sqrt x ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ Real.sqrt x + 1 := (Nat.ceil_lt_add_one hsqx_pos.le).le
  have hkern_small : ∀ (j : ℕ) (ρ : ℂ), ρ ∈ band j →
      ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ ≤ 8 * Real.sqrt x / ((j : ℝ) + 1) := by
    intro j ρ hρ
    have hρf := Finset.mem_filter.mp hρ
    have hρS := hS ρ hρf.1
    have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρS.1 hρS.2.2
    have hkern := G2C1Smoothing.norm_kernel_le hx0 hsqx_pos (s := ρ) (by linarith)
    rw [hhalf] at hkern
    have htop : (x + Real.sqrt x) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt x := by
      have hsqx_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
      rw [← Real.sqrt_eq_rpow]
      calc
        Real.sqrt (x + Real.sqrt x) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hbot : ((j : ℝ) + 1) / 4 ≤ ‖ρ‖ := by
      have hfl : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      have h1 := Complex.abs_re_le_norm ρ
      have h2 := Complex.abs_im_le_norm ρ
      rw [hhalf, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith [Nat.cast_nonneg (α := ℝ) j]
    calc
      ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ ≤ (x + Real.sqrt x) ^ (1 / 2 : ℝ) / ‖ρ‖ := hkern
      _ ≤ (2 * Real.sqrt x) / (((j : ℝ) + 1) / 4) :=
          div_le_div₀ (by positivity) htop (by positivity) hbot
      _ = 8 * Real.sqrt x / ((j : ℝ) + 1) := by field_simp; ring
  have hkern_large : ∀ (j : ℕ) (ρ : ℂ), 1 ≤ j → ρ ∈ band j →
      ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ ≤ 12 * x / ((j : ℝ) * ((j : ℝ) + 1)) := by
    intro j ρ hj1 hρ
    have hρf := Finset.mem_filter.mp hρ
    have hρS := hS ρ hρf.1
    have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρS.1 hρS.2.2
    have hkern := G2C1Smoothing.norm_kernel_le_tail hx0 hsqx_pos (s := ρ)
    rw [hhalf] at hkern
    have htop : (x + Real.sqrt x) ^ (1 / 2 + 1 : ℝ) + x ^ (1 / 2 + 1 : ℝ) ≤ 6 * x * Real.sqrt x := by
      have hsqx_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
      have h32 : ∀ u : ℝ, 0 ≤ u → u ^ (1 / 2 + 1 : ℝ) = u * Real.sqrt u := fun u hu => by
        rw [Real.rpow_add' hu (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
      rw [h32 (x + Real.sqrt x) (by positivity), h32 x hx0.le]
      have hsq2 : Real.sqrt (x + Real.sqrt x) ≤ 2 * Real.sqrt x := by
        calc
          Real.sqrt (x + Real.sqrt x) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      nlinarith [Real.sqrt_nonneg x]
    have hbot1 : (j : ℝ) ≤ ‖ρ‖ := by
      have hfl : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      exact hfl.trans (Complex.abs_im_le_norm ρ)
    have hbot2 : ((j : ℝ) + 1) / 2 ≤ ‖ρ + 1‖ := by
      have hfl : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      have h1 := Complex.abs_re_le_norm (ρ + 1)
      have h2 := Complex.abs_im_le_norm (ρ + 1)
      simp [hhalf] at h1 h2
      norm_num at h1
      linarith
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    calc
      ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖
        ≤ ((x + Real.sqrt x) ^ (1 / 2 + 1 : ℝ) + x ^ (1 / 2 + 1 : ℝ)) / (Real.sqrt x * ‖ρ‖ * ‖ρ + 1‖) := hkern
      _ ≤ (6 * x * Real.sqrt x) / (Real.sqrt x * (j : ℝ) * (((j : ℝ) + 1) / 2)) := by
          refine div_le_div₀ (by positivity) htop (by positivity) ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hbot1 hbot2 (by positivity) (by positivity)) hsqx_pos.le
      _ = 12 * x / ((j : ℝ) * ((j : ℝ) + 1)) := by
          field_simp [hsqx_pos.ne', hj_pos.ne', (show (j : ℝ) + 1 ≠ 0 by positivity)]
          ring
  have hharm : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (N : ℝ) := by
    have hgen : ∀ M : ℕ, 1 ≤ M → ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ M ih =>
        rcases M with _ | M
        · simp
        · rw [Finset.sum_range_succ]
          have ih' := ih (by omega)
          have hstep : (1 : ℝ) / (((M + 1 : ℕ) : ℝ) + 1) ≤
              Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
            have h1 := Real.one_sub_inv_le_log_of_pos (x := ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) (by positivity)
            rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
            have halg : 1 - ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) = 1 / (((M + 1 : ℕ) : ℝ) + 1) := by
              have hne : ((M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              have hcast : ((M + 1 : ℕ) : ℝ) + 1 = ((M + 2 : ℕ) : ℝ) := by push_cast; ring
              rw [hcast]; field_simp [hne]; push_cast; ring
            linarith
          linarith
    exact hgen N hN1
  let M_top : ℕ := max M_max N
  have hsub_range : Finset.range M_max ⊆ Finset.range M_top := Finset.range_mono (le_max_left _ _)
  have hlogN10_nn : 0 ≤ Real.log ((N : ℝ) + 10) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hhead : ∑ j ∈ Finset.range N,
      ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ ≤
        800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) := by
    calc
      ∑ j ∈ Finset.range N,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖
        ≤ ∑ j ∈ Finset.range N,
            (∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)) * (8 * Real.sqrt x / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hkern_small j ρ hρ) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range N,
            (100 * (n * Real.log ((N : ℝ) + 10) + logD)) * (8 * Real.sqrt x / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          have hlog_le : Real.log ((j : ℝ) + 10) ≤ Real.log ((N : ℝ) + 10) :=
            Real.log_le_log (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_right
            ((hband_count j).trans (by nlinarith)) (by positivity)
      _ = 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) *
            ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) := by
          have h1 : 0 ≤ n * Real.log ((N : ℝ) + 10) + logD := add_nonneg (mul_nonneg (by linarith) hlogN10_nn) hlogD_nn
          exact mul_le_mul_of_nonneg_left hharm (by positivity)
  have htail : ∑ j ∈ Finset.Ico N M_top,
      ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ ≤
        1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) := by
    calc
      ∑ j ∈ Finset.Ico N M_top,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖
        ≤ ∑ j ∈ Finset.Ico N M_top,
            (∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)) * (12 * x / ((j : ℝ) * ((j : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hkern_large j ρ (le_trans hN1 (Finset.mem_Ico.mp hj).1) hρ) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.Ico N M_top,
            (100 * (n * Real.log ((j : ℝ) + 10) + logD)) * (12 * x / ((j : ℝ) * ((j : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hband_count j) (by positivity)
      _ = 1200 * x * ∑ j ∈ Finset.Ico N M_top, (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 1200 * x * ((n * (Real.log ((N : ℝ) + 10) + 16) + logD) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (tail_sum_linear_bound (by linarith) hlogD_nn hN1 M_top) (by positivity)
      _ ≤ 1200 * x * ((n * (Real.log ((N : ℝ) + 10) + 16) + logD) / Real.sqrt x) := by
          have h1 : 0 ≤ n * (Real.log ((N : ℝ) + 10) + 16) + logD := by
            exact add_nonneg (mul_nonneg (by linarith) (by linarith)) hlogD_nn
          gcongr
      _ = 1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
          field_simp [hsqx_pos.ne']
          rw [sq, hsq]
  have hlogN10 : Real.log ((N : ℝ) + 10) ≤ 6 * Real.log x := by
    have hle : (N : ℝ) + 10 ≤ x ^ 6 := by
      have hsqx_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
      have hx2 : 4 ≤ x ^ 2 := by nlinarith
      have hx4 : 16 ≤ x ^ 4 := by
        rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; nlinarith
      have hx5 : 16 * x ≤ x ^ 5 := by
        rw [show x ^ 5 = x ^ 4 * x by ring]; nlinarith
      have hx6 : 16 * x ≤ x ^ 6 := by
        rw [show x ^ 6 = x ^ 5 * x by ring]; nlinarith
      linarith
    calc
      Real.log ((N : ℝ) + 10) ≤ Real.log (x ^ 6) := Real.log_le_log (by positivity) hle
      _ = 6 * Real.log x := by rw [Real.log_pow]; norm_num
  have h1logN : 1 + Real.log (N : ℝ) ≤ 8 * Real.log x := by
    have hle : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 10) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hprod_head : (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) ≤
      (n * (6 * Real.log x) + logD) * (8 * Real.log x) := by
    have h1 : n * Real.log ((N : ℝ) + 10) + logD ≤ n * (6 * Real.log x) + logD := by nlinarith
    have h3 : 0 ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1); linarith
    have h4 : 0 ≤ n * (6 * Real.log x) + logD := add_nonneg (mul_nonneg (by linarith) (by positivity)) hlogD_nn
    exact mul_le_mul h1 h1logN h3 h4
  calc
    ‖∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) * G2C1Smoothing.kernel x (Real.sqrt x) ρ‖
      ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt g ρ : ℂ) * G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range M_max,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ := hpart
    _ ≤ ∑ j ∈ Finset.range M_top,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range N,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖) +
        (∑ j ∈ Finset.Ico N M_top,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖G2C1Smoothing.kernel x (Real.sqrt x) ρ‖) :=
        (Finset.sum_range_add_sum_Ico _ (le_max_right _ _)).symm
    _ ≤ 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) +
        1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) := add_le_add hhead htail
    _ ≤ 800 * Real.sqrt x * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
        1200 * Real.sqrt x * (n * (6 * Real.log x + 32 * Real.log x) + logD) := by
        have ht1 : 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) ≤
            800 * Real.sqrt x * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) := by
          rw [mul_assoc (800 * Real.sqrt x)]
          exact mul_le_mul_of_nonneg_left hprod_head (by positivity)
        have ht2 : 1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) ≤
            1200 * Real.sqrt x * (n * (6 * Real.log x + 32 * Real.log x) + logD) := by
          gcongr
          linarith
        linarith
    _ ≤ 200000 * Real.sqrt x * Real.log x * (n * Real.log x + logD) := by
        have hlog_sq : Real.log x ≤ 2 * (Real.log x * Real.log x) := by nlinarith [hlog2_le]
        have hterm_n : 45600 * n * Real.log x ≤ 91200 * (n * (Real.log x * Real.log x)) := by
          have := mul_le_mul_of_nonneg_left hlog_sq (by linarith : 0 ≤ 45600 * n)
          linarith
        have hinner : 800 * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
            1200 * (n * (6 * Real.log x + 32 * Real.log x) + logD) ≤
            200000 * Real.log x * (n * Real.log x + logD) := by
          nlinarith [hterm_n, hlog2_le, hn1, hlogD_nn]
        calc
          800 * Real.sqrt x * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
              1200 * Real.sqrt x * (n * (6 * Real.log x + 32 * Real.log x) + logD)
            = Real.sqrt x * (800 * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
                1200 * (n * (6 * Real.log x + 32 * Real.log x) + logD)) := by ring
          _ ≤ Real.sqrt x * (200000 * Real.log x * (n * Real.log x + logD)) :=
              mul_le_mul_of_nonneg_left hinner hsqx_pos.le
          _ = 200000 * Real.sqrt x * Real.log x * (n * Real.log x + logD) := by ring

end ContourBounds

section ChebyshevPsi

end ChebyshevPsi

end G2C1Beal55Split
