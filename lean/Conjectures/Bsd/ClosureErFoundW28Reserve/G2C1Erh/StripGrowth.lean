import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.StripGrowth_3

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real

namespace G2C1Beal55Split

section BoundaryAndCrudeStrip
variable (K : Type) [Field K] [NumberField K]

/-- Crude exponential bound `‖g z‖ ≤ C * exp(A * |z.im|)` on `-1/2 ≤ z.re ≤ 3/2` via
Maximum Modulus on periodic rectangles. -/
lemma norm_continuation_strip_exp_bound {g : ℂ → ℂ} (hg : IsContinuation K g) :
    ∃ C > 0, ∃ A > 0, ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖g z‖ ≤ C * Real.exp (A * |z.im|) := by
  obtain ⟨M, hM, hprod_bd⟩ := exists_periodic_denom_bound K hg
  obtain ⟨C₁, hC₁, A₁, hA₁, hinvArch⟩ := norm_invArch_strip_bound K
  let c₀ : ℝ := (1 - Real.exp (-1 / 2)) ^ 2
  have hc₀_pos : 0 < c₀ := by
    have : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  let A : ℝ := A₁ + 1
  let C : ℝ := (3 * M * C₁ / c₀) * Real.exp (A * (2 * Real.pi))
  refine ⟨C, by positivity, A, by positivity, fun z hz1 hz2 => ?_⟩
  let k : ℤ := ⌊z.im / (2 * Real.pi) + 1 / 2⌋
  have hk_le : (2 * k - 1 : ℝ) * Real.pi ≤ z.im := by
    have hfl : (k : ℝ) ≤ z.im / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := mul_le_mul_of_nonneg_right hfl h2pi.le
    field_simp [Real.pi_ne_zero] at h1
    linarith
  have hk_ge : z.im ≤ (2 * k + 1 : ℝ) * Real.pi := by
    have hfl : z.im / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := mul_lt_mul_of_pos_right hfl h2pi
    field_simp [Real.pi_ne_zero] at h1
    linarith
  let U : Set ℂ := Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ Icc ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)
  have hU_bdd : Bornology.IsBounded U := (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  have hU_closed : IsClosed U := isClosed_Icc.reProdIm isClosed_Icc
  have hzU : z ∈ closure U := by
    rw [hU_closed.closure_eq]
    exact ⟨⟨hz1, hz2⟩, ⟨hk_le, hk_ge⟩⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg.entire.diffContOnCl (fun w hw => ?_) hzU
  have hwU : w ∈ U := by
    have := frontier_subset_closure hw
    rwa [hU_closed.closure_eq] at this
  have hw_edge : w.re = -1 / 2 ∨ w.re = 3 / 2 ∨
      w.im = (2 * k - 1 : ℝ) * Real.pi ∨ w.im = (2 * k + 1 : ℝ) * Real.pi := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hopen : IsOpen (Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ
        Ioo ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hsub : (Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ
        Ioo ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)) ⊆ U :=
      fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hw_int : w ∈ interior U := interior_maximal hsub hopen ⟨
      ⟨lt_of_le_of_ne hwU.1.1 (Ne.symm h1), lt_of_le_of_ne hwU.1.2 h2⟩,
      ⟨lt_of_le_of_ne hwU.2.1 (Ne.symm h3), lt_of_le_of_ne hwU.2.2 h4⟩⟩
    exact hw.2 hw_int
  have h1w : 1 / 2 ≤ ‖1 - w‖ := by
    rcases hw_edge with hre | hre | him | him
    · have := Complex.abs_re_le_norm (1 - w); simp [hre] at this; linarith
    · have := Complex.abs_re_le_norm (1 - w); simp [hre] at this; linarith
    · have h := Complex.abs_im_le_norm (1 - w)
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, him, abs_mul,
        abs_of_pos Real.pi_pos] at h
      have hodd : (1 : ℝ) ≤ |(2 * k - 1 : ℝ)| := by
        have hne : (2 * k - 1 : ℤ) ≠ 0 := by omega
        have : (1 : ℤ) ≤ |2 * k - 1| := Int.one_le_abs hne
        exact_mod_cast this
      nlinarith [Real.pi_gt_three]
    · have h := Complex.abs_im_le_norm (1 - w)
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, him, abs_mul,
        abs_of_pos Real.pi_pos] at h
      have hodd : (1 : ℝ) ≤ |(2 * k + 1 : ℝ)| := by
        have hne : (2 * k + 1 : ℤ) ≠ 0 := by omega
        have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hne
        exact_mod_cast this
      nlinarith [Real.pi_gt_three]
  have hdn_ge : c₀ ≤ ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ :=
    norm_periodic_denom_edge_ge k w hw_edge
  have hprod := hprod_bd w hwU.1.1 hwU.1.2
  rw [norm_mul] at hprod
  have hgw_le : ‖g w‖ ≤ M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ / c₀ := by
    rw [le_div_iff₀ hc₀_pos]
    calc
      ‖g w‖ * c₀ ≤ ‖g w‖ * ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ :=
        mul_le_mul_of_nonneg_left hdn_ge (norm_nonneg _)
      _ = ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ * ‖g w‖ := mul_comm _ _
      _ ≤ M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ := hprod
  have hwim : |w.im| ≤ |z.im| + 2 * Real.pi := by
    have hdiff : |w.im - z.im| ≤ 2 * Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hwU.2.1, hwU.2.2]
    linarith [abs_sub_abs_le_abs_sub w.im z.im]
  have hw1_le : ‖w - 1‖ ≤ 3 * Real.exp |w.im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im (w - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at htri
    have hre_le : |w.re - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hwU.1.1, hwU.1.2]
    have h1e : 1 ≤ Real.exp |w.im| := Real.one_le_exp (abs_nonneg w.im)
    linarith [Real.add_one_le_exp |w.im|]
  have hinv_le := hinvArch w hwU.1.1 hwU.1.2 h1w
  calc
    ‖g w‖ ≤ M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ / c₀ := hgw_le
    _ ≤ M * (3 * Real.exp |w.im|) * (C₁ * Real.exp (A₁ * |w.im|)) / c₀ := by
        gcongr
    _ = (3 * M * C₁ / c₀) * Real.exp (A * |w.im|) := by
        have hexp : Real.exp |w.im| * Real.exp (A₁ * |w.im|) = Real.exp (A * |w.im|) := by
          rw [← Real.exp_add]; congr 1; simp [A]; ring
        calc
          M * (3 * Real.exp |w.im|) * (C₁ * Real.exp (A₁ * |w.im|)) / c₀
            = (3 * M * C₁ / c₀) * (Real.exp |w.im| * Real.exp (A₁ * |w.im|)) := by ring
          _ = (3 * M * C₁ / c₀) * Real.exp (A * |w.im|) := by rw [hexp]
    _ ≤ (3 * M * C₁ / c₀) * Real.exp (A * (|z.im| + 2 * Real.pi)) := by
        gcongr
    _ = C * Real.exp (A * |z.im|) := by
        simp only [C, mul_add, Real.exp_add]
        ring

end BoundaryAndCrudeStrip

section PhragmenLindelofBound

variable (K : Type) [Field K] [NumberField K]

/-- Main vertical-strip polynomial bound for the entire continuation `g` on `-1/2 ≤ z.re ≤ 4`. -/
theorem norm_continuation_strip_le {g : ℂ → ℂ} (hg : IsContinuation K g)
    {z : ℂ} (hz1 : -1 / 2 ≤ z.re) (hz2 : z.re ≤ 4) :
    ‖g z‖ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
      (6 + |z.im|) ^ (Module.finrank ℚ K + 1) := by
  let n : ℕ := Module.finrank ℚ K
  have hd_ge : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    exact_mod_cast this
  have hz2_le : ‖z + 2‖ ≤ 6 + |z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (z + 2)
    simp at h
    have hre : |z.re + 2| ≤ 6 := by rw [abs_le]; constructor <;> linarith
    linarith
  by_cases hstrip : z.re ≤ 3 / 2
  · let h : ℂ → ℂ := fun w => g w / (w + 2) ^ (n + 1)
    have hfd : DiffContOnCl ℂ h (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      have hdiff : DifferentiableOn ℂ h {w : ℂ | -1 < w.re} := fun w hw => by
        refine (hg.entire.differentiableAt.div ?_ ?_).differentiableWithinAt
        · exact ((differentiableAt_id.add (differentiableAt_const 2)).pow (n + 1))
        · apply pow_ne_zero
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith [show -1 < w.re from hw]
      have hcl : closure (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) ⊆ {w : ℂ | -1 < w.re} := by
        intro w hw
        have hsub : Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ⊆ {w : ℂ | -1 / 2 ≤ w.re} :=
          fun x hx => hx.1.le
        have hcl' : IsClosed {w : ℂ | -1 / 2 ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
        have hmem := closure_minimal hsub hcl' hw
        show -1 < w.re
        linarith [show -1 / 2 ≤ w.re from hmem]
      exact ⟨hdiff.mono (subset_closure.trans hcl), (hdiff.mono hcl).continuousOn⟩
    have hB : ∃ c < Real.pi / ((3 / 2 : ℝ) - (-1 / 2 : ℝ)), ∃ B,
        h =O[comap ((fun y : ℝ => |y|) ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
          fun w => Real.exp (B * Real.exp (c * |w.im|)) := by
      obtain ⟨C, hC, A, hA, hstrip_exp⟩ := norm_continuation_strip_exp_bound K hg
      refine ⟨1, by linarith [Real.pi_gt_three], A, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
      rw [Filter.eventually_inf_principal]
      refine Filter.Eventually.of_forall fun w hw => ?_
      have hw1 : -1 / 2 ≤ w.re := hw.1.le
      have hw2 : w.re ≤ 3 / 2 := hw.2.le
      have hw2_ge : 1 ≤ ‖w + 2‖ := by
        have := Complex.re_le_norm (w + 2)
        simp at this
        linarith
      have hpow_ge : 1 ≤ ‖w + 2‖ ^ (n + 1) := one_le_pow₀ hw2_ge
      have hh_le : ‖h w‖ ≤ ‖g w‖ := by
        simp only [h, norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) hpow_ge
      have hexp_le : A * |w.im| ≤ A * Real.exp (1 * |w.im|) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |w.im|]) hA.le
      calc
        ‖h w‖ ≤ ‖g w‖ := hh_le
        _ ≤ C * Real.exp (A * |w.im|) := hstrip_exp w hw1 hw2
        _ ≤ C * Real.exp (A * Real.exp (1 * |w.im|)) := by gcongr
        _ = C * ‖Real.exp (A * Real.exp (1 * |w.im|))‖ := by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbound := PhragmenLindelof.vertical_strip hfd hB
      (fun w hw => norm_scaled_neg_half K hg w hw)
      (fun w hw => norm_scaled_three_halves K hg w hw)
      hz1 hstrip
    have hz2_pos : 0 < ‖z + 2‖ := by
      have := Complex.re_le_norm (z + 2)
      simp at this
      linarith
    simp only [h, norm_div, norm_pow] at hbound
    have hgz := (div_le_iff₀ (pow_pos hz2_pos (n + 1))).mp hbound
    calc
      ‖g z‖ ≤ (6 : ℝ) ^ n * |(NumberField.discr K : ℝ)| * ‖z + 2‖ ^ (n + 1) := hgz
      _ ≤ (6 : ℝ) ^ n * |(NumberField.discr K : ℝ)| * (6 + |z.im|) ^ (n + 1) := by gcongr
  · have hstrip' : 3 / 2 < z.re := lt_of_not_ge hstrip
    have hz1' : 1 < z.re := by linarith
    rw [hg.eqOn z hz1', norm_mul]
    have hzeta := norm_dedekindZeta_le_three_pow K hstrip'.le
    have hz1_le : ‖z - 1‖ ≤ 6 + |z.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
      have hre : |z.re - 1| ≤ 6 := by rw [abs_le]; constructor <;> linarith
      linarith
    have h6_ge : (1 : ℝ) ≤ 6 + |z.im| := by linarith [abs_nonneg z.im]
    calc
      ‖z - 1‖ * ‖dedekindZeta K z‖
        ≤ (6 + |z.im|) * (3 : ℝ) ^ n :=
          mul_le_mul hz1_le hzeta (norm_nonneg _) (by positivity)
      _ ≤ (6 + |z.im|) ^ (n + 1) * (6 : ℝ) ^ n := by
          gcongr
          · exact le_self_pow₀ h6_ge (Nat.succ_ne_zero n)
          · norm_num
      _ = (6 : ℝ) ^ n * (6 + |z.im|) ^ (n + 1) := by ring
      _ ≤ (6 : ℝ) ^ n * |(NumberField.discr K : ℝ)| * (6 + |z.im|) ^ (n + 1) := by
          rw [mul_right_comm]
          exact le_mul_of_one_le_right (by positivity) hd_ge

/-- Anchor lower bound `(1/2) ^ finrank ℚ K ≤ ‖g (2 + I*t)‖`. -/
theorem norm_continuation_two_ge {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ) :
    (1 / 2 : ℝ) ^ Module.finrank ℚ K ≤ ‖g (⟨2, t⟩ : ℂ)‖ := by
  rw [hg.eqOn (⟨2, t⟩ : ℂ) (by simp), norm_mul]
  have h1 : (1 : ℝ) ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ := by
    have := Complex.re_le_norm ((⟨2, t⟩ : ℂ) - 1)
    simp at this; linarith
  have h2 := norm_dedekindZeta_ge_half_pow K (s := (⟨2, t⟩ : ℂ)) (by simp)
  calc
    (1 / 2 : ℝ) ^ Module.finrank ℚ K = 1 * (1 / 2 : ℝ) ^ Module.finrank ℚ K := (one_mul _).symm
    _ ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ * ‖dedekindZeta K (⟨2, t⟩ : ℂ)‖ :=
        mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

/-- Disk Jensen-ratio bound on `closedBall (2 + I*t) (15/8)` ready for `logDeriv_partial_fraction_disk`. -/
theorem norm_continuation_ball_ratio {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ)
    {w : ℂ} (hw : w ∈ closedBall (⟨2, t⟩ : ℂ) (15 / 8 : ℝ)) :
    ‖g w‖ ≤
      ((12 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (8 + |t|) ^ (Module.finrank ℚ K + 1)) * ‖g (⟨2, t⟩ : ℂ)‖ := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have hre_diff : |w.re - 2| ≤ 15 / 8 := by
    calc
      |w.re - 2| = |(w - (⟨2, t⟩ : ℂ)).re| := by simp
      _ ≤ ‖w - (⟨2, t⟩ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ 15 / 8 := hw
  have him_diff : |w.im - t| ≤ 15 / 8 := by
    calc
      |w.im - t| = |(w - (⟨2, t⟩ : ℂ)).im| := by simp
      _ ≤ ‖w - (⟨2, t⟩ : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ 15 / 8 := hw
  have hw1 : -1 / 2 ≤ w.re := by linarith [(abs_le.mp hre_diff).1]
  have hw2 : w.re ≤ 4 := by linarith [(abs_le.mp hre_diff).2]
  have hwim : 6 + |w.im| ≤ 8 + |t| := by
    linarith [abs_sub_abs_le_abs_sub w.im t]
  have htop := norm_continuation_strip_le K hg hw1 hw2
  have hbot := norm_continuation_two_ge K hg t
  have hbot_inv : (6 : ℝ) ^ Module.finrank ℚ K ≤
      (12 : ℝ) ^ Module.finrank ℚ K * ‖g (⟨2, t⟩ : ℂ)‖ := by
    calc
      (6 : ℝ) ^ Module.finrank ℚ K
        = (12 : ℝ) ^ Module.finrank ℚ K * (1 / 2 : ℝ) ^ Module.finrank ℚ K := by
          rw [← mul_pow]; norm_num
      _ ≤ (12 : ℝ) ^ Module.finrank ℚ K * ‖g (⟨2, t⟩ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hbot (by positivity)
  calc
    ‖g w‖ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (6 + |w.im|) ^ (Module.finrank ℚ K + 1) := htop
    _ ≤ (6 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (8 + |t|) ^ (Module.finrank ℚ K + 1) := by gcongr
    _ ≤ ((12 : ℝ) ^ Module.finrank ℚ K * ‖g (⟨2, t⟩ : ℂ)‖) *
        |(NumberField.discr K : ℝ)| * (8 + |t|) ^ (Module.finrank ℚ K + 1) := by
        gcongr
    _ = ((12 : ℝ) ^ Module.finrank ℚ K * |(NumberField.discr K : ℝ)| *
        (8 + |t|) ^ (Module.finrank ℚ K + 1)) * ‖g (⟨2, t⟩ : ℂ)‖ := by ring

end PhragmenLindelofBound

end G2C1Beal55Split
