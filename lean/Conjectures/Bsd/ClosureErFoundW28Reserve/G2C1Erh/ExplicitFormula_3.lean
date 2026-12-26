import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.ExplicitFormula_2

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

section ZeroFreeAndERH
variable (K : Type) [Field K] [NumberField K]

/-- Nonvanishing of `g` on `1 ≤ s.re` (Hadamard 3-4-1 at `s.re = 1`, Euler product for `1 < s.re`). -/
theorem continuation_ne_zero_of_one_le_re {g : ℂ → ℂ} (hg : IsContinuation K g)
    {s : ℂ} (hs : 1 ≤ s.re) : g s ≠ 0 := by
  by_cases hgt : 1 < s.re
  · rw [hg.eqOn s hgt]
    refine mul_ne_zero (sub_ne_zero.mpr (by rintro rfl; simp at hgt)) ?_
    rw [← exp_LSeries_logZetaCoeff_eq K hgt]
    exact Complex.exp_ne_zero _
  · have hre : s.re = 1 := le_antisymm (le_of_not_gt hgt) hs
    by_cases him : s.im = 0
    · have hs1 : s = 1 := Complex.ext hre him
      rw [hs1]; exact hg.one_ne_zero
    · -- Hadamard 3-4-1 at `s = 1 + I * t`, `t ≠ 0`.
      set t : ℝ := s.im
      have hntop : ∀ z : ℂ, analyticOrderAt g z ≠ ⊤ := fun z =>
        (show AnalyticOnNhd ℂ g Set.univ from fun w _ => hg.entire.analyticAt w).analyticOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ z)
          (by rw [(hg.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.one_ne_zero]; exact ENat.zero_ne_top)
      let L : ℂ → ℂ := LSeries (fun m => (idealVonMangoldt K m : ℂ))
      -- For every `ε > 0`, `3 * Re L(1+ε) + 4 * Re L(1+ε+it) + Re L(1+ε+2it) ≥ 0`.
      have h341 : ∀ ε : ℝ, 0 < ε →
          0 ≤ 3 * (L (⟨1 + ε, 0⟩ : ℂ)).re + 4 * (L (⟨1 + ε, t⟩ : ℂ)).re +
            (L (⟨1 + ε, 2 * t⟩ : ℂ)).re := by
        intro ε hε
        have hs0 : Summable (fun m => LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 0⟩ : ℂ) m) :=
          LSeriesSummable_idealVonMangoldt K (by simp; linarith)
        have hs1 : Summable (fun m => LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, t⟩ : ℂ) m) :=
          LSeriesSummable_idealVonMangoldt K (by simp; linarith)
        have hs2 : Summable (fun m => LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 2 * t⟩ : ℂ) m) :=
          LSeriesSummable_idealVonMangoldt K (by simp; linarith)
        have hre_term (y : ℝ) (m : ℕ) :
            (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, y⟩ : ℂ) m).re =
              if m = 0 then 0 else idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (y * Real.log (m : ℝ)) := by
          split_ifs with hm0
          · subst hm0; simp
          · rw [LSeries.term_of_ne_zero hm0, div_eq_mul_inv, ← Complex.cpow_neg]
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
            rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
              ← Complex.ofReal_log hm_pos.le, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.exp_re]
            have h1 : (Complex.ofReal (Real.log m) * -(⟨1 + ε, y⟩ : ℂ)).re = -(1 + ε) * Real.log m := by
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
                Complex.neg_im]; ring
            have h2 : (Complex.ofReal (Real.log m) * -(⟨1 + ε, y⟩ : ℂ)).im = -(y * Real.log m) := by
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
                Complex.neg_im]; ring
            rw [h1, h2, Real.cos_neg, ← mul_assoc, mul_comm (-(1 + ε)), ← Real.rpow_def_of_pos hm_pos]
        have hr0 : Summable (fun m => (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 0⟩ : ℂ) m).re) :=
          Complex.reCLM.summable hs0
        have hr1 : Summable (fun m => (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, t⟩ : ℂ) m).re) :=
          Complex.reCLM.summable hs1
        have hr2 : Summable (fun m => (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 2 * t⟩ : ℂ) m).re) :=
          Complex.reCLM.summable hs2
        rw [show (L (⟨1 + ε, 0⟩ : ℂ)).re = ∑' m, (LSeries.term _ _ m).re from Complex.re_tsum hs0,
          show (L (⟨1 + ε, t⟩ : ℂ)).re = ∑' m, (LSeries.term _ _ m).re from Complex.re_tsum hs1,
          show (L (⟨1 + ε, 2 * t⟩ : ℂ)).re = ∑' m, (LSeries.term _ _ m).re from Complex.re_tsum hs2,
          ← tsum_mul_left, ← tsum_mul_left,
          ← (hr0.mul_left 3).tsum_add (hr1.mul_left 4),
          ← ((hr0.mul_left 3).add (hr1.mul_left 4)).tsum_add hr2]
        refine tsum_nonneg fun m => ?_
        rw [hre_term 0 m, hre_term t m, hre_term (2 * t) m]
        split_ifs with hm0
        · simp
        · have htrig : 3 * Real.cos (0 * Real.log (m : ℝ)) + 4 * Real.cos (t * Real.log (m : ℝ)) +
              Real.cos (2 * t * Real.log (m : ℝ)) = 2 * (1 + Real.cos (t * Real.log (m : ℝ))) ^ 2 := by
            rw [zero_mul, Real.cos_zero, show 2 * t * Real.log (m : ℝ) = 2 * (t * Real.log (m : ℝ)) by ring,
              Real.cos_two_mul]
            ring
          have hnn : 0 ≤ idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) :=
            mul_nonneg (idealVonMangoldt_nonneg K m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have hfac : 3 * (idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (0 * Real.log (m : ℝ))) +
              4 * (idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (t * Real.log (m : ℝ))) +
              idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (2 * t * Real.log (m : ℝ)) =
              idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) *
                (2 * (1 + Real.cos (t * Real.log (m : ℝ))) ^ 2) := by
            rw [← htrig]; ring
          rw [hfac]
          exact mul_nonneg hnn (by positivity)
      -- Limit of `ε * L(1 + ε + i * y)` as `ε → 0⁺`.
      have hlim_L (y : ℝ) :
          Tendsto (fun ε : ℝ => ε * (L (⟨1 + ε, y⟩ : ℂ)).re) (𝓝[>] 0)
            (𝓝 ((if y = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, y⟩ : ℂ) : ℝ))) := by
        let z₀ : ℂ := ⟨1, y⟩
        have hpath : Tendsto (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont : Continuous (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ)) := by
              have h0 : Continuous (fun ε : ℝ => ((1 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
                (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const
              convert h0 using 1
              funext ε; apply Complex.ext <;> simp
            have ht0 : Tendsto (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (⟨1 + (0 : ℝ), y⟩ : ℂ)) :=
              hcont.continuousAt.tendsto
            simpa [z₀] using ht0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            intro heq
            have := congrArg Complex.re heq
            simp [z₀] at this
            linarith
        have hlim_log := (tendsto_mul_logDeriv_analyticOrder (hg.entire.analyticAt z₀) (hntop z₀)).comp hpath
        have hlim_log_re : Tendsto (fun ε : ℝ => (ε * logDeriv g (⟨1 + ε, y⟩ : ℂ)).re) (𝓝[>] 0)
            (𝓝 (analyticOrderNatAt g z₀ : ℝ)) := by
          have h1 := (Complex.continuous_re.tendsto _).comp hlim_log
          refine h1.congr' ?_
          filter_upwards with ε
          dsimp only [Function.comp_apply]
          have hsub : (⟨1 + ε, y⟩ : ℂ) - z₀ = (ε : ℂ) := by apply Complex.ext <;> simp [z₀]
          rw [hsub]
        have hlim_pole : Tendsto (fun ε : ℝ => ((ε : ℂ) / ((⟨1 + ε, y⟩ : ℂ) - 1)).re) (𝓝[>] 0)
            (𝓝 (if y = 0 then (1 : ℝ) else 0)) := by
          split_ifs with hy0
          · subst hy0
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            have hsub : (⟨1 + ε, 0⟩ : ℂ) - 1 = (ε : ℂ) := by apply Complex.ext <;> simp
            rw [hsub, div_self (Complex.ofReal_ne_zero.mpr hε.ne'), Complex.one_re]
          · have hcont : ContinuousAt (fun ε : ℝ => ((ε : ℂ) / ((⟨1 + ε, y⟩ : ℂ) - 1)).re) 0 := by
              have hne : (⟨1 + (0 : ℝ), y⟩ : ℂ) - 1 ≠ 0 := by
                intro h0; have := congrArg Complex.im h0; simp at this; exact hy0 this
              have hpath_c : Continuous (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ) - 1) :=
                (Complex.continuous_ofReal.add (continuous_const (y := (y : ℂ) * Complex.I))).congr
                  (fun ε => by apply Complex.ext <;> simp)
              exact Complex.continuous_re.continuousAt.comp
                (Complex.continuous_ofReal.continuousAt.div hpath_c.continuousAt hne)
            simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        refine (hlim_pole.sub hlim_log_re).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hL_eq := LSeries_idealVonMangoldt_eq K hg (s := (⟨1 + ε, y⟩ : ℂ)) (by simp; linarith)
        change _ = ε * (L (⟨1 + ε, y⟩ : ℂ)).re
        dsimp only [L]
        rw [hL_eq]
        have heq1 : ((ε : ℂ) * (-logDeriv g (⟨1 + ε, y⟩ : ℂ) + 1 / ((⟨1 + ε, y⟩ : ℂ) - 1))).re =
            ε * (-logDeriv g (⟨1 + ε, y⟩ : ℂ) + 1 / ((⟨1 + ε, y⟩ : ℂ) - 1)).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [← heq1, mul_add, mul_neg, mul_one_div, Complex.add_re, Complex.neg_re, sub_eq_add_neg, add_comm]
      have htot := ((hlim_L 0).const_mul 3).add ((hlim_L t).const_mul 4) |>.add (hlim_L (2 * t))
      have hge0 : 0 ≤ 3 * ((if (0 : ℝ) = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, 0⟩ : ℂ) : ℝ)) +
          4 * ((if t = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, t⟩ : ℂ) : ℝ)) +
          ((if 2 * t = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, 2 * t⟩ : ℂ) : ℝ)) := by
        refine ge_of_tendsto htot ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have h := h341 ε hε
        nlinarith
      have hord1 : analyticOrderNatAt g (⟨1, 0⟩ : ℂ) = 0 := by
        have h1eq : (⟨1, 0⟩ : ℂ) = 1 := Complex.ext rfl rfl
        rw [h1eq, analyticOrderNatAt, (hg.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.one_ne_zero]
        rfl
      have ht2 : 2 * t ≠ 0 := mul_ne_zero (by norm_num) him
      simp only [ite_true, him, ht2, ite_false, hord1, Nat.cast_zero, sub_zero, zero_sub] at hge0
      have hord_s : analyticOrderNatAt g (⟨1, t⟩ : ℂ) = 0 := by
        have hnn : (0 : ℝ) ≤ (analyticOrderNatAt g (⟨1, 2 * t⟩ : ℂ) : ℝ) := Nat.cast_nonneg _
        have hle : (4 : ℝ) * (analyticOrderNatAt g (⟨1, t⟩ : ℂ) : ℝ) ≤ 3 := by linarith
        have hlt : analyticOrderNatAt g (⟨1, t⟩ : ℂ) < 1 := by
          by_contra hge1
          have : (1 : ℝ) ≤ (analyticOrderNatAt g (⟨1, t⟩ : ℂ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
          linarith
        omega
      have hs_eq : s = ⟨1, t⟩ := Complex.ext hre rfl
      rw [hs_eq]
      intro hzs
      have hne0 := (hg.entire.analyticAt (⟨1, t⟩ : ℂ)).analyticOrderAt_ne_zero.mpr hzs
      rw [← Nat.cast_analyticOrderNatAt (hntop _), hord_s, Nat.cast_zero] at hne0
      exact hne0 rfl

/-- All zeros of `g` in the open right half-plane `0 < s.re` lie on the critical line `s.re = 1/2`. -/
theorem continuation_zeros_on_half {g : ℂ → ℂ} (hg : IsContinuation K g)
    {s : ℂ} (hs0 : 0 < s.re) (hgs : g s = 0) : s.re = 1 / 2 := by
  have hs1 : s.re < 1 := by
    by_contra hge
    exact continuation_ne_zero_of_one_le_re K hg (not_lt.mp hge) hgs
  have hne1 : s ≠ 1 := by rintro rfl; simp at hs1
  have hdiff : DifferentiableOn ℂ (meromorphicZeta g) ({1}ᶜ : Set ℂ) := fun z hz =>
    (hg.analyticAt (Set.mem_compl_singleton_iff.mp hz)).differentiableAt.differentiableWithinAt
  have hERH := Conjectures.Bsd.ClosureErArithmeticRoot.G2C1Erh.oaiDec12B05 K (meromorphicZeta g)
    ⟨hdiff, fun z hz => hg.meromorphicZeta_eq hz⟩ s hs0 hs1
  exact hERH ((meromorphicZeta_zero_iff hne1).mpr hgs)

end ZeroFreeAndERH

section PartialFractionAndBounds

variable (K : Type) [Field K] [NumberField K]

/-- Linear-in-`log|discr K|` complexity weight `Q_K(t) = n * log(8 + |t|) + log|discr K|`. -/
def fieldWeight (t : ℝ) : ℝ :=
  (Module.finrank ℚ K : ℝ) * Real.log (8 + |t|) + Real.log |(NumberField.discr K : ℝ)|

lemma fieldWeight_ge_two (t : ℝ) : 2 ≤ fieldWeight K t := by
  unfold fieldWeight
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hlogD : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hd1
  have hlog8 : 2 ≤ Real.log (8 + |t|) := by
    have he2 : Real.exp 2 ≤ 8 := by
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hle : Real.exp 2 ≤ 8 + |t| := he2.trans (by linarith [abs_nonneg t])
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hle
  nlinarith

lemma fieldWeight_nonneg (t : ℝ) : 0 ≤ fieldWeight K t := by
  linarith [fieldWeight_ge_two K t]

/-- Disk Mittag-Leffler decomposition for `g` centered at `2 + I * t`, radius `15/8`. -/
lemma disk_partial_fraction_continuation {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ) :
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ closedBall (⟨2, t⟩ : ℂ) (33 / 20 : ℝ) | g ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ)) ≤ 50 * fieldWeight K t) ∧
      ∀ s ∈ closedBall (⟨2, t⟩ : ℂ) (249 / 160 : ℝ), g s ≠ 0 →
        ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤
          280000 * fieldWeight K t := by
  let n : ℕ := Module.finrank ℚ K
  let D : ℝ := |(NumberField.discr K : ℝ)|
  have hn1 : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
  have hd1 : 1 ≤ D := by
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  let B : ℝ := (12 : ℝ) ^ n * D * (8 + |t|) ^ (n + 1)
  have hB2 : 2 ≤ B := by
    have h12 : (12 : ℝ) ≤ (12 : ℝ) ^ n := le_self_pow₀ (by norm_num) (by omega)
    have h8 : (1 : ℝ) ≤ (8 + |t|) ^ (n + 1) := one_le_pow₀ (by linarith [abs_nonneg t])
    have h12D : 12 ≤ (12 : ℝ) ^ n * D := by nlinarith
    dsimp only [B]
    nlinarith
  have hlogB : Real.log B ≤ 4 * fieldWeight K t := by
    have hpos1 : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
    have hpos2 : (0 : ℝ) < D := by linarith
    have hpos3 : (0 : ℝ) < (8 + |t|) ^ (n + 1) := by positivity
    have hexp : Real.log B = (n : ℝ) * Real.log 12 + Real.log D + ((n : ℝ) + 1) * Real.log (8 + |t|) := by
      dsimp only [B]
      rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
        Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog12 : Real.log 12 ≤ 2 * Real.log (8 + |t|) := by
      have hle : (12 : ℝ) ≤ (8 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
      calc
        Real.log 12 ≤ Real.log ((8 + |t|) ^ 2) := Real.log_le_log (by norm_num) hle
        _ = 2 * Real.log (8 + |t|) := by rw [Real.log_pow]; norm_num
    have hlog8_nn : 0 ≤ Real.log (8 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hd1
    rw [hexp]
    unfold fieldWeight
    nlinarith
  have hlog1211 : (1 / 12 : ℝ) ≤ Real.log (12 / 11 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 12 / 11)
    norm_num at h
    exact h
  have hf0 : g (⟨2, t⟩ : ℂ) ≠ 0 := continuation_ne_zero_of_one_le_re K hg (by simp)
  have hfB : ∀ w ∈ closedBall (⟨2, t⟩ : ℂ) (24 / 25 * (15 / 8 : ℝ)),
      ‖g w‖ ≤ B * ‖g (⟨2, t⟩ : ℂ)‖ := fun w hw =>
    norm_continuation_ball_ratio K hg t (closedBall_subset_closedBall (by norm_num) hw)
  obtain ⟨Z, hZset, hZcard, hZpf⟩ :=
    G2C1LogDerivative.logDeriv_partial_fraction_disk (c := (⟨2, t⟩ : ℂ)) (R := 15 / 8) (B := B)
      (by norm_num) (fun w _ => hg.entire.analyticAt w) hf0 hB2 hfB
  have hr1 : (22 / 25 : ℝ) * (15 / 8 : ℝ) = 33 / 20 := by norm_num
  have hr2 : (83 / 100 : ℝ) * (15 / 8 : ℝ) = 249 / 160 := by norm_num
  rw [hr1] at hZset
  rw [hr2] at hZpf
  refine ⟨Z, hZset, ?_, ?_⟩
  · calc
      ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ Real.log B / Real.log (12 / 11) := hZcard
      _ ≤ (4 * fieldWeight K t) / (1 / 12) :=
          div_le_div₀ (by linarith [fieldWeight_nonneg K t]) hlogB (by norm_num) hlog1211
      _ ≤ 50 * fieldWeight K t := by linarith [fieldWeight_nonneg K t]
  · intro s hs hgs
    calc
      ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖
        ≤ 130200 / (15 / 8) * Real.log B := hZpf s hs hgs
      _ ≤ 130200 / (15 / 8) * (4 * fieldWeight K t) := by gcongr
      _ ≤ 280000 * fieldWeight K t := by linarith [fieldWeight_nonneg K t]

/-- Linear-in-`fieldWeight` bound on the left vertical line `Re(s) = 9/20`. -/
lemma left_vertical_logDeriv_le {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ) :
    ‖-logDeriv g (⟨9 / 20, t⟩ : ℂ) + 1 / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ ≤
      282000 * fieldWeight K t := by
  obtain ⟨Z, hZset, hZcard, hZpf⟩ := disk_partial_fraction_continuation K hg t
  have hs_mem : (⟨9 / 20, t⟩ : ℂ) ∈ closedBall (⟨2, t⟩ : ℂ) (249 / 160 : ℝ) := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have hsub : (⟨9 / 20, t⟩ : ℂ) - (⟨2, t⟩ : ℂ) = ((-(31 / 20) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hs_ne : g (⟨9 / 20, t⟩ : ℂ) ≠ 0 := fun h0 => by
    have hhalf := continuation_zeros_on_half K hg (by simp) h0
    simp at hhalf; norm_num at hhalf
  have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)‖ ≤
      1000 * fieldWeight K t := by
    calc
      ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, 20 * (analyticOrderNatAt g ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hρmem : ρ ∈ closedBall (⟨2, t⟩ : ℂ) (33 / 20 : ℝ) ∧ g ρ = 0 := by
            have := Set.ext_iff.mp hZset ρ
            exact this.mp (Finset.mem_coe.mpr hρ)
          have hρre_pos : 0 < ρ.re := by
            have hd := Metric.mem_closedBall.mp hρmem.1
            rw [Complex.dist_eq] at hd
            have := Complex.abs_re_le_norm (ρ - (⟨2, t⟩ : ℂ))
            simp at this
            linarith [(abs_le.mp (this.trans hd)).1]
          have hρhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρre_pos hρmem.2
          have hdist : (1 / 20 : ℝ) ≤ ‖(⟨9 / 20, t⟩ : ℂ) - ρ‖ := by
            have := Complex.abs_re_le_norm ((⟨9 / 20, t⟩ : ℂ) - ρ)
            simp [hρhalf] at this
            norm_num at this
            linarith
          rw [norm_div, Complex.norm_natCast]
          calc
            (analyticOrderNatAt g ρ : ℝ) / ‖(⟨9 / 20, t⟩ : ℂ) - ρ‖
              ≤ (analyticOrderNatAt g ρ : ℝ) / (1 / 20) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
            _ = 20 * (analyticOrderNatAt g ρ : ℝ) := by ring
      _ = 20 * ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 20 * (50 * fieldWeight K t) := by gcongr
      _ = 1000 * fieldWeight K t := by ring
  have hlog_bd : ‖logDeriv g (⟨9 / 20, t⟩ : ℂ)‖ ≤ 281000 * fieldWeight K t := by
    have htri := norm_sub_le (logDeriv g (⟨9 / 20, t⟩ : ℂ) -
        ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ))
      (-(∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    linarith [hZpf _ hs_mem hs_ne]
  have hpole_bd : ‖(1 : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ ≤ fieldWeight K t := by
    have hge : (11 / 20 : ℝ) ≤ ‖(⟨9 / 20, t⟩ : ℂ) - 1‖ := by
      have := Complex.abs_re_le_norm ((⟨9 / 20, t⟩ : ℂ) - 1)
      simp at this; norm_num at this; linarith
    rw [norm_div, norm_one]
    have h1 : (1 : ℝ) / ‖(⟨9 / 20, t⟩ : ℂ) - 1‖ ≤ 1 / (11 / 20) :=
      one_div_le_one_div_of_le (by norm_num) hge
    linarith [fieldWeight_ge_two K t]
  calc
    ‖-logDeriv g (⟨9 / 20, t⟩ : ℂ) + 1 / ((⟨9 / 20, t⟩ : ℂ) - 1)‖
      ≤ ‖-logDeriv g (⟨9 / 20, t⟩ : ℂ)‖ + ‖(1 : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ := norm_add_le _ _
    _ = ‖logDeriv g (⟨9 / 20, t⟩ : ℂ)‖ + ‖(1 : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ := by rw [norm_neg]
    _ ≤ 281000 * fieldWeight K t + fieldWeight K t := add_le_add hlog_bd hpole_bd
    _ ≤ 282000 * fieldWeight K t := by linarith [fieldWeight_nonneg K t]

end PartialFractionAndBounds

end G2C1Beal55Split
