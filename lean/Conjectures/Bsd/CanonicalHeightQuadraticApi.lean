import Mathlib
open scoped Classical

theorem Conjectures.Bsd.CanonicalHeightQuadraticApi : ∀ (K : Type) [Field K] [DecidableEq K] [Height.AdmissibleAbsValues K] (W : WeierstrassCurve.Affine K) [W.IsElliptic], ∃ C : ℝ, (∀ P : W.Point, (|Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n) - P.naiveHeight| ≤ C) ∧ Filter.Tendsto (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n) Filter.atTop (nhds (Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n))) ∧ (Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • (2 • P)).naiveHeight / 4 ^ n) = 4 * Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n))) ∧ (∀ P Q : W.Point, Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • (P + Q)).naiveHeight / 4 ^ n) + Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • (P - Q)).naiveHeight / 4 ^ n) = 2 * Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n) + 2 * Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • Q).naiveHeight / 4 ^ n)) ∧ (Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • (0 : W.Point)).naiveHeight / 4 ^ n) = 0) := by
  intro K _ _ _ W _
  obtain ⟨C0, hC0⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W
  set a : W.Point → ℕ → ℝ :=
    fun P n => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n with ha
  set h : W.Point → ℝ := fun P => Filter.atTop.limUnder (a P) with hh
  have hnaive0 : (0 : W.Point).naiveHeight = 0 := by
    simp [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁,
      WeierstrassCurve.Affine.Point.xRep]
  have hdouble : ∀ Q : W.Point, |(2 • Q).naiveHeight - 4 * Q.naiveHeight| ≤ |C0| := by
    intro Q
    have h1 := hC0 Q Q
    have heq : (Q + Q).naiveHeight + (Q - Q).naiveHeight -
        2 * (Q.naiveHeight + Q.naiveHeight) =
        (2 • Q).naiveHeight - 4 * Q.naiveHeight := by
      rw [sub_self, hnaive0, ← two_nsmul]; ring
    rw [heq] at h1
    exact h1.trans (le_abs_self C0)
  have hdiff : ∀ (P : W.Point) (n : ℕ),
      |a P (n + 1) - a P n| ≤ |C0| / 2 ^ (n + 1) := by
    intro P n
    have hpow : ((2 ^ (n + 1) : ℕ) • P) = 2 • ((2 ^ n : ℕ) • P) := by
      rw [pow_succ', mul_nsmul, smul_comm]
    have heq : a P (n + 1) - a P n =
        ((2 • ((2 ^ n : ℕ) • P)).naiveHeight -
          4 * ((2 ^ n : ℕ) • P).naiveHeight) / 4 ^ (n + 1) := by
      simp only [ha]
      rw [hpow]
      field_simp
      ring
    rw [heq, abs_div]
    have h4 : |(4 : ℝ) ^ (n + 1)| = 4 ^ (n + 1) := by
      rw [abs_pow]; norm_num
    rw [h4]
    refine (div_le_div_of_nonneg_right (hdouble _) (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (abs_nonneg C0) (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hgeo : Summable (fun n : ℕ => |C0| / 2 ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 := h1.mul_left (|C0| / 2)
    refine h2.congr (fun n => ?_)
    rw [div_pow, one_pow]
    field_simp
    ring
  have hsumm : ∀ P : W.Point, Summable (fun n : ℕ => a P (n + 1) - a P n) := by
    intro P
    refine Summable.of_norm_bounded hgeo (fun n => ?_)
    rw [Real.norm_eq_abs]
    exact hdiff P n
  have htend : ∀ P : W.Point, Filter.Tendsto (a P) Filter.atTop (nhds (h P)) := by
    intro P
    have hsum := (hsumm P).tendsto_sum_tsum_nat
    have hlim : Filter.Tendsto (a P) Filter.atTop
        (nhds (a P 0 + ∑' n : ℕ, (a P (n + 1) - a P n))) := by
      have hconst := hsum.const_add (a P 0)
      refine hconst.congr (fun n => ?_)
      rw [Finset.sum_range_sub]
      ring
    have hlim_eq : h P = a P 0 + ∑' n : ℕ, (a P (n + 1) - a P n) :=
      hlim.limUnder_eq
    rw [hlim_eq]
    exact hlim
  have hbound : ∀ P : W.Point, |h P - P.naiveHeight| ≤ |C0| := by
    intro P
    have ha0 : a P 0 = P.naiveHeight := by simp [ha]
    have hlim_eq : h P = a P 0 + ∑' n : ℕ, (a P (n + 1) - a P n) := by
      have hsum := (hsumm P).tendsto_sum_tsum_nat
      have hlim : Filter.Tendsto (a P) Filter.atTop
          (nhds (a P 0 + ∑' n : ℕ, (a P (n + 1) - a P n))) := by
        refine (hsum.const_add (a P 0)).congr (fun n => ?_)
        rw [Finset.sum_range_sub]
        ring
      exact hlim.limUnder_eq
    have htsum : |∑' n : ℕ, (a P (n + 1) - a P n)| ≤ |C0| := by
      have hnorm : ‖∑' n : ℕ, (a P (n + 1) - a P n)‖ ≤
          ∑' n : ℕ, ‖a P (n + 1) - a P n‖ :=
        norm_tsum_le_tsum_norm (hsumm P).norm
      have hle : (∑' n : ℕ, ‖a P (n + 1) - a P n‖) ≤
          ∑' n : ℕ, |C0| / 2 ^ (n + 1) := by
        refine Summable.tsum_le_of_sum_range_le (hsumm P).norm (fun n => ?_)
        refine (Finset.sum_le_sum (s := Finset.range n)
          (g := fun i : ℕ => |C0| / 2 ^ (i + 1)) (fun i _ => ?_)).trans ?_
        · rw [Real.norm_eq_abs]
          exact hdiff P i
        · exact hgeo.sum_le_tsum _ (fun b _ => by positivity)
      have hgeo_sum : (∑' n : ℕ, |C0| / 2 ^ (n + 1)) = |C0| := by
        have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        have h2 : (∑' n : ℕ, |C0| / 2 ^ (n + 1)) =
            ∑' n : ℕ, (|C0| / 2) * (1 / 2 : ℝ) ^ n := by
          refine tsum_congr (fun n => ?_)
          rw [div_pow, one_pow]
          field_simp
          ring
        rw [h2, tsum_mul_left, h1]
        ring
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (hle.trans_eq hgeo_sum)
    rw [hlim_eq, ha0]
    have : P.naiveHeight + (∑' n : ℕ, (a P (n + 1) - a P n)) - P.naiveHeight =
        ∑' n : ℕ, (a P (n + 1) - a P n) := by ring
    rw [this]
    exact htsum
  have hdoubling : ∀ P : W.Point, h (2 • P) = 4 * h P := by
    intro P
    have heq : ∀ n : ℕ, a (2 • P) n = 4 * a P (n + 1) := by
      intro n
      have hpow : ((2 ^ n : ℕ) • (2 • P)) = (2 ^ (n + 1) : ℕ) • P := by
        rw [← mul_nsmul, pow_succ']
      simp only [ha]
      rw [hpow]
      field_simp
      ring
    have hlim : Filter.Tendsto (a (2 • P)) Filter.atTop (nhds (4 * h P)) := by
      have hshift : Filter.Tendsto (fun n : ℕ => a P (n + 1)) Filter.atTop
          (nhds (h P)) :=
        (htend P).comp (Filter.tendsto_atTop_atTop.mpr
          (fun b => ⟨b, fun n hn => by omega⟩))
      exact (hshift.const_mul 4).congr (fun n => (heq n).symm)
    exact hlim.limUnder_eq
  have hpara : ∀ P Q : W.Point,
      h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q := by
    intro P Q
    set s : ℕ → ℝ := fun n =>
      a (P + Q) n + a (P - Q) n - 2 * a P n - 2 * a Q n with hs
    have hsbound : ∀ n : ℕ, ‖s n‖ ≤ |C0| / 4 ^ n := by
      intro n
      have h1 := hC0 ((2 ^ n : ℕ) • P) ((2 ^ n : ℕ) • Q)
      have hsmul_add : (2 ^ n : ℕ) • P + (2 ^ n : ℕ) • Q =
          (2 ^ n : ℕ) • (P + Q) := (smul_add _ _ _).symm
      have hsmul_sub : (2 ^ n : ℕ) • P - (2 ^ n : ℕ) • Q =
          (2 ^ n : ℕ) • (P - Q) := (smul_sub _ _ _).symm
      rw [hsmul_add, hsmul_sub] at h1
      have heq : s n =
          (((2 ^ n : ℕ) • (P + Q)).naiveHeight +
            ((2 ^ n : ℕ) • (P - Q)).naiveHeight -
            2 * (((2 ^ n : ℕ) • P).naiveHeight +
              ((2 ^ n : ℕ) • Q).naiveHeight)) / 4 ^ n := by
        simp only [hs, ha]
        field_simp
        ring
      rw [heq, Real.norm_eq_abs, abs_div]
      have h4 : |(4 : ℝ) ^ n| = 4 ^ n := by
        rw [abs_pow]; norm_num
      rw [h4]
      exact div_le_div_of_nonneg_right (h1.trans (le_abs_self C0)) (by positivity)
    have hs0 : Filter.Tendsto s Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm hsbound ?_
      have h1 : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) Filter.atTop
          (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Filter.Tendsto (fun n : ℕ => |C0| / 4 ^ n) Filter.atTop
          (nhds 0) := by
        simpa [div_pow, div_eq_mul_inv] using h1.const_mul |C0|
      exact h2
    have hslim : Filter.Tendsto s Filter.atTop
        (nhds (h (P + Q) + h (P - Q) - (2 * h P + 2 * h Q))) := by
      have := ((htend (P + Q)).add (htend (P - Q))).sub
        (((htend P).const_mul 2).add ((htend Q).const_mul 2))
      refine this.congr (fun n => ?_)
      simp only [hs]
      ring
    have huniq := tendsto_nhds_unique hslim hs0
    linarith
  have hzero : h 0 = 0 := by
    have heq : a (0 : W.Point) = fun _ => 0 := by
      funext n
      simp [ha, hnaive0]
    have hlim : Filter.Tendsto (a (0 : W.Point)) Filter.atTop (nhds 0) := by
      rw [heq]
      exact tendsto_const_nhds
    exact hlim.limUnder_eq
  refine ⟨|C0|, ?_, ?_, ?_⟩
  · intro P
    refine ⟨?_, ?_, ?_⟩
    · simpa [ha, hh] using hbound P
    · simpa [ha, hh] using htend P
    · simpa [ha, hh] using hdoubling P
  · intro P Q
    simpa [ha, hh] using hpara P Q
  · simpa [ha, hh] using hzero
