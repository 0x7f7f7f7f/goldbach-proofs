import Mathlib
open scoped Classical

/-- Canonical-height polarization API for the BSD entrances.
The height `h` is the `limUnder` expression used verbatim in the
entrance statements (regulator Gram entries are
`(h (B i + B j) - h (B i) - h (B j)) / 2`).  This file proves that
the polarized pairing is symmetric and additive in each argument,
that `h` is even and quadratic under integer scaling, and that the
pairing is integer-homogeneous in the first argument: the
bilinearity input needed for regulator Gram-matrix manipulations.
The parallelogram law for `h` is derived from Mathlib's
`approx_parallelogram_law` by the standard Tate limit argument
(as in the earlier quadratic API); polarization additivity is a
linear combination of seven parallelogram instances, and integer
scaling follows by two-step induction.  Self-proved; no analytic
continuation, Euler product, regulator nonvanishing, or BSD itself
is claimed. -/
theorem Conjectures.Bsd.CanonicalHeightPolarizationApi : ∀ (K : Type) [Field K] [DecidableEq K] [Height.AdmissibleAbsValues K] (W : WeierstrassCurve.Affine K) [W.IsElliptic], ∃ h : W.Point → ℝ, (∀ P : W.Point, h P = Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n)) ∧ h 0 = 0 ∧ (∀ P : W.Point, h (-P) = h P) ∧ (∀ P Q : W.Point, (h (P + Q) - h P - h Q) / 2 = (h (Q + P) - h Q - h P) / 2) ∧ (∀ P : W.Point, (h (P + P) - h P - h P) / 2 = h P) ∧ (∀ P Q R : W.Point, (h (P + Q + R) - h (P + Q) - h R) / 2 = (h (P + R) - h P - h R) / 2 + (h (Q + R) - h Q - h R) / 2) ∧ (∀ P Q R : W.Point, (h (P + (Q + R)) - h P - h (Q + R)) / 2 = (h (P + Q) - h P - h Q) / 2 + (h (P + R) - h P - h R) / 2) ∧ (∀ (n : ℤ) (P : W.Point), h (n • P) = (n : ℝ) ^ 2 * h P) ∧ (∀ (n : ℤ) (P Q : W.Point), (h (n • P + Q) - h (n • P) - h Q) / 2 = (n : ℝ) * ((h (P + Q) - h P - h Q) / 2)) := by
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
      have hlim := ((htend (P + Q)).add (htend (P - Q))).sub
        (((htend P).const_mul 2).add ((htend Q).const_mul 2))
      refine hlim.congr (fun n => ?_)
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
  have heven : ∀ P : W.Point, h (-P) = h P := by
    intro P
    have e := hpara 0 P
    simp only [zero_add, zero_sub, hzero] at e
    linarith
  have hsymm : ∀ P Q : W.Point,
      (h (P + Q) - h P - h Q) / 2 = (h (Q + P) - h Q - h P) / 2 := by
    intro P Q
    rw [add_comm P Q]
    ring
  have hdiag : ∀ P : W.Point, (h (P + P) - h P - h P) / 2 = h P := by
    intro P
    have e := hpara P P
    rw [sub_self, hzero] at e
    linarith
  have hadd_left : ∀ P Q R : W.Point,
      (h (P + Q + R) - h (P + Q) - h R) / 2 =
        (h (P + R) - h P - h R) / 2 + (h (Q + R) - h Q - h R) / 2 := by
    intro P Q R
    have e1 := hpara (P + Q - R) P
    rw [show (P + Q - R) + P = P + P + Q - R by abel,
      show (P + Q - R) - P = Q - R by abel] at e1
    have e2 := hpara (P + Q) R
    have e3 := hpara (P + Q) (Q + R)
    rw [show (P + Q) + (Q + R) = P + Q + Q + R by abel,
      show (P + Q) - (Q + R) = P - R by abel] at e3
    have e4 := hpara (P + Q) (P - R)
    rw [show (P + Q) + (P - R) = P + P + Q - R by abel,
      show (P + Q) - (P - R) = Q + R by abel] at e4
    have e5 := hpara (P + Q) (P + R)
    rw [show (P + Q) + (P + R) = P + P + Q + R by abel,
      show (P + Q) - (P + R) = Q - R by abel] at e5
    have e6 := hpara (P + Q + R) Q
    rw [show (P + Q + R) + Q = P + Q + Q + R by abel,
      show (P + Q + R) - Q = P + R by abel] at e6
    have e7 := hpara (P + Q + R) P
    rw [show (P + Q + R) + P = P + P + Q + R by abel,
      show (P + Q + R) - P = Q + R by abel] at e7
    linarith
  have hadd_right : ∀ P Q R : W.Point,
      (h (P + (Q + R)) - h P - h (Q + R)) / 2 =
        (h (P + Q) - h P - h Q) / 2 + (h (P + R) - h P - h R) / 2 := by
    intro P Q R
    have e1 := hadd_left Q R P
    rw [show Q + R + P = P + (Q + R) by abel,
      show Q + P = P + Q by abel, show R + P = P + R by abel] at e1
    linarith [hsymm P (Q + R), hsymm P Q, hsymm P R]
  have hnat : ∀ (n : ℕ) (P : W.Point), h (n • P) = (n : ℝ) ^ 2 * h P := by
    intro n P
    have hpair : ∀ m : ℕ, h (m • P) = (m : ℝ) ^ 2 * h P ∧
        h ((m + 1) • P) = ((m + 1 : ℕ) : ℝ) ^ 2 * h P := by
      intro m
      induction m with
      | zero =>
        refine ⟨by simp [hzero], by simp⟩
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have e := hpara ((m + 1) • P) P
        have hup : (m + 1) • P + P = (m + 1 + 1) • P := by module
        have hdown : (m + 1) • P - P = m • P := by module
        rw [hup, hdown, ih.1, ih.2] at e
        have hcast : ((m + 1 + 1 : ℕ) : ℝ) ^ 2 =
            2 * ((m + 1 : ℕ) : ℝ) ^ 2 + 2 - (m : ℝ) ^ 2 := by
          push_cast
          ring
        rw [hcast]
        linarith
    exact (hpair n).1
  have hzsmul : ∀ (n : ℤ) (P : W.Point), h (n • P) = (n : ℝ) ^ 2 * h P := by
    intro n P
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [show ((m : ℤ)) • P = m • P by module]
      push_cast
      exact hnat m P
    · rw [show (-(m : ℤ)) • P = -(m • P) by module, heven, hnat]
      push_cast
      ring
  have hBneg : ∀ P Q : W.Point,
      (h (-P + Q) - h (-P) - h Q) / 2 = -((h (P + Q) - h P - h Q) / 2) := by
    intro P Q
    have e := hpara P Q
    have hswap : -P + Q = -(P - Q) := by abel
    rw [hswap, heven, heven]
    linarith
  have hBnat : ∀ (n : ℕ) (P Q : W.Point),
      (h (n • P + Q) - h (n • P) - h Q) / 2 =
        (n : ℝ) * ((h (P + Q) - h P - h Q) / 2) := by
    intro n P Q
    induction n with
    | zero =>
      simp [hzero]
    | succ n ih =>
      have hsucc : (n + 1) • P = n • P + P := by module
      rw [hsucc]
      have e := hadd_left (n • P) P Q
      push_cast
      linarith
  have hBz : ∀ (n : ℤ) (P Q : W.Point),
      (h (n • P + Q) - h (n • P) - h Q) / 2 =
        (n : ℝ) * ((h (P + Q) - h P - h Q) / 2) := by
    intro n P Q
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [show ((m : ℤ)) • P = m • P by module]
      push_cast
      exact hBnat m P Q
    · have hneg : (-(m : ℤ)) • P = -((m : ℕ) • P) := by module
      rw [hneg, hBneg, hBnat]
      push_cast
      ring
  refine ⟨h, fun P => rfl, hzero, heven, hsymm, hdiag, hadd_left,
    hadd_right, hzsmul, hBz⟩
