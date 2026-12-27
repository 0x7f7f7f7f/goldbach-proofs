import Mathlib
open scoped Classical

/-- Canonical-height zero/torsion criterion over a number field, for
the BSD entrances.  The height `h` is the `limUnder` expression used
verbatim in the entrance statements (regulator Gram entries are
`(h (B i + B j) - h (B i) - h (B j)) / 2`, with the basis taken on
the torsion quotient).  Over a number field, `h P = 0` if and only
if `P` is torsion: the forward direction uses the uniform bound
`|h Q - Q.naiveHeight| <= C` from the Tate limit together with
Mathlib's Northcott finiteness of points of bounded naive height
(`WeierstrassCurve.Affine.finite_naiveHeight_le`, fed by the
number-field Northcott instance for `Height.logHeight₁`), so the
multiples `n • P` repeat; the reverse direction is integer
quadratic scaling.  This identifies the kernel of `h` with the
torsion subgroup, the input behind taking the regulator basis on
the torsion quotient.  Self-proved from Mathlib's approximate
parallelogram law; regulator nonvanishing, analytic continuation,
and BSD itself are not claimed. -/
theorem Conjectures.Bsd.CanonicalHeightZeroTorsionApi : ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic], ∃ h : W.Point → ℝ, (∀ P : W.Point, h P = Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n)) ∧ (∀ P : W.Point, h P = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • P = 0) := by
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

  have hbound : ∀ Q : W.Point, |h Q - Q.naiveHeight| ≤ |C0| := by
    intro Q
    have ha0 : a Q 0 = Q.naiveHeight := by simp [ha]
    have hpart : ∀ n : ℕ,
        |a Q n - a Q 0| ≤ |C0| * (1 - (1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hdiff Q n
        have htri : |a Q (n + 1) - a Q 0| ≤
            |a Q (n + 1) - a Q n| + |a Q n - a Q 0| :=
          abs_sub_le _ _ _
        have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by
          rw [pow_succ]
          ring
        have hdiff' : |C0| / 2 ^ (n + 1) = |C0| * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [div_pow, one_pow]
          ring
        refine htri.trans ?_
        rw [hdiff'] at hstep
        have hsum : |a Q (n + 1) - a Q n| + |a Q n - a Q 0| ≤
            |C0| * (1 / 2 : ℝ) ^ (n + 1) + |C0| * (1 - (1 / 2) ^ n) := by
          linarith [hstep, ih]
        refine hsum.trans_eq ?_
        rw [hpow]
        ring
    have hlim : Filter.Tendsto (fun n : ℕ => |a Q n - a Q 0|)
        Filter.atTop (nhds |h Q - a Q 0|) :=
      ((htend Q).sub tendsto_const_nhds).abs
    have hle : |h Q - a Q 0| ≤ |C0| := by
      refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
      refine Filter.Eventually.of_forall (fun n => ?_)
      refine (hpart n).trans ?_
      have h1 : (1 : ℝ) - (1 / 2) ^ n ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        linarith
      calc |C0| * (1 - (1 / 2 : ℝ) ^ n) ≤ |C0| * 1 :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg C0)
        _ = |C0| := mul_one _
    rwa [ha0] at hle
  have htorsion_of_zero : ∀ P : W.Point, h P = 0 →
      ∃ n : ℤ, n ≠ 0 ∧ n • P = 0 := by
    intro P hP
    have hmem : ∀ n : ℕ, n • P ∈ {Q : W.Point | Q.naiveHeight ≤ |C0|} := by
      intro n
      have hb := hbound (n • P)
      rw [hnat n P, hP, mul_zero, zero_sub, abs_neg] at hb
      exact le_trans (le_abs_self _) hb
    have hfin : {Q : W.Point | Q.naiveHeight ≤ |C0|}.Finite :=
      WeierstrassCurve.Affine.finite_naiveHeight_le W |C0|
    haveI := hfin.fintype
    haveI : Finite {Q : W.Point | Q.naiveHeight ≤ |C0|} :=
      Finite.of_fintype _
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨k • P, hmem k⟩ :
        {Q : W.Point | Q.naiveHeight ≤ |C0|}))
    have heq' : m • P = n • P := congrArg Subtype.val heq
    refine ⟨(m : ℤ) - (n : ℤ), ?_, ?_⟩
    · intro hzero'
      apply hmn
      have : (m : ℤ) = (n : ℤ) := sub_eq_zero.mp hzero'
      exact_mod_cast this
    · have hsub : ((m : ℤ) - (n : ℤ)) • P = m • P - n • P := by module
      rw [hsub, heq', sub_self]
  have hzero_of_torsion : ∀ P : W.Point,
      (∃ n : ℤ, n ≠ 0 ∧ n • P = 0) → h P = 0 := by
    intro P htor
    obtain ⟨n, hn, hPn⟩ := htor
    have h1 := hzsmul n P
    rw [hPn, hzero] at h1
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsq : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hnR
    exact (mul_eq_zero.mp h1.symm).resolve_left hsq
  refine ⟨h, fun P => rfl, fun P =>
    ⟨htorsion_of_zero P, hzero_of_torsion P⟩⟩
