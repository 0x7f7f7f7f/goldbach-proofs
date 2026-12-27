import Mathlib
open scoped Classical

/-- Canonical-height positivity API for the BSD entrances.
The height `h` is the `limUnder` expression used verbatim in the
entrance statements (regulator Gram entries are
`(h (B i + B j) - h (B i) - h (B j)) / 2`).  This file proves that
`h` is nonnegative, that torsion points have height zero, that the
integer-combination quadratic form expands through the polarized
pairing, and the Cauchy-Schwarz inequality for that pairing (the
positive-semidefiniteness input for regulator Gram matrices),
including that a height-zero point lies in the kernel of the
pairing.  Nonnegativity comes from Mathlib's
`Height.zero_le_logHeight₁` through the Tate limit; the
parallelogram law and polarization bilinearity follow the earlier
quadratic/polarization APIs (Mathlib `approx_parallelogram_law`);
Cauchy-Schwarz follows by extending the integer-combination
inequality to real scalars by density of the rationals.
Self-proved; the converse (height zero implies torsion), regulator
nonvanishing, analytic continuation, and BSD itself are not
claimed. -/
theorem Conjectures.Bsd.CanonicalHeightPositivityApi : ∀ (K : Type) [Field K] [DecidableEq K] [Height.AdmissibleAbsValues K] (W : WeierstrassCurve.Affine K) [W.IsElliptic], ∃ h : W.Point → ℝ, (∀ P : W.Point, h P = Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n)) ∧ (∀ P : W.Point, 0 ≤ h P) ∧ (∀ P : W.Point, (∃ n : ℤ, n ≠ 0 ∧ n • P = 0) → h P = 0) ∧ (∀ (m n : ℤ) (P Q : W.Point), h (m • P + n • Q) = (m : ℝ) ^ 2 * h P + 2 * (m : ℝ) * (n : ℝ) * ((h (P + Q) - h P - h Q) / 2) + (n : ℝ) ^ 2 * h Q) ∧ (∀ P Q : W.Point, ((h (P + Q) - h P - h Q) / 2) ^ 2 ≤ h P * h Q) ∧ (∀ P Q : W.Point, h P = 0 → (h (P + Q) - h P - h Q) / 2 = 0) ∧ (∀ P Q : W.Point, h P = 0 → h (P + Q) = h Q) := by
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
  have hnaive_nonneg : ∀ P : W.Point, 0 ≤ P.naiveHeight := by
    intro P
    rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
    exact Height.zero_le_logHeight₁ _
  have h_nonneg : ∀ P : W.Point, 0 ≤ h P := by
    intro P
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (htend P) ?_
    refine Filter.Eventually.of_forall (fun n => ?_)
    simp only [ha]
    exact div_nonneg (hnaive_nonneg _) (by positivity)
  have hexpand : ∀ (m n : ℤ) (P Q : W.Point),
      h (m • P + n • Q) = (m : ℝ) ^ 2 * h P +
        2 * (m : ℝ) * (n : ℝ) * ((h (P + Q) - h P - h Q) / 2) +
        (n : ℝ) ^ 2 * h Q := by
    intro m n P Q
    have e1 := hBz m P (n • Q)
    have e2 := hBz n Q P
    have e3 := hsymm P (n • Q)
    have e4 := hsymm Q P
    rw [hzsmul m P, hzsmul n Q] at e1
    have hpair : (h (P + n • Q) - h P - h (n • Q)) / 2 =
        (n : ℝ) * ((h (P + Q) - h P - h Q) / 2) := by
      calc (h (P + n • Q) - h P - h (n • Q)) / 2 =
            (h (n • Q + P) - h (n • Q) - h P) / 2 := e3
        _ = (n : ℝ) * ((h (Q + P) - h Q - h P) / 2) := e2
        _ = (n : ℝ) * ((h (P + Q) - h P - h Q) / 2) := by rw [e4]
    have hstep : h (m • P + n • Q) = (m : ℝ) ^ 2 * h P +
        (n : ℝ) ^ 2 * h Q +
        2 * ((m : ℝ) * ((h (P + n • Q) - h P - h (n • Q)) / 2)) := by
      rw [hzsmul n Q]
      linarith [e1]
    rw [hstep, hpair]
    ring
  have hquad_rat : ∀ (q : ℚ) (P Q : W.Point),
      0 ≤ (q : ℝ) ^ 2 * h P +
        2 * (q : ℝ) * ((h (P + Q) - h P - h Q) / 2) + h Q := by
    intro q P Q
    have hden : ((q.den : ℤ) : ℝ) ≠ 0 := by
      have hpos : 0 < q.den := Rat.den_pos q
      exact_mod_cast hpos.ne'
    have hq : (q : ℝ) = (q.num : ℝ) / ((q.den : ℤ) : ℝ) := by
      exact_mod_cast (Rat.num_div_den q).symm
    have hnn := h_nonneg (q.num • P + (q.den : ℤ) • Q)
    rw [hexpand] at hnn
    have hdiv := div_nonneg hnn (sq_nonneg (((q.den : ℤ) : ℝ)))
    have heq : (q : ℝ) ^ 2 * h P +
        2 * (q : ℝ) * ((h (P + Q) - h P - h Q) / 2) + h Q =
        ((q.num : ℝ) ^ 2 * h P +
          2 * (q.num : ℝ) * ((q.den : ℤ) : ℝ) *
            ((h (P + Q) - h P - h Q) / 2) +
          ((q.den : ℤ) : ℝ) ^ 2 * h Q) / ((q.den : ℤ) : ℝ) ^ 2 := by
      rw [hq]
      field_simp [hden]
    rw [heq]
    exact hdiv
  have hquad_real : ∀ (t : ℝ) (P Q : W.Point),
      0 ≤ t ^ 2 * h P + 2 * t * ((h (P + Q) - h P - h Q) / 2) + h Q := by
    intro t P Q
    have hcont : Continuous (fun s : ℝ => s ^ 2 * h P +
        2 * s * ((h (P + Q) - h P - h Q) / 2) + h Q) :=
      (((continuous_id.pow 2).mul continuous_const).add
        ((continuous_const.mul continuous_id).mul
          continuous_const)).add continuous_const
    have hclosed : IsClosed {s : ℝ | 0 ≤ s ^ 2 * h P +
        2 * s * ((h (P + Q) - h P - h Q) / 2) + h Q} :=
      isClosed_le continuous_const hcont
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | 0 ≤ s ^ 2 * h P +
        2 * s * ((h (P + Q) - h P - h Q) / 2) + h Q} := by
      rintro _ ⟨q, rfl⟩
      exact hquad_rat q P Q
    have hclosure := closure_minimal hsub hclosed
    have hdense : Dense (Set.range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast
    have ht : t ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
      rw [hdense.closure_eq]
      exact Set.mem_univ t
    exact hclosure ht
  have hkernel : ∀ P Q : W.Point, h P = 0 →
      (h (P + Q) - h P - h Q) / 2 = 0 := by
    intro P Q hP
    by_contra hB
    have h1 := hquad_real (-(h Q + 1) / (2 * ((h (P + Q) - h P - h Q) / 2))) P Q
    have heq : (-(h Q + 1) / (2 * ((h (P + Q) - h P - h Q) / 2))) ^ 2 * h P +
        2 * (-(h Q + 1) / (2 * ((h (P + Q) - h P - h Q) / 2))) *
          ((h (P + Q) - h P - h Q) / 2) + h Q = -1 := by
      rw [show (-(h Q + 1) / (2 * ((h (P + Q) - h P - h Q) / 2))) ^ 2 * h P =
        0 by simp [hP]]
      have h2B : 2 * ((h (P + Q) - h P - h Q) / 2) ≠ 0 :=
        mul_ne_zero two_ne_zero hB
      have hterm : 2 * (-(h Q + 1) / (2 * ((h (P + Q) - h P - h Q) / 2))) *
            ((h (P + Q) - h P - h Q) / 2) =
          (-(h Q + 1) / (2 * ((h (P + Q) - h P - h Q) / 2))) *
            (2 * ((h (P + Q) - h P - h Q) / 2)) := by ring
      rw [hterm, div_mul_cancel₀ _ h2B]
      ring
    rw [heq] at h1
    norm_num at h1
  have hcs : ∀ P Q : W.Point,
      ((h (P + Q) - h P - h Q) / 2) ^ 2 ≤ h P * h Q := by
    intro P Q
    by_cases hP : h P = 0
    · rw [hkernel P Q hP, hP]
      norm_num
    · have hPpos : 0 < h P := lt_of_le_of_ne (h_nonneg P) (Ne.symm hP)
      have h1 := hquad_real (-((h (P + Q) - h P - h Q) / 2) / h P) P Q
      have heq : (-((h (P + Q) - h P - h Q) / 2) / h P) ^ 2 * h P +
          2 * (-((h (P + Q) - h P - h Q) / 2) / h P) *
            ((h (P + Q) - h P - h Q) / 2) + h Q =
          h Q - ((h (P + Q) - h P - h Q) / 2) ^ 2 / h P := by
        field_simp [hP]
        ring
      rw [heq] at h1
      have h2 : ((h (P + Q) - h P - h Q) / 2) ^ 2 / h P ≤ h Q := by
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hPpos.le
      rw [div_mul_cancel₀ _ hP] at h3
      linarith [h3]
  have htorsion : ∀ P : W.Point, (∃ n : ℤ, n ≠ 0 ∧ n • P = 0) →
      h P = 0 := by
    intro P htor
    obtain ⟨n, hn, hPn⟩ := htor
    have h1 := hzsmul n P
    rw [hPn, hzero] at h1
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsq : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hnR
    exact (mul_eq_zero.mp h1.symm).resolve_left hsq
  have hshift : ∀ P Q : W.Point, h P = 0 → h (P + Q) = h Q := by
    intro P Q hP
    have h1 := hkernel P Q hP
    linarith
  refine ⟨h, fun P => rfl, h_nonneg, htorsion, hexpand, hcs, hkernel,
    hshift⟩
