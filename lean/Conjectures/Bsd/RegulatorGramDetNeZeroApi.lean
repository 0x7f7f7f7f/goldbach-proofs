import Mathlib
open scoped Classical

/-- Gram determinant of the canonical-height pairing is nonzero on a
torsion-independent family, over a number field.  The height `h` is
the `limUnder` expression used verbatim in the BSD entrance
statements, and the matrix entries are the entrance Gram entries
`(h (B i + B j) - h (B i) - h (B j)) / 2`.  If the determinant
vanished, a nonzero real kernel vector would exist; rounding large
integer multiples of that vector gives integral combinations of the
family whose canonical heights stay bounded (the quadratic form of
the rounding errors), hence whose naive heights stay bounded by the
uniform Tate-limit bound.  Mathlib's Northcott finiteness over a
number field then forces two of these combinations to coincide,
contradicting torsion-independence once the step is large enough
that the rounded distinguished coordinate strictly moves.  This is
the regulator-nonvanishing input for the entrances once combined
with torsion-independence of the lifted `finBasis` family; BSD
itself, analytic continuation and Sha/Tamagawa factors are not
claimed.  Self-proved from Mathlib's approximate parallelogram law
and Northcott instance. -/
theorem Conjectures.Bsd.RegulatorGramDetNeZeroApi : ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic], ∃ h : W.Point → ℝ, (∀ P : W.Point, h P = Filter.atTop.limUnder (fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n)) ∧ ∀ (r : ℕ) (B : Fin r → W.Point), (∀ n : Fin r → ℤ, (∃ t : ℤ, t ≠ 0 ∧ t • ∑ i, n i • B i = 0) → ∀ i, n i = 0) → (Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det ≠ 0 := by
  intro K _ _ _ W _
  obtain ⟨C0, hC0⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W
  set a : W.Point → ℕ → ℝ :=
    fun P n => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n with ha
  set h : W.Point → ℝ := fun P => Filter.atTop.limUnder (a P) with hh
  have hnaive0 : (0 : W.Point).naiveHeight = 0 := by
    simp [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁,
      WeierstrassCurve.Affine.Point.xRep]
  have hdouble : ∀ Q : W.Point,
      |(2 • Q).naiveHeight - 4 * Q.naiveHeight| ≤ |C0| := by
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
  have htend : ∀ P : W.Point,
      Filter.Tendsto (a P) Filter.atTop (nhds (h P)) := by
    intro P
    have hgeo : Summable (fun n : ℕ => |C0| / 2 ^ (n + 1)) := by
      have h1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (h1.mul_left (|C0| / 2)).congr (fun n => ?_)
      rw [div_pow, one_pow]
      field_simp
      ring
    have hsumm : Summable (fun n : ℕ => a P (n + 1) - a P n) := by
      refine Summable.of_norm_bounded hgeo (fun n => ?_)
      rw [Real.norm_eq_abs]
      exact hdiff P n
    have hlim : Filter.Tendsto (a P) Filter.atTop
        (nhds (a P 0 + ∑' n : ℕ, (a P (n + 1) - a P n))) := by
      refine (hsumm.tendsto_sum_tsum_nat.const_add (a P 0)).congr
        (fun n => ?_)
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
      rw [← smul_add, ← smul_sub] at h1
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
      exact div_le_div_of_nonneg_right (h1.trans (le_abs_self C0))
        (by positivity)
    have hs0 : Filter.Tendsto s Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm hsbound ?_
      have h1 : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n)
          Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Filter.Tendsto (fun n : ℕ => |C0| / 4 ^ n)
          Filter.atTop (nhds 0) := by
        simpa [div_pow, div_eq_mul_inv] using h1.const_mul |C0|
      exact h2
    have hslim : Filter.Tendsto s Filter.atTop
        (nhds (h (P + Q) + h (P - Q) - (2 * h P + 2 * h Q))) := by
      refine (((htend (P + Q)).add (htend (P - Q))).sub
        (((htend P).const_mul 2).add ((htend Q).const_mul 2))).congr
        (fun n => ?_)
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
          rw [pow_succ]; ring
        have hdiff' : |C0| / 2 ^ (n + 1) =
            |C0| * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [div_pow, one_pow]; ring
        rw [hdiff'] at hstep
        refine htri.trans ?_
        have hsum : |a Q (n + 1) - a Q n| + |a Q n - a Q 0| ≤
            |C0| * (1 / 2 : ℝ) ^ (n + 1) + |C0| * (1 - (1 / 2) ^ n) := by
          linarith [hstep, ih]
        refine hsum.trans_eq ?_
        rw [hpow]; ring
    have hlim : Filter.Tendsto (fun n : ℕ => |a Q n - a Q 0|)
        Filter.atTop (nhds |h Q - a Q 0|) :=
      ((htend Q).sub tendsto_const_nhds).abs
    have hle : |h Q - a Q 0| ≤ |C0| := by
      refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
      refine Filter.Eventually.of_forall (fun n => ?_)
      refine (hpart n).trans ?_
      have h1 : (1 : ℝ) - (1 / 2) ^ n ≤ 1 := by
        have hnn : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        linarith
      calc |C0| * (1 - (1 / 2 : ℝ) ^ n) ≤ |C0| * 1 :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg C0)
        _ = |C0| := mul_one _
    rwa [ha0] at hle
  -- Polarization pairing and its bilinearity, from the parallelogram law.
  set Bp : W.Point → W.Point → ℝ :=
    fun P Q => (h (P + Q) - h P - h Q) / 2 with hBpdef
  have hBp_alt : ∀ P Q : W.Point,
      Bp P Q = (h (P + Q) - h (P - Q)) / 4 := by
    intro P Q
    have e := hpara P Q
    show (h (P + Q) - h P - h Q) / 2 = (h (P + Q) - h (P - Q)) / 4
    linarith
  have hBp_symm : ∀ P Q : W.Point, Bp P Q = Bp Q P := by
    intro P Q
    show (h (P + Q) - h P - h Q) / 2 = (h (Q + P) - h Q - h P) / 2
    rw [add_comm P Q]
    ring
  have hBp_zero_left : ∀ Q : W.Point, Bp 0 Q = 0 := by
    intro Q
    show (h (0 + Q) - h 0 - h Q) / 2 = 0
    rw [zero_add, hzero]
    ring
  have hBp_add_left : ∀ X Z Y : W.Point,
      Bp (X + Z) Y = Bp X Y + Bp Z Y := by
    intro X Z Y
    have e1 := hpara (X + Y) Z
    have e2 := hpara (Z - Y) X
    have e3 := hpara X Y
    have e4 := hpara Z Y
    rw [show X + Y + Z = X + Z + Y by abel] at e1
    rw [show Z - Y + X = X + Z - Y by abel,
      show Z - Y - X = -(X + Y - Z) by abel, heven] at e2
    rw [hBp_alt, hBp_alt, hBp_alt]
    linarith
  have hBp_add_right : ∀ P X Z : W.Point,
      Bp P (X + Z) = Bp P X + Bp P Z := by
    intro P X Z
    rw [hBp_symm P (X + Z), hBp_add_left, hBp_symm X P, hBp_symm Z P]
  have hBp_neg_left : ∀ P Q : W.Point, Bp (-P) Q = -Bp P Q := by
    intro P Q
    rw [hBp_alt, hBp_alt,
      show -P + Q = -(P - Q) by abel, show -P - Q = -(P + Q) by abel,
      heven, heven]
    ring
  have hBp_nat_left : ∀ (n : ℕ) (P Q : W.Point),
      Bp (n • P) Q = (n : ℝ) * Bp P Q := by
    intro n P Q
    induction n with
    | zero => simp [hBp_zero_left]
    | succ n ih =>
      have hsucc : (n + 1) • P = n • P + P := by module
      rw [hsucc, hBp_add_left, ih]
      push_cast
      ring
  have hBp_zsmul_left : ∀ (n : ℤ) (P Q : W.Point),
      Bp (n • P) Q = (n : ℝ) * Bp P Q := by
    intro n P Q
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [show ((m : ℤ)) • P = m • P by module, hBp_nat_left]
      push_cast
      ring
    · rw [show (-(m : ℤ)) • P = -(m • P) by module, hBp_neg_left,
        hBp_nat_left]
      push_cast
      ring
  have hBp_zsmul : ∀ (n m : ℤ) (P Q : W.Point),
      Bp (n • P) (m • Q) = (n : ℝ) * (m : ℝ) * Bp P Q := by
    intro n m P Q
    rw [hBp_zsmul_left, hBp_symm P (m • Q), hBp_zsmul_left,
      hBp_symm Q P]
    ring
  have hBp_self : ∀ P : W.Point, Bp P P = h P := by
    intro P
    have e := hpara P P
    rw [sub_self, hzero] at e
    rw [hBp_alt, sub_self, hzero]
    linarith
  have hBp_sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → W.Point)
      (Q : W.Point), Bp (∑ i ∈ s, f i) Q = ∑ i ∈ s, Bp (f i) Q := by
    intro ι s f Q
    induction s using Finset.induction with
    | empty => simp [hBp_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hBp_add_left, ih, Finset.sum_insert ha]
  have hBp_sum_right : ∀ {ι : Type} (s : Finset ι) (P : W.Point)
      (f : ι → W.Point), Bp P (∑ i ∈ s, f i) = ∑ i ∈ s, Bp P (f i) := by
    intro ι s P f
    induction s using Finset.induction with
    | empty =>
      simp [hBp_symm P 0, hBp_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hBp_add_right, ih, Finset.sum_insert ha]
  refine ⟨h, fun P => rfl, ?_⟩
  intro r B hB
  by_contra hdet
  set G : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j => Bp (B i) (B j) with hGdef
  have hdetG : G.det = 0 := hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetG
  have hker : ∀ i, ∑ j, Bp (B i) (B j) * v j = 0 := by
    intro i
    have hi := congrFun hv i
    simpa [hGdef, Matrix.mulVec, dotProduct] using hi
  have hker' : ∀ j, ∑ i, Bp (B i) (B j) * v i = 0 := by
    intro j
    rw [← hker j]
    apply Finset.sum_congr rfl
    intro i _
    rw [hBp_symm (B i) (B j)]
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv0 (funext hc)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / |v k|)
  have hkpos : 0 < |v k| := abs_pos.mpr hk
  have hLv : 1 < (L : ℝ) * |v k| := (div_lt_iff₀ hkpos).mp hL
  set nn : ℕ → Fin r → ℤ := fun m i => round ((m : ℝ) * v i) with hnndef
  set ee : ℕ → Fin r → ℝ :=
    fun m i => (nn m i : ℝ) - (m : ℝ) * v i with heedef
  have hee_bound : ∀ m i, |ee m i| ≤ 1 / 2 := by
    intro m i
    show |(nn m i : ℝ) - (m : ℝ) * v i| ≤ 1 / 2
    show |(round ((m : ℝ) * v i) : ℝ) - (m : ℝ) * v i| ≤ 1 / 2
    rw [abs_sub_comm]
    exact abs_sub_round _
  -- Quadratic-form sums against a kernel vector vanish.
  have hquad : ∀ x y : Fin r → ℝ,
      (∀ i, ∑ j, Bp (B i) (B j) * y j = 0) →
      ∑ i, ∑ j, x i * y j * Bp (B i) (B j) = 0 := by
    intro x y hy
    have hterm : ∀ i, ∑ j, x i * y j * Bp (B i) (B j) = 0 := by
      intro i
      have heq : ∑ j, x i * y j * Bp (B i) (B j) =
          x i * ∑ j, Bp (B i) (B j) * y j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [heq, hy i, mul_zero]
    exact Finset.sum_eq_zero (fun i _ => hterm i)
  have hquad' : ∀ x y : Fin r → ℝ,
      (∀ j, ∑ i, Bp (B i) (B j) * x i = 0) →
      ∑ i, ∑ j, x i * y j * Bp (B i) (B j) = 0 := by
    intro x y hx
    rw [Finset.sum_comm]
    have hterm : ∀ j, ∑ i, x i * y j * Bp (B i) (B j) = 0 := by
      intro j
      have heq : ∑ i, x i * y j * Bp (B i) (B j) =
          y j * ∑ i, Bp (B i) (B j) * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [heq, hx j, mul_zero]
    exact Finset.sum_eq_zero (fun j _ => hterm j)
  have hker_smul : ∀ m : ℕ, ∀ i,
      ∑ j, Bp (B i) (B j) * ((m : ℝ) * v j) = 0 := by
    intro m i
    have heq : ∑ j, Bp (B i) (B j) * ((m : ℝ) * v j) =
        (m : ℝ) * ∑ j, Bp (B i) (B j) * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq, hker i, mul_zero]
  have hker'_smul : ∀ m : ℕ, ∀ j,
      ∑ i, Bp (B i) (B j) * ((m : ℝ) * v i) = 0 := by
    intro m j
    have heq : ∑ i, Bp (B i) (B j) * ((m : ℝ) * v i) =
        (m : ℝ) * ∑ i, Bp (B i) (B j) * v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq, hker' j, mul_zero]
  set D : ℝ := ∑ i, ∑ j, |Bp (B i) (B j)| / 4 with hDdef
  have hP_bound : ∀ m : ℕ,
      (∑ i, nn m i • B i).naiveHeight ≤ D + |C0| := by
    intro m
    set S : W.Point := ∑ i, nn m i • B i with hSdef
    have hS_quad : h S =
        ∑ i, ∑ j, (nn m i : ℝ) * (nn m j : ℝ) * Bp (B i) (B j) := by
      calc h S = Bp S S := (hBp_self S).symm
        _ = ∑ i, Bp (nn m i • B i) S := hBp_sum_left Finset.univ _ S
        _ = ∑ i, ∑ j, Bp (nn m i • B i) (nn m j • B j) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hBp_sum_right Finset.univ _ _
        _ = ∑ i, ∑ j, (nn m i : ℝ) * (nn m j : ℝ) * Bp (B i) (B j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hBp_zsmul _ _ _ _
    have hnn_eq : ∀ i, (nn m i : ℝ) = ee m i + (m : ℝ) * v i := by
      intro i
      show (nn m i : ℝ) = ((nn m i : ℝ) - (m : ℝ) * v i) + (m : ℝ) * v i
      ring
    have hS_err : h S =
        ∑ i, ∑ j, ee m i * ee m j * Bp (B i) (B j) := by
      rw [hS_quad]
      have hexpand : ∀ i j,
          (nn m i : ℝ) * (nn m j : ℝ) * Bp (B i) (B j) =
          ee m i * ee m j * Bp (B i) (B j) +
          (ee m i * ((m : ℝ) * v j) * Bp (B i) (B j) +
           ((m : ℝ) * v i) * ee m j * Bp (B i) (B j) +
           ((m : ℝ) * v i) * ((m : ℝ) * v j) * Bp (B i) (B j)) := by
        intro i j
        rw [hnn_eq i, hnn_eq j]
        ring
      have hcross : ∑ i, ∑ j,
          (ee m i * ((m : ℝ) * v j) * Bp (B i) (B j) +
           ((m : ℝ) * v i) * ee m j * Bp (B i) (B j) +
           ((m : ℝ) * v i) * ((m : ℝ) * v j) * Bp (B i) (B j)) = 0 := by
        have hsplit : ∀ i, ∑ j,
            (ee m i * ((m : ℝ) * v j) * Bp (B i) (B j) +
             ((m : ℝ) * v i) * ee m j * Bp (B i) (B j) +
             ((m : ℝ) * v i) * ((m : ℝ) * v j) * Bp (B i) (B j)) =
            (∑ j, ee m i * ((m : ℝ) * v j) * Bp (B i) (B j)) +
            (∑ j, ((m : ℝ) * v i) * ee m j * Bp (B i) (B j)) +
            (∑ j, ((m : ℝ) * v i) * ((m : ℝ) * v j) * Bp (B i) (B j)) := by
          intro i
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl (fun i _ => hsplit i)).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          hquad (ee m) (fun j => (m : ℝ) * v j) (hker_smul m),
          hquad' (fun i => (m : ℝ) * v i) (ee m) (hker'_smul m),
          hquad (fun i => (m : ℝ) * v i) (fun j => (m : ℝ) * v j)
            (hker_smul m)]
        ring
      refine (Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => hexpand i j))).trans ?_
      refine (Finset.sum_congr rfl
        (fun i _ => Finset.sum_add_distrib)).trans ?_
      rw [Finset.sum_add_distrib, hcross, add_zero]
    have hS_abs : |h S| ≤ D := by
      rw [hS_err]
      show |∑ i, ∑ j, ee m i * ee m j * Bp (B i) (B j)| ≤
        ∑ i, ∑ j, |Bp (B i) (B j)| / 4
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 := hee_bound m i
      have h2 := hee_bound m j
      have hprod : |ee m i * ee m j * Bp (B i) (B j)| =
          |ee m i| * |ee m j| * |Bp (B i) (B j)| := by
        rw [abs_mul, abs_mul]
      rw [hprod]
      have hnn1 : (0 : ℝ) ≤ |ee m i| := abs_nonneg _
      have hnn2 : (0 : ℝ) ≤ |Bp (B i) (B j)| := abs_nonneg _
      calc |ee m i| * |ee m j| * |Bp (B i) (B j)|
          ≤ (1 / 2) * (1 / 2) * |Bp (B i) (B j)| := by
            apply mul_le_mul_of_nonneg_right _ hnn2
            exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = |Bp (B i) (B j)| / 4 := by ring
    have hb := hbound S
    have hnaive_le : S.naiveHeight ≤ h S + |C0| := by
      have h1 : S.naiveHeight - h S ≤ |C0| := by
        have h2 : -(h S - S.naiveHeight) ≤ |h S - S.naiveHeight| :=
          neg_le_abs _
        linarith
      linarith
    have hh_le : h S ≤ D := le_trans (le_abs_self _) hS_abs
    show S.naiveHeight ≤ D + |C0|
    linarith
  have hfin : {Q : W.Point | Q.naiveHeight ≤ D + |C0|}.Finite :=
    WeierstrassCurve.Affine.finite_naiveHeight_le W (D + |C0|)
  haveI := hfin.fintype
  haveI : Finite {Q : W.Point | Q.naiveHeight ≤ D + |C0|} :=
    Finite.of_fintype _
  obtain ⟨s, t, hst, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun s : ℕ => (⟨∑ i, nn (L * s) i • B i, hP_bound (L * s)⟩ :
      {Q : W.Point | Q.naiveHeight ≤ D + |C0|}))
  have hPt : ∑ i, nn (L * s) i • B i = ∑ i, nn (L * t) i • B i :=
    congrArg Subtype.val heq
  have hcoeff : nn (L * s) k = nn (L * t) k := by
    have hdiff0 : ∑ i, (nn (L * s) i - nn (L * t) i) • B i = 0 := by
      have heq2 : ∑ i, (nn (L * s) i - nn (L * t) i) • B i =
          (∑ i, nn (L * s) i • B i) - ∑ i, nn (L * t) i • B i := by
        refine (Finset.sum_congr rfl
          (fun i _ => sub_smul _ _ _)).trans ?_
        rw [Finset.sum_sub_distrib]
      rw [heq2, hPt, sub_self]
    have hkk := hB (fun i => nn (L * s) i - nn (L * t) i)
      ⟨1, one_ne_zero, by simpa using hdiff0⟩ k
    exact sub_eq_zero.mp hkk
  have hsep : ∀ a b : ℕ, a < b → nn (L * a) k ≠ nn (L * b) k := by
    intro a b hab hEq
    have e1 := hee_bound (L * a) k
    have e2 := hee_bound (L * b) k
    have hdiff_eq : ee (L * b) k - ee (L * a) k =
        -((L : ℝ) * ((b : ℝ) - (a : ℝ)) * v k) := by
      show ((nn (L * b) k : ℝ) - ((L * b : ℕ) : ℝ) * v k) -
          ((nn (L * a) k : ℝ) - ((L * a : ℕ) : ℝ) * v k) =
        -((L : ℝ) * ((b : ℝ) - (a : ℝ)) * v k)
      rw [← hEq]
      push_cast
      ring
    have hle : |(L : ℝ) * ((b : ℝ) - (a : ℝ)) * v k| ≤ 1 := by
      have htri : |ee (L * b) k - ee (L * a) k| ≤
          |ee (L * b) k| + |ee (L * a) k| := abs_sub _ _
      rw [hdiff_eq, abs_neg] at htri
      linarith
    have hb1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have hcast : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast hab
      push_cast at hcast
      linarith
    have hge : (L : ℝ) * |v k| ≤
        |(L : ℝ) * ((b : ℝ) - (a : ℝ)) * v k| := by
      have hLnn : (0 : ℝ) ≤ (L : ℝ) := by positivity
      have hprod_nn : (0 : ℝ) ≤ (L : ℝ) * |v k| :=
        mul_nonneg hLnn (abs_nonneg _)
      calc (L : ℝ) * |v k| = ((L : ℝ) * |v k|) * 1 := by ring
        _ ≤ ((L : ℝ) * |v k|) * ((b : ℝ) - (a : ℝ)) :=
            mul_le_mul_of_nonneg_left hb1 hprod_nn
        _ = |(L : ℝ) * ((b : ℝ) - (a : ℝ)) * v k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hLnn,
              abs_of_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ))]
            ring
    linarith
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact hsep s t hlt hcoeff
  · exact hsep t s hgt hcoeff.symm
