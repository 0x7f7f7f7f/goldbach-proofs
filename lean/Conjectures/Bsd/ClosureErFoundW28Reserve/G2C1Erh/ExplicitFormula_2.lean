import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.ExplicitFormula_1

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

section IdealVonMangoldt
variable (K : Type) [Field K] [NumberField K]

/-- For `1 < s.re`, `exp (LSeries (logZetaCoeff K) s) = dedekindZeta K s`. -/
lemma exp_LSeries_logZetaCoeff_eq {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (logZetaCoeff K) s) = dedekindZeta K s := by
  have hnorm_le_half : ∀ v : FinPlace K, ‖Artin.Dedekind.weight K s v.asIdeal‖ ≤ 1 / 2 := by
    intro v
    have hp2 : 2 ≤ v.resPrime.val := v.resPrime.prop.two_le
    have habs_ge : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      rw [v.absNorm_eq]
      exact_mod_cast hp2.trans (Nat.le_self_pow (FinPlace.f_pos v).ne' _)
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by linarith
    simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
    calc
      (v.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) habs_ge (by norm_num)
      _ = 1 / 2 := by norm_num
  have hnorm_lt : ∀ v : FinPlace K, ‖Artin.Dedekind.weight K s v.asIdeal‖ < 1 := fun v =>
    (hnorm_le_half v).trans_lt (by norm_num)
  have hterm_eq : ∀ v : FinPlace K, ‖Artin.Dedekind.weight K s v.asIdeal‖ = (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
    intro v
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by
      rw [v.absNorm_eq]
      exact_mod_cast pow_pos v.resPrime.prop.pos _
    simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
  have hsum_log_norm : Summable (fun v : FinPlace K => ‖-Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal)‖) := by
    refine ((FinPlace.summable_absNorm K hs).mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
    have hlog_bd := Complex.norm_log_one_add_sub_self_le (z := -Artin.Dedekind.weight K s v.asIdeal) (by
      rw [norm_neg]; exact hnorm_lt v)
    rw [← sub_eq_add_neg, norm_neg, ← div_eq_mul_inv, div_div, mul_comm _ 2] at hlog_bd
    have htri := norm_sub_norm_le (Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal))
      (-Artin.Dedekind.weight K s v.asIdeal)
    rw [norm_neg] at htri
    have h1 : 1 - ‖Artin.Dedekind.weight K s v.asIdeal‖ ≥ 1 / 2 := by linarith [hnorm_le_half v]
    have h2 : ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ 2 / (2 * (1 - ‖Artin.Dedekind.weight K s v.asIdeal‖)) ≤
        ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
    have h3 : ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ 2 ≤ ‖Artin.Dedekind.weight K s v.asIdeal‖ := by
      nlinarith [norm_nonneg (Artin.Dedekind.weight K s v.asIdeal), hnorm_le_half v]
    rw [norm_neg, ← hterm_eq v]
    linarith
  have hexp_prod : HasProd (fun v : FinPlace K => (1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹)
      (Complex.exp (∑' v : FinPlace K, -Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal))) := by
    have ht := (Complex.continuous_exp.tendsto _).comp hsum_log_norm.of_norm.hasSum
    refine ht.congr fun S => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Complex.exp_neg, Complex.exp_log]
    intro h0
    have h1 := norm_sub_norm_le (1 : ℂ) (Artin.Dedekind.weight K s v.asIdeal)
    rw [h0, norm_zero, norm_one] at h1
    linarith [hnorm_lt v]
  have hexp_eq : Complex.exp (∑' v : FinPlace K, -Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal)) =
      dedekindZeta K s := hexp_prod.unique (Artin.Dedekind.euler K hs)
  rw [← hexp_eq]
  congr 1
  have htaylor : ∀ v : FinPlace K,
      -Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal) =
        ∑' k : ℕ, (Artin.Dedekind.weight K s v.asIdeal) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := fun v => by
    simpa [Nat.cast_add, Nat.cast_one] using (Complex.hasSum_taylorSeries_neg_log' (hnorm_lt v)).tsum_eq.symm
  simp_rw [htaylor]
  let g2 : FinPlace K × ℕ → ℂ := fun vk =>
    (Artin.Dedekind.weight K s vk.1.asIdeal) ^ (vk.2 + 1) / ((vk.2 + 1 : ℕ) : ℂ)
  have hg2_summ : Summable g2 := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun v => ?_, ?_⟩
    · have hgeom : Summable (fun k : ℕ => ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1)) :=
        (summable_geometric_of_lt_one (norm_nonneg _) (hnorm_lt v)).comp_injective Nat.succ_injective
      refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      simp only [g2, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos k)
    · refine ((FinPlace.summable_absNorm K hs).mul_left 2).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun v => ?_
      have hgeom : Summable (fun k : ℕ => ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1)) :=
        (summable_geometric_of_lt_one (norm_nonneg _) (hnorm_lt v)).comp_injective Nat.succ_injective
      have hle1 : ∑' k : ℕ, ‖g2 (v, k)‖ ≤ ∑' k : ℕ, ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1) := by
        refine Summable.tsum_le_tsum (fun k => ?_) ?_ hgeom
        · simp only [g2, norm_div, norm_pow, Complex.norm_natCast]
          exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos k)
        · refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
          simp only [g2, norm_div, norm_pow, Complex.norm_natCast]
          exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos k)
      have hsum_geom : ∑' k : ℕ, ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1) =
          ‖Artin.Dedekind.weight K s v.asIdeal‖ / (1 - ‖Artin.Dedekind.weight K s v.asIdeal‖) := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (hnorm_lt v),
          div_eq_mul_inv]
      calc
        ∑' k : ℕ, ‖g2 (v, k)‖ ≤ ‖Artin.Dedekind.weight K s v.asIdeal‖ / (1 - ‖Artin.Dedekind.weight K s v.asIdeal‖) :=
          hle1.trans_eq hsum_geom
        _ ≤ 2 * ‖Artin.Dedekind.weight K s v.asIdeal‖ := by
          rw [div_le_iff₀ (by linarith [hnorm_le_half v])]
          nlinarith [norm_nonneg (Artin.Dedekind.weight K s v.asIdeal), hnorm_le_half v]
        _ = 2 * (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by rw [hterm_eq v]
  rw [← hg2_summ.tsum_prod' (fun v => hg2_summ.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
  let proj : FinPlace K × ℕ → ℕ := fun vk => vk.1.asIdeal.absNorm ^ (vk.2 + 1)
  have hfib := (Equiv.sigmaFiberEquiv proj).tsum_eq g2
  have hsig := ((Equiv.sigmaFiberEquiv proj).summable_iff.mpr hg2_summ).tsum_sigma
  rw [← hfib]
  change _ = ∑' c, (g2 ∘ Equiv.sigmaFiberEquiv proj) c
  rw [hsig]
  unfold LSeries
  refine tsum_congr fun m => ?_
  by_cases hm : IsPrimePow m
  · have hm_ne : m ≠ 0 := hm.ne_zero
    have hp : m.minFac.Prime := Nat.minFac_prime hm.ne_one
    set p := m.minFac
    set r := m.factorization p
    have hm_eq : m = p ^ r := by
      obtain ⟨q, k, hq, hk, rfl⟩ := hm
      have hqp : q.Prime := Nat.prime_iff.mpr hq
      have hmf : (q ^ k).minFac = q := by
        have h1 : (q ^ k).minFac.Prime := Nat.minFac_prime (one_lt_pow₀ hqp.one_lt (by omega)).ne'
        exact (Nat.prime_dvd_prime_iff_eq h1 hqp).mp (h1.dvd_of_dvd_pow (Nat.minFac_dvd _))
      have hfac : (q ^ k).factorization q = k := by
        rw [Nat.Prime.factorization_pow hqp, Finsupp.single_eq_same]
      simp [p, r, hmf, hqp.factorization_self]
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      rw [this, pow_zero] at hm_eq
      exact hm.ne_one hm_eq
    have hlog_m : Real.log (m : ℝ) = (r : ℝ) * Real.log (p : ℝ) := by
      rw [hm_eq, Nat.cast_pow, Real.log_pow]
    have hlog_p_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    have hfib_eq : ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1 =
        (∑ v ∈ pPlaces K p, if v.f ∣ r then ((v.f : ℝ) / (r : ℝ) : ℂ) else 0) * ((m : ℂ) ^ (-s)) := by
      let S : Finset (FinPlace K) := (pPlaces K p).filter (fun v => v.f ∣ r)
      have htsum_eq : ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1 =
          ∑ v ∈ S, ((v.f : ℂ) / (r : ℂ)) * ((m : ℂ) ^ (-s)) := by
        let emb : S ≃ {vk : FinPlace K × ℕ // proj vk = m} :=
          { toFun := fun v =>
              ⟨(v.1, r / v.1.f - 1), by
                have hvS := Finset.mem_filter.mp v.2
                have hres : v.1.resPrime.val = p := mem_pPlaces.mp hvS.1
                have hdvd : v.1.f ∣ r := hvS.2
                have hqpos : 1 ≤ r / v.1.f := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (FinPlace.f_pos v.1)
                simp only [proj, v.1.absNorm_eq, hres, ← pow_mul, Nat.sub_add_cancel hqpos,
                  Nat.mul_div_cancel' hdvd, ← hm_eq]⟩
            invFun := fun x =>
              ⟨x.1.1, by
                have hpx : x.1.1.resPrime.val ^ (x.1.1.f * (x.1.2 + 1)) = p ^ r := by
                  have h := x.2
                  simp only [proj, x.1.1.absNorm_eq, ← pow_mul] at h
                  exact h.trans hm_eq
                have hres : x.1.1.resPrime.val = p := by
                  have hd : x.1.1.resPrime.val ∣ p ^ r := by
                    rw [← hpx]
                    exact dvd_pow_self _ (Nat.mul_ne_zero (FinPlace.f_pos _).ne' (Nat.succ_ne_zero _))
                  exact (Nat.prime_dvd_prime_iff_eq x.1.1.resPrime.prop hp).mp (x.1.1.resPrime.prop.dvd_of_dvd_pow hd)
                rw [hres] at hpx
                have hexp : x.1.1.f * (x.1.2 + 1) = r := Nat.pow_right_injective hp.two_le hpx
                exact Finset.mem_filter.mpr ⟨mem_pPlaces.mpr hres, ⟨x.1.2 + 1, hexp.symm⟩⟩⟩
            left_inv := fun v => Subtype.ext rfl
            right_inv := fun x => by
              apply Subtype.ext
              apply Prod.ext
              · rfl
              · have hpx : x.1.1.resPrime.val ^ (x.1.1.f * (x.1.2 + 1)) = p ^ r := by
                  have h := x.2
                  simp only [proj, x.1.1.absNorm_eq, ← pow_mul] at h
                  exact h.trans hm_eq
                have hres : x.1.1.resPrime.val = p := by
                  have hd : x.1.1.resPrime.val ∣ p ^ r := by
                    rw [← hpx]
                    exact dvd_pow_self _ (Nat.mul_ne_zero (FinPlace.f_pos _).ne' (Nat.succ_ne_zero _))
                  exact (Nat.prime_dvd_prime_iff_eq x.1.1.resPrime.prop hp).mp (x.1.1.resPrime.prop.dvd_of_dvd_pow hd)
                rw [hres] at hpx
                have hexp : x.1.1.f * (x.1.2 + 1) = r := Nat.pow_right_injective hp.two_le hpx
                have hdiv : r / x.1.1.f = x.1.2 + 1 := by
                  rw [← hexp, Nat.mul_div_cancel_left _ (FinPlace.f_pos _)]
                dsimp only
                omega }
        rw [← emb.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hvS := Finset.mem_filter.mp v.2
        have hdvd : v.1.f ∣ r := hvS.2
        have hres : v.1.resPrime.val = p := mem_pPlaces.mp hvS.1
        have hqpos : 1 ≤ r / v.1.f := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (FinPlace.f_pos v.1)
        have hpow_eq : (Artin.Dedekind.weight K s v.1.asIdeal) ^ (r / v.1.f - 1 + 1) = (m : ℂ) ^ (-s) := by
          rw [Nat.sub_add_cancel hqpos]
          simp only [Artin.Dedekind.weight]
          have h1 : ((v.1.asIdeal.absNorm : ℂ) ^ (-s)) ^ (r / v.1.f) =
              (((v.1.asIdeal.absNorm ^ (r / v.1.f) : ℕ) : ℂ)) ^ (-s) := by
            have habs_pos : (0 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
              rw [v.1.absNorm_eq]; exact_mod_cast pow_pos v.1.resPrime.prop.pos _
            have hpow_pos : (0 : ℝ) < ((v.1.asIdeal.absNorm ^ (r / v.1.f) : ℕ) : ℝ) := by
              rw [Nat.cast_pow]; exact pow_pos habs_pos _
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs_pos.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpow_pos.ne'),
              ← Complex.exp_nat_mul, ← Complex.ofReal_log habs_pos.le, ← Complex.ofReal_log hpow_pos.le,
              Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
          rw [h1]
          congr 2
          rw [v.1.absNorm_eq, hres, ← pow_mul, Nat.mul_div_cancel' hdvd, ← hm_eq]
        change (Artin.Dedekind.weight K s v.1.asIdeal) ^ (r / v.1.f - 1 + 1) /
            ((r / v.1.f - 1 + 1 : ℕ) : ℂ) = _
        rw [hpow_eq, Nat.sub_add_cancel hqpos, div_eq_mul_inv, mul_comm]
        congr 1
        have hf_ne : (v.1.f : ℂ) ≠ 0 := by exact_mod_cast (FinPlace.f_pos v.1).ne'
        have hq_cast : ((r / v.1.f : ℕ) : ℂ) = (r : ℂ) / (v.1.f : ℂ) := by
          rw [eq_div_iff hf_ne]
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [hq_cast, inv_div]
      rw [htsum_eq, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    change LSeries.term (logZetaCoeff K) s m = ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1
    rw [hfib_eq, LSeries.term_of_ne_zero hm_ne, div_eq_mul_inv, ← Complex.cpow_neg]
    congr 1
    simp only [logZetaCoeff, idealVonMangoldt, hm, ite_true, hlog_m, Complex.ofReal_div,
      Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · push_cast
      have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hlogC : Complex.log (p : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
        exact Complex.ofReal_ne_zero.mpr hlog_p_ne
      rw [show m.minFac = p from rfl]
      field_simp [hlogC, hr_ne]
    · simp
  · have hzero_term : LSeries.term (logZetaCoeff K) s m = 0 := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [LSeries.term_of_ne_zero hm0]
        simp [logZetaCoeff, idealVonMangoldt, hm]
    rw [hzero_term]
    have hempty : IsEmpty {vk : FinPlace K × ℕ // proj vk = m} := ⟨fun ⟨⟨v, k⟩, h⟩ => by
      apply hm
      rw [← h]
      simp only [proj, v.absNorm_eq, ← pow_mul]
      exact v.resPrime.prop.isPrimePow.pow (Nat.mul_ne_zero (FinPlace.f_pos v).ne' (Nat.succ_ne_zero k))⟩
    change 0 = ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1
    exact tsum_empty.symm

/-- Key analytic identity: for `1 < s.re`,
`LSeries (idealVonMangoldt K) s = -logDeriv g s + 1 / (s - 1)`. -/
theorem LSeries_idealVonMangoldt_eq {g : ℂ → ℂ} (hg : IsContinuation K g)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun m => (idealVonMangoldt K m : ℂ)) s = -logDeriv g s + 1 / (s - 1) := by
  have habs : LSeries.abscissaOfAbsConv (logZetaCoeff K) < s.re :=
    (abscissa_logZetaCoeff_le_one K).trans_lt (by exact_mod_cast hs)
  have hderiv_L := LSeries_hasDerivAt habs
  rw [logMul_logZetaCoeff] at hderiv_L
  have hderiv_exp : HasDerivAt (fun z => Complex.exp (LSeries (logZetaCoeff K) z))
      (Complex.exp (LSeries (logZetaCoeff K) s) * (-LSeries (fun m => (idealVonMangoldt K m : ℂ)) s)) s := by
    simpa [mul_comm] using hderiv_L.cexp
  have hev : (fun z => Complex.exp (LSeries (logZetaCoeff K) z)) =ᶠ[𝓝 s] dedekindZeta K := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1 : ℝ)) continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact exp_LSeries_logZetaCoeff_eq K hz
  have hderiv_zeta : HasDerivAt (dedekindZeta K)
      (dedekindZeta K s * (-LSeries (fun m => (idealVonMangoldt K m : ℂ)) s)) s := by
    rw [exp_LSeries_logZetaCoeff_eq K hs] at hderiv_exp
    exact hderiv_exp.congr_of_eventuallyEq hev.symm
  have hzeta_ne : dedekindZeta K s ≠ 0 := by
    rw [← exp_LSeries_logZetaCoeff_eq K hs]
    exact Complex.exp_ne_zero _
  have hlog_zeta : logDeriv (dedekindZeta K) s = -LSeries (fun m => (idealVonMangoldt K m : ℂ)) s := by
    rw [logDeriv_apply, hderiv_zeta.deriv, mul_div_cancel_left₀ _ hzeta_ne]
  have hev_g : g =ᶠ[𝓝 s] fun z => (z - 1) * dedekindZeta K z := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1 : ℝ)) continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact hg.eqOn z hz
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  have hlog_g : logDeriv g s = 1 / (s - 1) + logDeriv (dedekindZeta K) s := by
    have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hmul : HasDerivAt (fun z => (z - 1) * dedekindZeta K z)
        (1 * dedekindZeta K s + (s - 1) * deriv (dedekindZeta K) s) s :=
      h1.mul hderiv_zeta.differentiableAt.hasDerivAt
    have hdg : HasDerivAt g (1 * dedekindZeta K s + (s - 1) * deriv (dedekindZeta K) s) s :=
      hmul.congr_of_eventuallyEq hev_g
    rw [logDeriv_apply, hdg.deriv, hg.eqOn s hs, logDeriv_apply]
    field_simp [hs1, hzeta_ne]
  rw [hlog_g, hlog_zeta]
  ring

end IdealVonMangoldt

section ZeroFreeAndERH

variable (K : Type) [Field K] [NumberField K]

/-- For an analytic function `f` not identically zero around `z₀`, `(z - z₀) * logDeriv f z → m`
where `m = analyticOrderNatAt f z₀`. -/
lemma tendsto_mul_logDeriv_analyticOrder {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hne : analyticOrderAt f z₀ ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - z₀) * logDeriv f z) (𝓝[≠] z₀) (𝓝 (analyticOrderNatAt f z₀ : ℂ)) := by
  let m := analyticOrderNatAt f z₀
  have hord : analyticOrderAt f z₀ = (m : ENat) := (Nat.cast_analyticOrderNatAt hne).symm
  obtain ⟨h, hh_ana, hh_ne, hfac⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  have hfac' : ∀ᶠ z in 𝓝 z₀, f =ᶠ[𝓝 z] fun w => (w - z₀) ^ m * h w := by
    have h1 : ∀ᶠ w in 𝓝 z₀, f w = (w - z₀) ^ m * h w := by
      filter_upwards [hfac] with w hw
      simpa [smul_eq_mul] using hw
    exact eventually_eventually_nhds.mpr h1
  have hev : (fun z : ℂ => (z - z₀) * logDeriv f z) =ᶠ[𝓝[≠] z₀]
      fun z => (m : ℂ) + (z - z₀) * logDeriv h z := by
    have hopen_h : ∀ᶠ z in 𝓝 z₀, h z ≠ 0 ∧ AnalyticAt ℂ h z :=
      (hh_ana.continuousAt.eventually_ne hh_ne).and hh_ana.eventually_analyticAt
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hfac'.and hopen_h),
      self_mem_nhdsWithin] with z ⟨hdeq, hhz, hha⟩ hz0
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz0
    have hpow_ne : (z - z₀) ^ m ≠ 0 := pow_ne_zero m hsub
    have hd1 : HasDerivAt (fun w : ℂ => (w - z₀) ^ m) ((m : ℂ) * (z - z₀) ^ (m - 1)) z := by
      have h := (hasDerivAt_pow m (z - z₀)).comp z ((hasDerivAt_id z).sub_const z₀)
      rw [mul_one] at h
      exact h
    have hd2 : HasDerivAt h (deriv h z) z := hha.differentiableAt.hasDerivAt
    have hdf : HasDerivAt f ((m : ℂ) * (z - z₀) ^ (m - 1) * h z + (z - z₀) ^ m * deriv h z) z :=
      (hd1.mul hd2).congr_of_eventuallyEq hdeq
    have hfz : f z = (z - z₀) ^ m * h z := hdeq.self_of_nhds
    rw [logDeriv_apply, logDeriv_apply, hdf.deriv, hfz]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      have hpow' : (z - z₀) ^ m' ≠ 0 := pow_ne_zero m' hsub
      field_simp [hsub, hpow', hhz]
  have hcont : ContinuousAt (fun z : ℂ => (m : ℂ) + (z - z₀) * logDeriv h z) z₀ := by
    have hlogh : ContinuousAt (logDeriv h) z₀ := by
      unfold logDeriv
      exact (hh_ana.deriv.continuousAt).div hh_ana.continuousAt hh_ne
    exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlogh)
  have hlim : Tendsto (fun z : ℂ => (m : ℂ) + (z - z₀) * logDeriv h z) (𝓝[≠] z₀) (𝓝 (m : ℂ)) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    simpa [sub_self] using h1
  exact hlim.congr' hev.symm

end ZeroFreeAndERH

end G2C1Beal55Split
