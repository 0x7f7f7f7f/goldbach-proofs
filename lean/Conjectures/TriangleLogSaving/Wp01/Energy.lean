import Conjectures.TriangleLogSaving.Wp01.Defs

/- Adapted from CGandGameEngineLearner's Pc04.MontgomeryUpper.
The Cauchy product expansion and exterior tails are used with an interior
bound supplied by the Fourier transform of the weighted short difference. -/
noncomputable section
open MeasureTheory Filter Set AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma integral_inv_one_add_sq_Icc {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc (0 : ℝ) T, (1 : ℝ) / (1 + s) ^ 2) ≤ 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => -1 / (1 + t)) ((1 : ℝ) / (1 + x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hne : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
    have h := (hasDerivAt_const x (-1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + t) ^ 2) volume 0 T := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + t) ^ 2) (Set.uIcc (0 : ℝ) T) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        change (1 + t) ^ 2 ≠ 0
        exact pow_ne_zero 2 (by linarith [ht.1])
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : (0 : ℝ) < 1 + T := by linarith
  have hnn : 0 ≤ (1 : ℝ) / (1 + T) := by positivity
  linarith [show -1 / (1 + T) - -1 / (1 + (0 : ℝ)) = 1 - 1 / (1 + T) by ring]

private lemma integral_inv_one_add_sub_sq_Icc {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc (0 : ℝ) T, (1 : ℝ) / (1 + (T - s)) ^ 2) ≤ 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => 1 / (1 + (T - t))) ((1 : ℝ) / (1 + (T - x)) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hne : (1 : ℝ) + (T - x) ≠ 0 := by linarith [hx.2]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + (T - t)) (-1) x := by
      have h1 : HasDerivAt (fun t : ℝ => T - t) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub T
      simpa using h1.const_add (1 : ℝ)
    have h := (hasDerivAt_const x (1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + (T - t)) ^ 2) volume 0 T := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + (T - t)) ^ 2) (Set.uIcc (0 : ℝ) T) :=
      continuousOn_const.div
        ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).pow 2) fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        change (1 + (T - t)) ^ 2 ≠ 0
        exact pow_ne_zero 2 (by linarith [ht.2])
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : (0 : ℝ) < 1 + T := by linarith
  have hnn : 0 ≤ (1 : ℝ) / (1 + T) := by positivity
  linarith [show 1 / (1 + (T - T)) - 1 / (1 + (T - (0 : ℝ))) = 1 - 1 / (1 + T) by ring]

private lemma integrableOn_inv_one_add_sq_Ioi :
    IntegrableOn (fun u : ℝ => (1 : ℝ) / (1 + u) ^ 2) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2)) (Ioi (0 : ℝ)) := by
    have h := (integrable_inv_one_add_sq).integrableOn (s := Ioi (0 : ℝ))
    simpa only [one_div] using h
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / (1 + u) ^ 2) (Ioi (0 : ℝ)) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun u hu => by
      change (1 + u) ^ 2 ≠ 0
      exact pow_ne_zero 2 (by linarith [show (0 : ℝ) < u from hu])
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private lemma integral_inv_one_add_sq_Ioi :
    (∫ u in Ioi (0 : ℝ), (1 : ℝ) / (1 + u) ^ 2) = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -1 / (1 + t)) ((1 : ℝ) / (1 + x) ^ 2) x := by
    intro x hx
    have hne : (1 : ℝ) + x ≠ 0 := by linarith [show (0 : ℝ) ≤ x from hx]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
    have h := (hasDerivAt_const x (-1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have htend : Tendsto (fun t : ℝ => -1 / (1 + t)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ => (1 : ℝ) + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
    exact tendsto_const_nhds.div_atTop hadd
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_inv_one_add_sq_Ioi htend]
  norm_num

private lemma norm_sum_sq_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * starRingEnd ℂ (f j)).re := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 = ((∑ i ∈ s, f i) * starRingEnd ℂ (∑ j ∈ s, f j)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

private lemma S_in_norm_sq_expand (Z : ZetaZeroEnumeration) (L T s : ℝ) :
    ‖S_in Z L T s‖ ^ 2 =
      ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T,
        ((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2))) *
          Real.cos (((Z.zero m).im - (Z.zero n).im) * L) := by
  unfold S_in
  rw [norm_sum_sq_re]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hconj : starRingEnd ℂ
      (((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I)) =
      ((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((-(L * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj]
  have hmul :
      (((4 / (4 + ((Z.zero m).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((L * (Z.zero m).im : ℝ) : ℂ) * Complex.I)) *
      (((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((-(L * (Z.zero n).im) : ℝ) : ℂ) * Complex.I)) =
      (((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((((Z.zero m).im - (Z.zero n).im) * L : ℝ) : ℂ) * Complex.I) := by
    have hexp :
        Complex.exp (((L * (Z.zero m).im : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(L * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((Z.zero m).im - (Z.zero n).im) * L : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_mul_mul_comm, hexp, ← Complex.ofReal_mul]
  rw [hmul, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma integrable_cauchy_prod (y z : ℝ) :
    Integrable (fun s : ℝ => (4 / (4 + (s - y) ^ 2)) * (4 / (4 + (s - z) ^ 2))) := by
  have hdom : Integrable (fun s : ℝ => (4 : ℝ) * ((1 : ℝ) / (4 + (s - y) ^ 2))) :=
    (integrable_cauchy_shift y).const_mul 4
  have hcont : Continuous (fun s : ℝ => (4 / (4 + (s - y) ^ 2)) * (4 / (4 + (s - z) ^ 2))) := by
    refine Continuous.mul ?_ ?_
    · exact continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun s => by change (4 : ℝ) + (s - y) ^ 2 ≠ 0; positivity)
    · exact continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun s => by change (4 : ℝ) + (s - z) ^ 2 ≠ 0; positivity)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : 4 / (4 + (s - z) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (s - z)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / (4 + (s - y) ^ 2) by positivity)
  linarith [show (4 : ℝ) * (1 / (4 + (s - y) ^ 2)) = 4 / (4 + (s - y) ^ 2) * 1 by ring]

private lemma integral_norm_S_in_sq (Z : ZetaZeroEnumeration) (L T : ℝ) :
    Integrable (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) ∧
    (∫ s : ℝ, ‖S_in Z L T s‖ ^ 2) = Real.pi * F2 Z T L := by
  have hterm_int : ∀ m n : ℕ,
      Integrable (fun s : ℝ =>
        ((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2))) *
          Real.cos (((Z.zero m).im - (Z.zero n).im) * L)) := by
    intro m n
    have h := (integrable_cauchy_prod (Z.zero m).im (Z.zero n).im).mul_const
      (Real.cos (((Z.zero m).im - (Z.zero n).im) * L))
    refine h.congr (Filter.Eventually.of_forall fun s => ?_)
    have h1 : (s - (Z.zero m).im) ^ 2 = ((Z.zero m).im - s) ^ 2 := by ring
    have h2 : (s - (Z.zero n).im) ^ 2 = ((Z.zero n).im - s) ^ 2 := by ring
    dsimp only
    rw [h1, h2]
  have hint : Integrable (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) := by
    have heq : (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) =
        fun s : ℝ => ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T,
          ((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2))) *
            Real.cos (((Z.zero m).im - (Z.zero n).im) * L) :=
      funext (S_in_norm_sq_expand Z L T)
    rw [heq]
    exact integrable_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n
  refine ⟨hint, ?_⟩
  simp_rw [S_in_norm_sq_expand]
  rw [integral_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n]
  unfold F2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum_real _ _ fun n _ => hterm_int m n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_mul_const]
  have hsym : (∫ s : ℝ, (4 / (4 + ((Z.zero m).im - s) ^ 2)) *
      (4 / (4 + ((Z.zero n).im - s) ^ 2))) =
      ∫ s : ℝ, (4 / (4 + (s - (Z.zero m).im) ^ 2)) *
        (4 / (4 + (s - (Z.zero n).im) ^ 2)) := by
    congr 1; ext s
    have h1 : ((Z.zero m).im - s) ^ 2 = (s - (Z.zero m).im) ^ 2 := by ring
    have h2 : ((Z.zero n).im - s) ^ 2 = (s - (Z.zero n).im) ^ 2 := by ring
    rw [h1, h2]
  rw [hsym, integral_cauchy_prod]
  ring

private lemma F2_outside_bound (Z : ZetaZeroEnumeration) {Cin L T : ℝ}
    (hIn_neg : ∀ s : ℝ, s < 0 →
      (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ Cin * Real.log (T + 3) / (1 + (-s)))
    (hIn_pos : ∀ s : ℝ, T < s →
      (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ Cin * Real.log (T + 3) / (1 + (s - T))) :
    (∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) + (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2) ≤
      2 * Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by
  have hS_int_all := (integral_norm_S_in_sq Z L T).1
  have hS_le_sum : ∀ s : ℝ, ‖S_in Z L T s‖ ≤ ∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2) := by
    intro s
    unfold S_in
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hNeg_bound : (∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) ≤ Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by
    let g : ℝ → ℝ := fun s => (Cin * Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (-s)) ^ 2)
    have h1_int : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + (-s)) ^ 2) (Iio (0 : ℝ)) := by
      have hdom : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2)) (Iio (0 : ℝ)) := by
        simpa [one_div] using integrable_inv_one_add_sq.integrableOn (s := Iio (0 : ℝ))
      have hc : ContinuousOn (fun s : ℝ => (1 : ℝ) / (1 + (-s)) ^ 2) (Iio (0 : ℝ)) :=
        continuousOn_const.div ((continuousOn_const.add continuousOn_id.neg).pow 2) fun s hs => by
          change (1 + -s) ^ 2 ≠ 0
          exact pow_ne_zero 2 (by linarith [show s < 0 from hs])
      refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Iio) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
      have hs0 : s < 0 := hs
      have h1s : 0 < 1 + (-s) := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hg_int : IntegrableOn g (Iio (0 : ℝ)) := h1_int.const_mul _
    have hg_val : (∫ s in Iio (0 : ℝ), g s) = (Cin * Real.log (T + 3)) ^ 2 := by
      dsimp only [g]
      rw [integral_const_mul, ← integral_Iic_eq_integral_Iio]
      have h := integral_comp_neg_Ioi (f := fun u : ℝ => (1 : ℝ) / (1 + (-u)) ^ 2) (c := (0 : ℝ))
      simp only [neg_zero, neg_neg] at h
      rw [← h, integral_inv_one_add_sq_Ioi, mul_one]
    have hpt : ∀ s ∈ Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2 ≤ g s := by
      intro s hs
      have h1 := (hS_le_sum s).trans (hIn_neg s hs)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [g]
      have hsq : (Cin * Real.log (T + 3) / (1 + -s)) ^ 2 =
          (Cin * Real.log (T + 3)) ^ 2 * (1 / (1 + -s) ^ 2) := by rw [div_pow]; ring
      linarith
    calc
      (∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2)
        ≤ ∫ s in Iio (0 : ℝ), g s :=
          setIntegral_mono_on hS_int_all.integrableOn hg_int measurableSet_Iio hpt
      _ = (Cin * Real.log (T + 3)) ^ 2 := hg_val
      _ = Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by ring
  have hPos_bound : (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2) ≤ Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by
    let g : ℝ → ℝ := fun s => (Cin * Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (s - T)) ^ 2)
    have h1_int : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + (s - T)) ^ 2) (Ioi T) := by
      have hdom : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + (s - T) ^ 2)) (Ioi T) := by
        have hi0 : Integrable (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2)) := by
          simpa [one_div] using integrable_inv_one_add_sq
        exact (hi0.comp_sub_right T).integrableOn
      have hc : ContinuousOn (fun s : ℝ => (1 : ℝ) / (1 + (s - T)) ^ 2) (Ioi T) :=
        continuousOn_const.div
          ((continuousOn_const.add (continuousOn_id.sub continuousOn_const)).pow 2) fun s hs => by
          change (1 + (s - T)) ^ 2 ≠ 0
          exact pow_ne_zero 2 (by linarith [show T < s from hs])
      refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsT : T < s := hs
      have h1s : 0 < 1 + (s - T) := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hg_int : IntegrableOn g (Ioi T) := h1_int.const_mul _
    have hg_val : (∫ s in Ioi T, g s) = (Cin * Real.log (T + 3)) ^ 2 := by
      dsimp only [g]
      rw [integral_const_mul]
      have hderiv : ∀ x ∈ Ici T,
          HasDerivAt (fun t : ℝ => -1 / (1 + (t - T))) ((1 : ℝ) / (1 + (x - T)) ^ 2) x := by
        intro x hx
        have hne : (1 : ℝ) + (x - T) ≠ 0 := by linarith [show T ≤ x from hx]
        have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + (t - T)) 1 x := by
          simpa using ((hasDerivAt_id' x).sub_const T).const_add (1 : ℝ)
        have h := (hasDerivAt_const x (-1 : ℝ)).div hd hne
        convert h using 1
        field_simp [hne]
        ring
      have htend : Tendsto (fun t : ℝ => -1 / (1 + (t - T))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => t - T) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-T) tendsto_id
        have h2 : Tendsto (fun t : ℝ => (1 : ℝ) + (t - T)) atTop atTop :=
          tendsto_atTop_add_const_left atTop (1 : ℝ) h1
        exact tendsto_const_nhds.div_atTop h2
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h1_int htend]
      norm_num
    have hpt : ∀ s ∈ Ioi T, ‖S_in Z L T s‖ ^ 2 ≤ g s := by
      intro s hs
      have h1 := (hS_le_sum s).trans (hIn_pos s hs)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [g]
      have hsq : (Cin * Real.log (T + 3) / (1 + (s - T))) ^ 2 =
          (Cin * Real.log (T + 3)) ^ 2 * (1 / (1 + (s - T)) ^ 2) := by rw [div_pow]; ring
      linarith
    calc
      (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2)
        ≤ ∫ s in Ioi T, g s :=
          setIntegral_mono_on hS_int_all.integrableOn hg_int measurableSet_Ioi hpt
      _ = (Cin * Real.log (T + 3)) ^ 2 := hg_val
      _ = Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by ring
  linarith

private def err (T L w : ℝ) :=
  Real.exp (-4*L) + 1/T + 1/(1+w)^2 + 1/(1+(T-w))^2

private lemma err_integral {T : ℝ} (hT : 0 < T) (L : ℝ) :
    IntegrableOn (err T L) (Icc 0 T) ∧
    (∫ w in Icc 0 T, err T L w) ≤ 3 * (1 + T * Real.exp (-4*L)) := by
  let a := fun _ : ℝ => Real.exp (-4*L) + 1/T
  let b := fun w : ℝ => 1/(1+w)^2
  let c := fun w : ℝ => 1/(1+(T-w))^2
  have ha : IntegrableOn a (Icc 0 T) := integrableOn_const (by simp [Real.volume_Icc])
  have hb : IntegrableOn b (Icc 0 T) := by
    have hc : ContinuousOn b (Icc 0 T) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        (fun s hs => by change (1 + s) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hs.1]))
    exact hc.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn c (Icc 0 T) := by
    have hd : ContinuousOn c (Icc 0 T) :=
      continuousOn_const.div ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).pow 2)
        (fun s hs => by change (1 + (T - s)) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hs.2]))
    exact hd.integrableOn_compact isCompact_Icc
  have h0 : (∫ w in Icc 0 T, a w) = T * Real.exp (-4*L) + 1 := by
    dsimp only [a]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT.le, mul_add, mul_one_div, div_self hT.ne']
  have h1 : (∫ w in Icc 0 T, b w) ≤ 1 := integral_inv_one_add_sq_Icc hT.le
  have h2 : (∫ w in Icc 0 T, c w) ≤ 1 := integral_inv_one_add_sub_sq_Icc hT.le
  have hab : IntegrableOn (fun w => a w + b w) (Icc 0 T) := ha.add hb
  refine ⟨hab.add hc, ?_⟩
  change (∫ w in Icc 0 T, a w + b w + c w) ≤ _
  rw [integral_add (f := fun w => a w + b w) (g := c) hab hc,
    integral_add (f := a) (g := b) ha hb]
  linarith [show 0 ≤ T * Real.exp (-4*L) by positivity]

private lemma err_sq {T : ℝ} (hT : 0 < T) (L w : ℝ) :
    (Real.exp (-2*L) + border T w + 1/Real.sqrt T)^2 ≤ 4 * err T L w := by
  have hh (a b c d : ℝ) : (a + (b+c) + d)^2 ≤ 4 * (a^2 + d^2 + b^2 + c^2) := by
    linarith only [sq_nonneg (a-d), sq_nonneg (b-c), sq_nonneg (a+d-b-c)]
  have hexp : Real.exp (-2*L)^2 = Real.exp (-4*L) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  unfold border err
  refine (hh _ _ _ _).trans (le_of_eq ?_)
  rw [hexp, div_pow, Real.sq_sqrt hT.le, div_pow, div_pow, one_pow]

private lemma inside (Z : ZetaZeroEnumeration) {T : ℝ} (hT : 0 < T) (L A : ℝ)
    (hf : Integrable (fun w : ℝ => ‖four L (1/T) w‖^2))
    (hi : (∫ w : ℝ, ‖four L (1/T) w‖^2) ≤ 8 * (∫ t : ℝ, G 4 L (1/T) t))
    (hp : ∀ w ∈ Set.Icc (0:ℝ) T,
        ‖S_in Z L T w‖ ≤ A * (T * ‖four L (1/T) w‖ +
          Real.log (T+3) * (Real.exp (-2*L) + border T w + 1/Real.sqrt T))) :
    (∫ w in Icc (0 : ℝ) T, ‖S_in Z L T w‖^2) ≤
      16 * A^2 * (T^2 * (∫ t : ℝ, G 4 L (1/T) t)) + 24 * A^2 * V T L := by
  let a := fun w => T^2 * ‖four L (1/T) w‖^2
  let b := fun w => (Real.log (T+3))^2 * (4 * err T L w)
  have ha : IntegrableOn a (Icc 0 T) := (hf.const_mul _).integrableOn
  obtain ⟨he, heb⟩ := err_integral hT L
  have hb : IntegrableOn b (Icc 0 T) := (he.const_mul 4).const_mul _
  have hab : IntegrableOn (fun w => a w + b w) (Icc 0 T) := ha.add hb
  have hpt : ∀ w ∈ Icc (0:ℝ) T, ‖S_in Z L T w‖^2 ≤ 2 * A^2 * (a w + b w) := by
    intro w hw
    have hs (x y : ℝ) : (A * (x + y))^2 ≤ 2 * A^2 * (x^2 + y^2) := by
      rw [mul_pow]
      linarith only [mul_nonneg (sq_nonneg A) (sq_nonneg (x-y))]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hp w hw) 2).trans ((hs _ _).trans ?_)
    rw [mul_pow T, mul_pow (Real.log _)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (err_sq hT L w) (sq_nonneg _))) (by positivity)
  have ha' : (∫ w in Icc 0 T, a w) ≤ T^2 * (8 * (∫ t : ℝ, G 4 L (1/T) t)) := by
    dsimp only [a]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans hi)
      (sq_nonneg _)
  have hb' : (∫ w in Icc 0 T, b w) ≤ 12 * V T L := by
    dsimp only [b, V]
    rw [integral_const_mul, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heb (by norm_num : (0:ℝ) ≤ 4))
      (sq_nonneg (Real.log (T+3)))).trans (le_of_eq ?_)
    ring
  refine (setIntegral_mono_on (integral_norm_S_in_sq Z L T).1.integrableOn
    (hab.const_mul (2*A^2)) measurableSet_Icc hpt).trans ?_
  rw [integral_const_mul, integral_add (f := a) (g := b) ha hb]
  refine (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by positivity : 0 ≤ 2*A^2)).trans
    (le_of_eq ?_)
  ring

theorem energy (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ T L : ℝ, 2 ≤ T → 0 ≤ L →
      Integrable (G 4 L (1/T)) →
      Integrable (fun w : ℝ => ‖four L (1/T) w‖^2) →
      (∫ w : ℝ, ‖four L (1/T) w‖^2) ≤ 8 * (∫ t : ℝ, G 4 L (1/T) t) →
      (∀ w ∈ Set.Icc (0:ℝ) T,
        ‖S_in Z L T w‖ ≤ A * (T * ‖four L (1/T) w‖ +
          Real.log (T+3) * (Real.exp (-2*L) + border T w + 1/Real.sqrt T))) →
      F2 Z T L ≤ B * (T^2 * (∫ t : ℝ, G 4 L (1/T) t) + V T L) := by
  obtain ⟨Cin, hCin, hIn⟩ := in_cauchy_outside_pointwise Z hrh
  let D := (24 * A^2 + 2 * Cin^2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D / Real.pi, by positivity, ?_⟩
  intro T L hT _hL _hG hf hi hp
  have hTp : 0 < T := by linarith
  have hIcc_bound := inside Z hTp L A hf hi hp
  have hS_int_all := (integral_norm_S_in_sq Z L T).1
  obtain ⟨hIn_neg, hIn_pos⟩ := hIn T hT
  have hOut_bound := F2_outside_bound Z (L := L) hIn_neg hIn_pos
  have hcompl : (Icc (0 : ℝ) T)ᶜ = Iio (0 : ℝ) ∪ Ioi T := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases h0 : s < 0
      · exact Or.inl h0
      · push Not at h0
        exact Or.inr (lt_of_not_ge fun hle => h ⟨h0, hle⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi T) := Set.disjoint_left.mpr fun s h1 h2 => by
    have : s < 0 := h1
    have : T < s := h2
    linarith
  have htotal : Real.pi * F2 Z T L =
      (∫ s in Icc (0 : ℝ) T, ‖S_in Z L T s‖ ^ 2) +
      ((∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) +
       (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2)) := by
    rw [← (integral_norm_S_in_sq Z L T).2, ← integral_add_compl measurableSet_Icc hS_int_all,
        hcompl, setIntegral_union hdisj measurableSet_Ioi
          hS_int_all.integrableOn hS_int_all.integrableOn]
  let W := T^2 * (∫ t : ℝ, G 4 L (1/T) t)
  have hW : 0 ≤ W := by
    have hnonneg : 0 ≤ (∫ t : ℝ, G 4 L (1/T) t) :=
      integral_nonneg (fun t => by unfold G; positivity)
    unfold W
    positivity
  have hv : (Real.log (T+3))^2 ≤ V T L := by
    unfold V
    exact le_mul_of_one_le_right (sq_nonneg _)
      (le_add_of_nonneg_right (by positivity))
  have hcoef : 16 * A^2 ≤ D := by
    unfold D
    linarith [sq_nonneg A, sq_nonneg Cin]
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos, mul_comm (F2 Z T L), htotal]
  refine (add_le_add hIcc_bound hOut_bound).trans ?_
  calc
    16 * A^2 * W + 24 * A^2 * V T L + 2 * Cin^2 * (Real.log (T+3))^2
        ≤ D * W + 24 * A^2 * V T L + 2 * Cin^2 * V T L :=
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcoef hW) le_rfl)
        (mul_le_mul_of_nonneg_left hv (by positivity)))
    _ = D * (W + V T L) := by unfold D; ring

end StepZ
