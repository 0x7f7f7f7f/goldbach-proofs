import Conjectures.TriangleLogSaving.Zc02.Base

/- Adapts lingfengalg's Pc04.MontgomeryUpper, verified commit 5b1d2341db.
   The new estimates retain both leading constants in the pair sum. -/
open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable section
namespace ZDen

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

theorem energy (Z : ZetaZeroEnumeration) (L T : ℝ) :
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

theorem exterior (Z : ZetaZeroEnumeration) {Cin L T : ℝ}
    (hIn_neg : ∀ s : ℝ, s < 0 →
      (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ Cin * Real.log (T + 3) / (1 + (-s)))
    (hIn_pos : ∀ s : ℝ, T < s →
      (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ Cin * Real.log (T + 3) / (1 + (s - T))) :
    (∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) + (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2) ≤
      2 * Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by
  have hS_int_all := (energy Z L T).1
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

end ZDen
