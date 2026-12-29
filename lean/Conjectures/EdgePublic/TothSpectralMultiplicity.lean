import Mathlib

namespace SpecPoly97

open Polynomial

theorem out (s : ℝ) (m : ℕ) (c : Fin m → ℝ) (hc : ∃ i, c i ≠ 0) :
    ∃ t : Set ℝ, t.Finite ∧ ∀ y : ℝ, y ≠ 0 → y ∉ t →
      (∑ i : Fin m, c i*((s/(2*y))^(i.val+1)-y^(i.val+1))) ≠ 0 := by
  let p : ℝ[X] := ∑ i : Fin m, (C (c i*(s/2)^(i.val+1))*X^(m-(i.val+1)) -
    C (c i)*X^(m+(i.val+1)))
  have hp : p ≠ 0 := by
    obtain ⟨i,hi⟩ := hc
    have he : p.coeff (m+(i.val+1)) = -c i := by
      unfold p
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp only [coeff_sub, coeff_C_mul_X_pow,
          ite_eq_right (by omega : m+(i.val+1) ≠ m-(i.val+1)), ite_true, zero_sub]
      · intro j _ hj
        have hn : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp only [coeff_sub, coeff_C_mul_X_pow,
          ite_eq_right (by omega : m+(i.val+1) ≠ m-(j.val+1)),
          ite_eq_right (by omega : m+(i.val+1) ≠ m+(j.val+1)), sub_zero]
      · simp
    intro h
    rw [h, coeff_zero] at he
    exact (neg_ne_zero.mpr hi) he.symm
  refine ⟨{y | p.IsRoot y}, finite_setOfPred_isRoot hp, ?_⟩
  intro y hy ht hz
  apply ht
  change p.eval y = 0
  calc
    _ = y^m * (∑ i : Fin m, c i*((s/(2*y))^(i.val+1)-y^(i.val+1))) := by
      rw [Finset.mul_sum]
      unfold p
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : y^m * (s/(2*y))^(i.val+1) = (s / 2)^(i.val+1)*y^(m-(i.val+1)) := by
        rw [show s/(2*y) = s/2 / y by field_simp, div_pow, ← mul_div_assoc,
          div_eq_iff (pow_ne_zero _ hy), mul_assoc, ← pow_add, Nat.sub_add_cancel i.isLt,
          mul_comm]
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, pow_add]
      linear_combination -c i * hi
    _ = 0 := by rw [hz, mul_zero]

end SpecPoly97

namespace SpecIntegral97

open MeasureTheory Set Filter Topology

theorem pos (s : ℝ) (m : ℕ) (c : Fin m → ℝ) (hs : 0 < s) (hs2 : s < 2)
    (hp : ∃ t : Set ℝ, t.Finite ∧ ∀ y : ℝ, y ≠ 0 → y ∉ t →
      (∑ i : Fin m, c i*((s/(2*y))^(i.val+1)-y^(i.val+1))) ≠ 0) :
    0 < ∫ y in (0:ℝ)..1,
      let x := s/(2*y)
      if x < y ∧ 1 < x+y then
        (∑ i : Fin m, c i*(x^(i.val+1)-y^(i.val+1)))^2/(2*y) else 0 := by
  obtain ⟨t, ht, hp'⟩ := hp
  let x : ℝ → ℝ := fun y => s/(2*y)
  let U : Set ℝ := {y | x y < y ∧ 1 < x y + y}
  let p : ℝ → ℝ := fun y => ∑ i : Fin m, c i*((x y)^(i.val+1)-y^(i.val+1))
  let g : ℝ → ℝ := fun y => (p y)^2/(2*y)
  let f : ℝ → ℝ := fun y => if x y < y ∧ 1 < x y + y then g y else 0
  change 0 < ∫ y in (0:ℝ)..1, f y
  have hf : f = U.indicator g := by
    funext y
    by_cases hy : x y < y ∧ 1 < x y + y
    · exact (ite_eq_left hy).trans (indicator_of_mem (show y ∈ U from hy) g).symm
    · exact (ite_eq_right hy).trans (indicator_of_notMem (show y ∉ U from hy) g).symm
  rw [hf]
  have hm : Measurable x := by unfold x; fun_prop
  have hU : MeasurableSet U := (measurableSet_lt hm measurable_id').inter
    (measurableSet_lt (show Measurable (fun _ : ℝ => (1 : ℝ)) from measurable_const)
      (hm.add measurable_id'))
  have hc : ContinuousOn g (Icc (s/2) 1) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity : 0 < s/2) hy.1
    apply ContinuousAt.continuousWithinAt
    dsimp only [g, p, x]
    fun_prop (disch := positivity)
  have hint : IntervalIntegrable (U.indicator g) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_indicator_iff hU.nullMeasurableSet]
    apply hc.integrableOn_Icc.mono_set
    rintro y ⟨⟨hx, _⟩, hy, hy1⟩
    have hy2 : s < y*(2*y) := (div_lt_iff₀ (by positivity : 0 < 2*y)).mp hx
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hy1 hy.le], hy1⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] U.indicator g := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    change 0 ≤ U.indicator g y
    by_cases h : y ∈ U
    · rw [indicator_of_mem h]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hy.1.le)
    · rw [indicator_of_notMem h]
  refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg hint).mpr
    ⟨zero_lt_one, ?_⟩
  have hxc : ContinuousAt x 1 := by unfold x; fun_prop (disch := norm_num)
  have h1 : ∀ᶠ y in 𝓝 (1 : ℝ), 0 < y ∧ y ∈ U := by
    have ha : x 1 < 1 := by dsimp only [x]; linarith
    have hb : 1 < x 1 + 1 := by dsimp only [x]; linarith
    have hi : ContinuousAt (fun y : ℝ => y) 1 := continuousAt_id' _
    have hzero : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 1 := continuousAt_const
    have hone : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 1 := continuousAt_const
    exact (hzero.eventually_lt hi zero_lt_one).and
      ((hxc.eventually_lt hi ha).and (hone.eventually_lt (hxc.add hi) hb))
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := h1.exists_Ioo_subset
  have hsub : Ioo a 1 \ t ⊆ Function.support (U.indicator g) ∩ Ioc 0 1 := by
    rintro y ⟨⟨hay, hy1⟩, hyt⟩
    obtain ⟨hy, hyU⟩ := hab (show y ∈ Ioo a b from ⟨hay, hy1.trans hb⟩)
    refine ⟨Function.mem_support.mpr ?_, hy, hy1.le⟩
    rw [indicator_of_mem hyU]
    exact div_ne_zero (pow_ne_zero 2 (hp' y hy.ne' hyt)) (by positivity)
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [measure_sdiff_null (ht.measure_zero volume)]
  exact (Measure.measure_Ioo_pos volume).mpr ha

end SpecIntegral97

theorem Conjectures.EdgePublic.TothSpectralMultiplicity : (by
  classical
  exact (∀ (s : ℝ) (m : ℕ) (c : Fin m → ℝ), 0 < s → s < 2 → (∃ i, c i ≠ 0) →
 0 < ∫ y in (0:ℝ)..1,
  let x := s/(2*y)
  if x < y ∧ 1 < x+y then
    (∑ i : Fin m, c i*(x^(i.val+1)-y^(i.val+1)))^2/(2*y) else 0)) := by
  intro s m c hs hs2 hc
  exact SpecIntegral97.pos s m c hs hs2 (SpecPoly97.out s m c hc)
