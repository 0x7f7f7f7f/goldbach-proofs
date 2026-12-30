import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Base

/-!
A uniform comparison point for an arbitrary subset of sources.
Use a Euclidean quarter-ball in a chart centered at the requested pin.
Only the majorizing function in the chart needs to be integrated.
-/
noncomputable section

open Finset MeasureTheory Metric

namespace PotentialRange

namespace Near

variable {d : ℕ}

private abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def pole (m : ℕ) : Point m := Fin.cons 1 (fun _ => 0)

private theorem sphere_pole : sphere (pole d) := by
  simp [sphere, pole, Fin.sum_univ_succ]

private def patch (h : ℝ) (v : V d) : Point d :=
  Fin.cons (Real.sqrt (1 - (h * ‖v‖)^2)) (fun i => h * v i)

private def project (h : ℝ) (x : Point d) : V d :=
  WithLp.toLp 2 (fun j : Fin d => x j.succ / h)

private theorem patch_geometry {h : ℝ} (hh : 0 < h) (hh' : h ≤ 2)
    {v : V d} (hv : ‖v‖ < 1/4) :
    sphere (patch h v) ∧ chord (pole d) (patch h v) ≤ h := by
  have htail : ∑ i, (h * v i)^2 = (h * ‖v‖)^2 := by
    simp only [mul_pow, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  have ht : h * ‖v‖ ≤ h / 4 := by nlinarith
  have ht' : (h * ‖v‖)^2 ≤ (h / 4)^2 :=
    pow_le_pow_left₀ (by positivity) ht 2
  have ht'' : (h * ‖v‖)^2 ≤ 1 :=
    (pow_le_pow_left₀ (by positivity) (show h * ‖v‖ ≤ 1 by linarith) 2).trans (by norm_num)
  have ha := Real.sq_sqrt (sub_nonneg.mpr ht'')
  constructor
  · simp only [sphere, patch, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, htail, ha]
    ring
  apply (sq_le_sq₀ (chord_nn _ _) hh.le).mp
  rw [chord_sq]
  simp only [Fin.sum_univ_succ, pole, patch, Fin.cons_zero, Fin.cons_succ, zero_sub,
    neg_sq, htail]
  have hn := Real.sqrt_nonneg (1 - (h * ‖v‖)^2)
  have hb : Real.sqrt (1 - (h * ‖v‖)^2) ≤ 1 := by nlinarith [sq_nonneg (h * ‖v‖)]
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hb)]

private theorem project_le {h : ℝ} (hh : 0 < h) (v : V d) (x : Point d) :
    ‖v - project h x‖ ≤ chord (patch h v) x / h := by
  rw [le_div_iff₀ hh]
  apply (sq_le_sq₀ (by positivity) (chord_nn _ _)).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, chord_sq, Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun i _ => ?_)
  change (v i - x i.succ / h)^2 * h^2 ≤ ((patch h v) i.succ - x i.succ)^2
  rw [← mul_pow, sub_mul, div_mul_cancel₀ _ hh.ne', mul_comm (v i)]
  simp [patch]

private abbrev Rot (m : ℕ) := V (m+1) ≃ₗᵢ[ℝ] V (m+1)

private def turn (R : Rot d) (x : Point d) : Point d :=
  WithLp.ofLp (R (WithLp.toLp 2 x))

private theorem turn_chord (R : Rot d) (x y : Point d) :
    chord (turn R x) (turn R y) = chord x y := by
  rw [chord_dist, chord_dist]
  exact R.isometry.dist_eq _ _

private theorem sphere_norm (x : Point d) :
    sphere x ↔ ‖(WithLp.toLp 2 x : V (d+1))‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem turn_sphere (R : Rot d) {x : Point d} (hx : sphere x) : sphere (turn R x) := by
  rw [sphere_norm] at hx ⊢
  change ‖R (WithLp.toLp 2 x)‖ ^ 2 = 1
  rw [R.norm_map, hx]

private theorem turn_exists {z : Point d} (hz : sphere z) : ∃ R : Rot d, turn R (pole d) = z := by
  have hn : ‖(WithLp.toLp 2 (pole d) : V (d+1))‖ = ‖(WithLp.toLp 2 z : V (d+1))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact ((sphere_norm _).mp sphere_pole).trans ((sphere_norm _).mp hz).symm
  exact ⟨_, congrArg WithLp.ofLp (Submodule.reflection_sub hn)⟩

private def cutoff (t : ℝ) : V d → ℝ :=
  (ball (0 : V d) 1).indicator (fun v => ‖v‖ ^ (-t))

private theorem cutoff_nn (t : ℝ) (v : V d) : 0 ≤ cutoff t v := by
  unfold cutoff
  exact Set.indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg w) _) v

private theorem cutoff_integrable {t : ℝ} (hd : 1 ≤ d) (ht : t < (d : ℝ)) :
    Integrable (cutoff (d := d) t) := by
  unfold cutoff
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := t) ?_ ?_ ?_ ?_
  · simpa only [finrank_euclideanSpace_fin] using hd
  · simpa only [finrank_euclideanSpace_fin] using ht
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  · exact (by fun_prop : Measurable (fun v : V d => ‖v‖ ^ (-t))).aestronglyMeasurable

private theorem chart_average {t : ℝ} (hd : 1 ≤ d) (ht : t < (d : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} (a : Fin n → V d) (I : Finset (Fin n)),
      ∃ v : V d, ‖v‖ < 1/4 ∧ (∀ i, v ≠ a i) ∧
        ∑ i ∈ I, cutoff t (v - a i) ≤ B * I.card := by
  have : NeZero d := ⟨by omega⟩
  let U := ball (0 : V d) (1/4)
  have hU : volume U ≠ 0 := (Metric.measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1/4)).ne'
  have hf := cutoff_integrable hd ht
  have hnn : 0 ≤ ∫ v : V d, cutoff t v := integral_nonneg (cutoff_nn t)
  refine ⟨(volume.real U)⁻¹ * ∫ v : V d, cutoff t v, mul_nonneg (by positivity) hnn, ?_⟩
  intro n a I
  let f := fun v : V d => ∑ i ∈ I, cutoff t (v - a i)
  have fi : Integrable f := integrable_finsetSum I
    (f := fun i v => cutoff t (v - a i)) fun i _ => hf.comp_sub_right (a i)
  have fn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun v =>
    Finset.sum_nonneg fun i _ => cutoff_nn t (v - a i)
  have fsum : (∫ v, f v) = (I.card : ℝ) * ∫ v : V d, cutoff t v := by
    unfold f
    rw [integral_finsetSum I (f := fun i v => cutoff t (v - a i))
      (fun i _ => hf.comp_sub_right (a i))]
    simp only [integral_sub_right_eq_self, Finset.sum_const, nsmul_eq_mul]
  have hpos := measure_le_setAverage_pos hU measure_ball_ne_top fi.integrableOn
  have hnull : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero _
  rw [← measure_sdiff_null hnull] at hpos
  obtain ⟨v, ⟨hv, hvf⟩, havoid⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨v, mem_ball_zero_iff.mp hv, fun i he => havoid ⟨i, he.symm⟩, hvf.trans ?_⟩
  rw [setAverage_eq, smul_eq_mul]
  have hbound := setIntegral_le_integral (s := U) fi fn
  rw [fsum] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (volume.real U)⁻¹)).trans_eq ?_
  ring

private theorem kernel_control {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    kernel s r ≤ 2 * r ^ (-(if 0 < s then s else 1/2 : ℝ)) := by
  rcases hs.eq_or_lt with hzero | hp
  · subst s
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (-(1/2 : ℝ)))
    rw [Real.log_rpow hr] at hl
    simp only [kernel, lt_self_iff_false, ite_false, ite_true]
    linarith
  · simp only [kernel, hp, ite_true]
    linarith [Real.rpow_nonneg hr.le (-s)]

private theorem cutoff_control {t r : ℝ} (ht : 0 < t) {v : V d} (hv : 0 < ‖v‖)
    (hvr : ‖v‖ ≤ r) : r ^ (-t) ≤ 1 + cutoff t v := by
  refine (Real.rpow_le_rpow_of_nonpos hv hvr (neg_nonpos.mpr ht.le)).trans ?_
  by_cases h : v ∈ ball (0 : V d) 1
  · rw [cutoff, Set.indicator_of_mem h]
    exact le_add_of_nonneg_left zero_le_one
  · rw [cutoff, Set.indicator_of_notMem h, add_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt fun hl => h
      (mem_ball_zero_iff.mpr hl)) (neg_nonpos.mpr ht.le)

end Near

open Near in
theorem near_average {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {h : ℝ}, 0 < h → h ≤ 2 →
      ∀ z : Point d, sphere z → ∀ x : Fin N → Point d, (∀ i, sphere (x i)) →
      ∀ I : Finset (Fin N), ∃ y : Point d, sphere y ∧ chord z y ≤ h ∧
        (∀ i, y ≠ x i) ∧ ∑ i ∈ I, kernel s (chord y (x i) / h) ≤ C * I.card := by
  have hd : 1 ≤ d := by exact_mod_cast (show 0 < (d : ℝ) from hs.trans_lt hsd)
  let t := if 0 < s then s else (1/2 : ℝ)
  have ht : 0 < t := by unfold t; split <;> linarith
  have htd : t < (d : ℝ) := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    unfold t
    split <;> linarith
  obtain ⟨B, hB, hmean⟩ := chart_average hd htd
  refine ⟨2 * (1 + B), by positivity, ?_⟩
  intro N h hh hh' z hz x _ I
  obtain ⟨R, hR⟩ := turn_exists hz
  let a := fun i => project h (turn R.symm (x i))
  obtain ⟨v, hv, hva, hvB⟩ := hmean a I
  obtain ⟨hy, hyh⟩ := patch_geometry hh hh' hv
  let y := turn R (patch h v)
  have hdv (i : Fin N) : ‖v - a i‖ ≤ chord y (x i) / h := by
    have hi : turn R (turn R.symm (x i)) = x i := by simp [turn]
    have hci := turn_chord R (patch h v) (turn R.symm (x i))
    rw [hi] at hci
    unfold y
    rw [hci]
    exact project_le hh v _
  have hvp (i : Fin N) : 0 < ‖v - a i‖ := norm_sub_pos_iff.mpr (hva i)
  have hpos (i : Fin N) := (hvp i).trans_le (hdv i)
  refine ⟨y, turn_sphere R hy, ?_, ?_, ?_⟩
  · unfold y
    rw [← hR, turn_chord]
    exact hyh
  · intro i hi
    have hi' := hpos i
    rw [hi, chord_self, zero_div] at hi'
    exact lt_irrefl _ hi'
  calc
    _ ≤ ∑ i ∈ I, 2 * (1 + cutoff t (v - a i)) := by
      exact Finset.sum_le_sum fun i _ => (kernel_control hs (hpos i)).trans
        (mul_le_mul_of_nonneg_left (cutoff_control ht (hvp i) (hdv i)) (by norm_num))
    _ = 2 * ((I.card : ℝ) + ∑ i ∈ I, cutoff t (v - a i)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp
    _ ≤ 2 * (1 + B) * I.card := by linarith

end PotentialRange

end
