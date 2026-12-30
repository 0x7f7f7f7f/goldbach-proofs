import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RangeAPI

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ}

namespace ChartGeometry

private def q (h : ℝ) (z : Flat d) := h^2 * ‖z‖^2/4

private theorem positive (h : ℝ) (z : Flat d) : 0 < 1 + q h z := by
  unfold q
  positivity

private theorem bnonneg (h : ℝ) (z : Flat d) : 0 ≤ bias h z := Real.sqrt_nonneg _

private theorem bsquare (h : ℝ) (z : Flat d) : bias h z ^ 2 = 1 + q h z :=
  Real.sq_sqrt (positive h z).le

private theorem norm_sq (z : Flat d) : ‖z‖^2 = ∑ i, z i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem paired (z w : Flat d) :
    ∑ i, z i * w i = (‖z‖^2 + ‖w‖^2 - ‖z-w‖^2) / 2 := by
  rw [norm_sq, norm_sq, norm_sq, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply]
  ring

private def base (h : ℝ) (z : Flat d) : Point d :=
  Fin.cons ((1 - q h z) / (1 + q h z)) (fun i => h * z i / (1 + q h z))

private theorem base_dot (h : ℝ) (z w : Flat d) :
    dot (base h z) (base h w) =
      ((1-q h z)*(1-q h w) + h^2*((‖z‖^2+‖w‖^2-‖z-w‖^2)/2)) /
        ((1+q h z)*(1+q h w)) := by
  rw [← paired, mul_sum, add_div, sum_div]
  unfold dot
  rw [Fin.sum_univ_succ]
  simp only [base, Fin.cons_zero, Fin.cons_succ, div_mul_div_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem base_sphere (h : ℝ) (z : Flat d) : sphere (base h z) := by
  have hh : dot (base h z) (base h z) = 1 := by
    rw [base_dot, div_eq_iff (mul_ne_zero (positive h z).ne' (positive h z).ne'),
      sub_self, norm_zero]
    unfold q
    ring
  simpa only [dot, sphere, pow_two] using hh

private theorem base_scaled {h : ℝ} (hh : 0 < h) (z w : Flat d) :
    chord (base h z) (base h w) / h = ‖z-w‖ / (bias h z * bias h w) := by
  have hd := mul_ne_zero (positive h z).ne' (positive h w).ne'
  have hs : chord (base h z) (base h w)^2 =
      h^2 * ‖z-w‖^2 / ((1+q h z)*(1+q h w)) := by
    rw [chord_sq_dot (base_sphere h z) (base_sphere h w), base_dot,
      eq_div_iff hd, sub_mul, mul_assoc 2, div_mul_cancel₀ _ hd]
    unfold q
    ring
  apply (sq_eq_sq₀ (div_nonneg (chord_nn _ _) hh.le)
    (div_nonneg (norm_nonneg _) (mul_nonneg (bnonneg h z) (bnonneg h w)))).mp
  rw [div_pow, hs, div_pow, mul_pow, bsquare, bsquare, div_right_comm,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

private theorem base_first (h : ℝ) (x : Point d) :
    dot (base h (0 : Flat d)) x = x 0 := by
  simp [dot, Fin.sum_univ_succ, base, q]

private theorem tail_sq {x : Point d} (hx : sphere x) :
    ∑ i : Fin d, x i.succ ^ 2 = 1 - x 0 ^ 2 := by
  unfold sphere at hx
  rw [Fin.sum_univ_succ] at hx
  linarith

private theorem base_lift {h : ℝ} (hh : 0 < h) (x : Point d) (hx : sphere x)
    (hx2 : chord (base h (0 : Flat d)) x < 2) :
    ∃ z, base h z = x := by
  have hf := chord_sq_dot (base_sphere h (0 : Flat d)) hx
  rw [base_first] at hf
  have hx0 : 0 < 1 + x 0 := by nlinarith [chord_nn (base h (0 : Flat d)) x]
  let z : Flat d := WithLp.toLp 2 (fun i : Fin d => 2 * x i.succ / (h*(1+x 0)))
  have hn : ‖z‖^2 = 4 * (1-x 0^2) / (h*(1+x 0))^2 := by
    rw [norm_sq, ← tail_sq hx, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    change (2 * x i.succ / (h*(1+x 0)))^2 = _
    rw [div_pow]
    congr 1
    ring
  have hq : q h z = (1-x 0)/(1+x 0) := by
    unfold q
    rw [hn]
    field_simp
    ring
  have hden : 1 + q h z = 2/(1+x 0) := by
    rw [hq]
    field_simp
    ring
  refine ⟨z, ?_⟩
  funext i
  cases i using Fin.cases with
  | zero =>
      simp only [base, Fin.cons_zero]
      rw [div_eq_iff (positive h z).ne', hden, hq]
      field_simp
      ring
  | succ i =>
      simp only [base, Fin.cons_succ]
      rw [div_eq_iff (positive h z).ne', hden]
      change h * (2*x i.succ / (h*(1+x 0))) = _
      field_simp

private theorem base_pole {h : ℝ} (hh : 0 < h) (x : Point d) (hx : sphere x)
    (hx2 : chord (base h (0 : Flat d)) x = 2) (z : Flat d) :
    chord (base h z) x / h = 2 / (h*bias h z) := by
  have hf := chord_sq_dot (base_sphere h (0 : Flat d)) hx
  rw [base_first, hx2] at hf
  have hx0 : x 0 = -1 := by linarith
  have ht := tail_sq hx
  rw [hx0] at ht
  have hx' (i : Fin d) : x i.succ = 0 := by
    have hc : x i.succ ^ 2 ≤ ∑ j : Fin d, x j.succ ^ 2 :=
      single_le_sum (f := fun j : Fin d => x j.succ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    nlinarith
  have hs : chord (base h z) x ^ 2 = 4 / (1 + q h z) := by
    rw [chord_sq_dot (base_sphere h z) hx]
    have hd : dot (base h z) x = -((1-q h z)/(1+q h z)) := by
      simp [dot, Fin.sum_univ_succ, base, hx0, hx']
    rw [hd, eq_div_iff (positive h z).ne', sub_mul, mul_assoc 2,
      neg_mul, div_mul_cancel₀ _ (positive h z).ne']
    ring
  apply (sq_eq_sq₀ (div_nonneg (chord_nn _ _) hh.le)
    (div_nonneg (by norm_num) (mul_nonneg hh.le (bnonneg h z)))).mp
  rw [div_pow, hs, div_pow, mul_pow, bsquare, div_div]
  ring

private theorem base_continuous (d : ℕ) (h : ℝ) : Continuous (base h : Flat d → Point d) := by
  have hc : Continuous (q h : Flat d → ℝ) := by unfold q; fun_prop
  have hn : Continuous (fun z : Flat d => 1 + q h z) := continuous_const.add hc
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
      simp only [base, Fin.cons_zero]
      exact (continuous_const.sub hc).div hn (fun z => (positive h z).ne')
  | succ i =>
      simp only [base, Fin.cons_succ]
      exact (continuous_const.mul (PiLp.continuous_apply _ _ i)).div hn
        (fun z => (positive h z).ne')

private theorem sphere_norm (x : Point d) :
    sphere x ↔ ‖(WithLp.toLp 2 x : Flat (d+1))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq, one_pow]
  rfl

private def rotate (e : Flat (d+1) ≃ₗᵢ[ℝ] Flat (d+1)) (x : Point d) : Point d :=
  WithLp.ofLp (e (WithLp.toLp 2 x))

private theorem rotate_unit (e : Flat (d+1) ≃ₗᵢ[ℝ] Flat (d+1)) (x : Point d) :
    sphere (rotate e x) ↔ sphere x := by
  rw [sphere_norm, sphere_norm]
  change ‖e (WithLp.toLp 2 x)‖ = 1 ↔ _
  rw [e.norm_map]

private theorem rotate_chord (e : Flat (d+1) ≃ₗᵢ[ℝ] Flat (d+1)) (x y : Point d) :
    chord (rotate e x) (rotate e y) = chord x y := by
  rw [chord_dist, chord_dist]
  exact e.dist_map _ _

private theorem rotate_onto (e : Flat (d+1) ≃ₗᵢ[ℝ] Flat (d+1)) (x : Point d) :
    ∃ y, rotate e y = x := by
  obtain ⟨u, hu⟩ := e.surjective (WithLp.toLp 2 x)
  exact ⟨WithLp.ofLp u, congrArg WithLp.ofLp hu⟩

private theorem rotate_continuous (e : Flat (d+1) ≃ₗᵢ[ℝ] Flat (d+1)) :
    Continuous (rotate e) := by
  unfold rotate
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin (d+1) => ℝ)).comp
    (e.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)))

end ChartGeometry

open ChartGeometry Submodule in
theorem stereo_exists {d : ℕ} {h : ℝ} {o : Point d} (_hd : 2 ≤ d) (hh : 0 < h)
    (ho : sphere o) : Nonempty (Stereo d h o) := by
  let n := base h (0 : Flat d)
  let a : Flat (d+1) := WithLp.toLp 2 n
  let b : Flat (d+1) := WithLp.toLp 2 o
  let e : Flat (d+1) ≃ₗᵢ[ℝ] Flat (d+1) := reflection (ℝ ∙ (a-b))ᗮ
  have hn : sphere n := base_sphere h _
  have hab : ‖a‖ = ‖b‖ := ((sphere_norm n).mp hn).trans ((sphere_norm o).mp ho).symm
  have he : e a = b := reflection_sub hab
  have hc : rotate e n = o := congrArg WithLp.ofLp he
  refine ⟨⟨fun z => rotate e (base h z), hc, ?_, ?_, ?_, ?_,
    (rotate_continuous e).comp (base_continuous d h)⟩⟩
  · exact fun z => (rotate_unit e _).mpr (base_sphere h z)
  · intro z w
    rw [rotate_chord]
    exact base_scaled hh z w
  · intro x hx hdist
    obtain ⟨y, rfl⟩ := rotate_onto e x
    rw [← hc, rotate_chord] at hdist
    obtain ⟨z, rfl⟩ := base_lift hh y ((rotate_unit e y).mp hx) hdist
    exact ⟨z, rfl⟩
  · intro x hx hdist z
    obtain ⟨y, rfl⟩ := rotate_onto e x
    rw [← hc, rotate_chord] at hdist
    rw [rotate_chord]
    exact base_pole hh y ((rotate_unit e y).mp hx) hdist z

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ}

namespace Scene
variable {s l u : ℝ}

private theorem pull_scale {a b c : ℝ} (hs : s ≠ 0) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    b^(-s) * kernel s (a/(b*c)) = c^s * kernel s a := by
  have hb' := (Real.rpow_pos_of_pos hb (-s)).ne'
  have hc' := (Real.rpow_pos_of_pos hc s).ne'
  simp only [kernel, ite_eq_right hs, Real.div_rpow ha (mul_pos hb hc).le, Real.mul_rpow hb.le hc.le,
    Real.rpow_neg hc.le]
  split_ifs <;> field_simp

private def pole_offset (P : Scene d s l u) (i : Fin P.N) : ℝ :=
  if chord P.o (P.x i) < 2 then 0 else P.h^s * kernel s 2 / P.K

private theorem pull_power_site (P : Scene d s l u) (hs : s ≠ 0) (z : Flat d) (i : Fin P.N) :
    bias P.h z^(-s) * kernel s (chord (P.chart.act z) (P.x i) / P.h) / P.K =
      P.m i * frKernel s (z - P.z i) + P.pole_offset i := by
  by_cases hi : chord P.o (P.x i) < 2
  · have he := P.chart.scaled z (P.z i)
    rw [P.lift i hi] at he
    rw [he, pull_scale hs (norm_nonneg _) (bias_positive _ _) (bias_positive _ _)]
    simp only [m, pole_offset, frKernel, ite_eq_left hi]
    ring
  · have hp := (chord_upper P.ho (P.hb.1.1 i)).antisymm (le_of_not_gt hi)
    rw [P.chart.pole _ (P.hb.1.1 i) hp, mul_comm P.h _, pull_scale hs (by norm_num)
      (bias_positive _ _) P.hc.1]
    simp only [m, pole_offset, ite_eq_right hi, zero_mul, zero_add]

private theorem pull_power_anchor (P : Scene d s l u) (hs : s ≠ 0) (z : Flat d) :
    P.lam * (P.h ^ ((d:ℝ)-s))⁻¹ * frBack s P.h z = bias P.h z^(-s) * P.a / P.K := by
  have h : 0 < P.h := P.hc.1
  have hp := (Real.rpow_pos_of_pos h s).ne'
  rw [Real.rpow_sub h, Real.rpow_natCast]
  simp only [lam, amplitude, frBack, K, kernel, ite_eq_right hs]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [ite_eq_left hneg, ite_eq_right (not_lt.mpr hneg.le)]
    field_simp
  · rw [ite_eq_right (not_lt.mpr hpos.le), ite_eq_left hpos]
    field_simp

/-- For a nonzero power the identity also holds at the chosen lifts themselves. -/
theorem pullback_power (P : Scene d s l u) (hs : s ≠ 0) :
    ∃ c : ℝ, ∀ z : Flat d, P.W z =
      P.avg (frKernel s) z - P.lam * (P.h ^ ((d:ℝ)-s))⁻¹ * frBack s P.h z + c := by
  refine ⟨∑ i, P.pole_offset i, fun z => ?_⟩
  rw [P.pull_power_anchor hs, W, F, total, avg, ← mul_div_assoc, mul_sub, sub_div, mul_sum, sum_div]
  simp_rw [P.pull_power_site hs z]
  rw [sum_add_distrib]
  ring

private def log_offset (P : Scene d 0 l u) (i : Fin P.N) : ℝ :=
  if chord P.o (P.x i) < 2 then Real.log (bias P.h (P.z i)) else Real.log P.h - Real.log 2

private theorem pull_log_site (P : Scene d 0 l u) (z : Flat d)
    (hz : ∀ i, z ≠ P.z i) (i : Fin P.N) :
    kernel 0 (chord (P.chart.act z) (P.x i) / P.h) / P.K =
      P.m i * frKernel 0 (z - P.z i) + Real.log (bias P.h z) / P.K + P.log_offset i / P.K := by
  have hb := (bias_positive P.h z).ne'
  by_cases hi : chord P.o (P.x i) < 2
  · have he := P.chart.scaled z (P.z i)
    rw [P.lift i hi] at he
    have hc := (bias_positive P.h (P.z i)).ne'
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz i))
    rw [he]
    simp only [m, log_offset, ite_eq_left hi, frKernel, kernel, lt_self_iff_false, ite_false,
      ite_true, Real.rpow_zero, Real.log_div hn (mul_ne_zero hb hc), Real.log_mul hb hc]
    ring
  · have hp := (chord_upper P.ho (P.hb.1.1 i)).antisymm (le_of_not_gt hi)
    rw [P.chart.pole _ (P.hb.1.1 i) hp]
    simp only [m, log_offset, ite_eq_right hi, zero_mul, kernel, lt_self_iff_false, ite_false, ite_true,
      Real.log_div (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero P.hc.1.ne' hb), Real.log_mul P.hc.1.ne' hb]
    ring

private theorem pull_log_background (P : Scene d 0 l u) (z : Flat d) :
    P.lam * (P.h ^ ((d:ℝ)-0))⁻¹ * frBack 0 P.h z =
      - (P.N:ℝ) * (Real.log (bias P.h z) / P.K) := by
  have hn : 0 < (P.N:ℝ) := by exact_mod_cast (show 0 < P.N by have := P.hn; omega)
  have hh := P.hc.1
  simp only [lam, amplitude, frBack, K, kernel, lt_self_iff_false, ite_false, ite_true,
    sub_zero, Real.rpow_natCast]
  field_simp

/-- In the logarithmic case each source contributes the same chart term,
including a source at the omitted pole. -/
theorem pullback_log (P : Scene d 0 l u) :
    ∃ c : ℝ, ∀ z : Flat d, (∀ i, z ≠ P.z i) → P.W z =
      P.avg (frKernel 0) z - P.lam * (P.h ^ ((d:ℝ)-0))⁻¹ * frBack 0 P.h z + c := by
  refine ⟨((∑ i, P.log_offset i) - P.a) / P.K, fun z hz => ?_⟩
  rw [P.pull_log_background, W, F, total, avg, neg_zero, Real.rpow_zero, one_mul, sub_div, sum_div]
  simp_rw [P.pull_log_site z hz]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_div]
  ring

theorem pullback (P : Scene d s l u) :
    ∃ c : ℝ, ∀ᵐ z : Flat d, P.W z =
      P.avg (frKernel s) z - P.lam * (P.h ^ ((d:ℝ)-s))⁻¹ * frBack s P.h z + c := by
  by_cases hs : s = 0
  · subst s
    by_cases hd : d = 0
    · subst d
      refine ⟨P.W 0 - P.avg (frKernel 0) 0 + P.lam * (P.h ^ (((0:ℕ):ℝ)-0))⁻¹ * frBack 0 P.h (0 : Flat 0),
        Eventually.of_forall fun z => ?_⟩
      rw [Subsingleton.elim z (0 : Flat 0)]
      ring
    let _ : NeZero d := ⟨hd⟩
    obtain ⟨c, hc⟩ := P.pullback_log
    have ha : ∀ᵐ z : Flat d, ∀ i, z ≠ P.z i := by
      refine ae_all_iff.mpr fun i => ae_iff.mpr ?_
      simp
    exact ⟨c, ha.mono hc⟩
  · obtain ⟨c, hc⟩ := P.pullback_power hs
    exact ⟨c, Eventually.of_forall hc⟩

end Scene
end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ}

/-- The convolution with the full field is absolutely integrable.
The chart constant disappears because the response kernel has zero mass. -/
theorem Scene.field_response {s l u c b : ℝ} {χ : Window d} (P : Scene d s l u)
    (decay : Decay s χ)
    (hr : ∀ (j : ℕ) (v : Flat d),
        Integrable (fun z => χ.A s j (v-z) * frKernel s z) ∧
        frConv (χ.A s j) (frKernel s) v = c * χ.J j v ∧
        ∀ h : ℝ, 0 < h →
          Integrable (fun z => χ.A s j (v-z) * frBack s h z) ∧
          frConv (χ.A s j) (frBack s h) v =
            b * h ^ ((d:ℝ)-s) * frConv (χ.J j) (frRho s h) v)
    (j : ℕ) (v : Flat d) :
    Integrable (fun z => χ.A s j (v-z) * P.W z) ∧
    frConv (χ.A s j) P.W v = c * P.avg (χ.J j) v - b * P.lam * frConv (χ.J j) (frRho s P.h) v := by
  let Q := fun w z : Flat d => χ.A s j (w-z) * frKernel s z
  let U := fun (i : Fin P.N) (z : Flat d) => P.m i * Q (v - P.z i) (z - P.z i)
  have hu : ∀ i ∈ (univ : Finset (Fin P.N)), Integrable (U i) := by
    intro i _
    exact (((hr j (v - P.z i)).1).comp_sub_right (P.z i)).const_mul (P.m i)
  have hus := integrable_finsetSum univ hu
  have hsum : (∫ z, ∑ i, U i z) = c * P.avg (χ.J j) v := by
    rw [integral_finsetSum univ hu, Scene.avg, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change (∫ z, P.m i * Q (v - P.z i) (z - P.z i)) = _
    rw [integral_const_mul, integral_sub_right_eq_self (Q (v - P.z i)) (P.z i)]
    have hx : (∫ z, Q (v - P.z i) z) = c * χ.J j (v - P.z i) := (hr j _).2.1
    rw [hx]
    ring
  let A := fun z : Flat d => χ.A s j (v-z)
  have ha : Integrable A := (decay.intA j).comp_sub_left v
  have hzero : (∫ z, A z) = 0 := (integral_sub_left_eq_self (χ.A s j) volume v).trans (decay.massA j)
  let B := P.lam * (P.h ^ ((d:ℝ)-s))⁻¹
  let G := fun z : Flat d => A z * frBack s P.h z
  have hg : Integrable G := ((hr j v).2.2 P.h P.hc.1).1
  have hg' : (∫ z, G z) = b * P.h ^ ((d:ℝ)-s) * frConv (χ.J j) (frRho s P.h) v :=
    ((hr j v).2.2 P.h P.hc.1).2
  obtain ⟨k, hk⟩ := P.pullback
  have he : (fun z => (∑ i, U i z) - B * G z + k * A z) =ᵐ[volume]
      (fun z => χ.A s j (v-z) * P.W z) := by
    filter_upwards [hk] with z hz
    have heq : (∑ i, U i z) = A z * P.avg (frKernel s) z := by
      rw [Scene.avg, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [U, A, Q]
      rw [show v - P.z i - (z - P.z i) = v-z by abel]
      ring
    rw [heq, hz]
    dsimp only [A, B, G]
    ring
  have hd : Integrable (fun z => (∑ i, U i z) - B * G z) := hus.sub (hg.const_mul B)
  refine ⟨(hd.add (ha.const_mul k)).congr he, ?_⟩
  change (∫ z, χ.A s j (v-z) * P.W z) = _
  rw [← integral_congr_ae he, integral_add hd (ha.const_mul k),
    integral_sub hus (hg.const_mul B), hsum, integral_const_mul, integral_const_mul, hzero, hg',
    mul_zero, add_zero]
  have hp := (Real.rpow_pos_of_pos P.hc.1 ((d:ℝ)-s)).ne'
  dsimp only [B]
  field_simp

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ}

private theorem small_tail {A : Flat d → ℝ} (ha : Integrable A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ G : Flat d → ℝ, Integrable G ∧ (∫ z, G z) < δ ∧
      (∀ z, 0 ≤ G z) ∧ (∀ z, T < ‖z‖ → G z = |A z|) := by
  let H : ℕ → Flat d → ℝ := fun n => (frBall d n)ᶜ.indicator (fun z => |A z|)
  have hi (n : ℕ) : Integrable (H n) := ha.abs.indicator measurableSet_closedBall.compl
  have hn (n : ℕ) (z : Flat d) : 0 ≤ H n z := by
    simp only [H, Set.indicator]
    split <;> positivity
  have ht : Tendsto (fun n => ∫ z, H n z) atTop (𝓝 (∫ _ : Flat d, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |A z|)
      (fun n => (hi n).aestronglyMeasurable) ha.abs (fun n => Eventually.of_forall ?_)
      (Eventually.of_forall ?_)
    · intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (hn n z)]
      simp only [H, Set.indicator]
      split
      · exact le_rfl
      · exact abs_nonneg _
    · intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)] with n h
      have hz : z ∈ frBall d n := by
        simpa only [frBall, Metric.mem_closedBall, dist_zero_right] using h
      exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz) _).symm
  rw [integral_zero] at ht
  obtain ⟨n, h⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨n, Nat.cast_nonneg _, H n, hi n, h, hn n, fun z hz => ?_⟩
  apply Set.indicator_of_mem
  simpa only [frBall, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hz

private theorem local_tail_bound {A G f : Flat d → ℝ} {C M T R : ℝ}
    (hM : 0 ≤ M) (ha : ∀ w, |A w| ≤ C)
    (hg : Integrable G) (hn : ∀ w, 0 ≤ G w) (ht : ∀ w, T < ‖w‖ → G w = |A w|)
    (hf : Measurable f) (hb : ∀ z, 0 ≤ f z ∧ f z ≤ M)
    {v : Flat d} (hv : v ∈ frBall d R) :
    |frConv A f v| ≤ C * (∫ z in frBall d (R+T), f z) + M * (∫ z, G z) := by
  have hs : MeasurableSet (frBall d (R+T)) := measurableSet_closedBall
  let F := (frBall d (R+T)).indicator f
  have hF : Integrable F := by
    refine (integrable_indicator_iff hs).mpr
      (IntegrableOn.of_bound measure_closedBall_lt_top hf.aestronglyMeasurable M
        (Eventually.of_forall fun z => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
    exact (hb z).2
  have hG := hg.comp_sub_left v
  have hbound (z : Flat d) : ‖A (v-z) * f z‖ ≤ C * F z + M * G (v-z) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb z).1]
    by_cases hz : z ∈ frBall d (R+T)
    · rw [show F z = f z from Set.indicator_of_mem hz _]
      exact (mul_le_mul_of_nonneg_right (ha _) (hb z).1).trans
        (le_add_of_nonneg_right (mul_nonneg hM (hn _)))
    · rw [show F z = 0 from Set.indicator_of_notMem hz _, mul_zero, zero_add]
      have hz' : R + T < ‖z‖ := by
        simpa only [frBall, Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have hv' : ‖v‖ ≤ R := by
        simpa only [frBall, Metric.mem_closedBall, dist_zero_right] using hv
      have hw : T < ‖v-z‖ := by
        have hx : ‖z‖ ≤ ‖v‖ + ‖v-z‖ := by simpa using norm_sub_le v (v-z)
        linarith
      rw [ht _ hw, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb z).2 (abs_nonneg _)
  have hsum : Integrable (fun z => C * F z + M * G (v-z)) :=
    (hF.const_mul C).add (hG.const_mul M)
  have hx := norm_integral_le_of_norm_le (f := fun z => A (v-z) * f z) hsum
    (Eventually.of_forall hbound)
  rw [Real.norm_eq_abs, integral_add (hF.const_mul C) (hG.const_mul M),
    integral_const_mul, integral_const_mul, integral_sub_left_eq_self G volume v] at hx
  unfold F at hx
  rw [integral_indicator hs] at hx
  exact hx

theorem fr_balanced {s l u c b M : ℝ} {P : ℕ → Scene d s l u} {χ : Window d}
    (hsd : s < (d:ℝ)) (hM : 0 < M) (decay : Decay s χ)
    (ha : FrApprox P χ c b M) (hv : FrVanishing P M) : Balanced P χ c b := by
  intro j R hR ε hε
  obtain ⟨C, hC, hA⟩ := decay.boundA j
  have hsup (z : Flat d) : |χ.A s j z| ≤ C := by
    refine (hA z).trans (mul_le_of_le_one_right hC.le ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  obtain ⟨T, hT, G, hg, ht, hn, he⟩ := small_tail (decay.intA j)
    (by positivity : 0 < ε / 4 / M)
  have htail := (lt_div_iff₀' hM).mp ht
  have hsmall := (hv (R+T) (by linarith)).eventually (gt_mem_nhds (by positivity : 0 < ε / 4 / C))
  filter_upwards [ha j R hR (ε / 2) (by positivity), hsmall] with n happ hlocal
  intro v hmem
  have hf : Measurable ((P n).clip M) := by
    have hw := (P n).measurableW
    unfold Scene.clip
    fun_prop
  have hb (z : Flat d) : 0 ≤ (P n).clip M z ∧ (P n).clip M z ≤ M :=
    ⟨le_max_left _ _, max_le hM.le (min_le_left _ _)⟩
  have hmain := local_tail_bound hM.le hsup hg hn he hf hb hmem
  have hclip := (lt_div_iff₀' hC).mp hlocal
  have hnear := happ v hmem
  rw [abs_le] at hnear hmain ⊢
  constructor <;> linarith only [hnear, hmain, htail, hclip]

end PotentialRange
end

noncomputable section
open Filter Topology MeasureTheory
namespace PotentialRange
namespace CompactConvolution
variable {d : ℕ} {s R M : ℝ}

/-- The parameters range jointly over all late indices and over a fixed ball. -/
abbrev windowFilter (d : ℕ) (R : ℝ) :=
  (atTop : Filter ℕ) ×ˢ 𝓟 (frBall d R)

lemma window_norm (d : ℕ) (R : ℝ) :
    ∀ᶠ p in windowFilter d R, ‖p.2‖ ≤ R := by
  apply eventually_prod_principal_iff.mpr
  exact Eventually.of_forall fun n v hv => by
    simpa only [frBall, Metric.mem_closedBall, dist_zero_right] using hv

lemma window_limit {g : ℕ → Flat d → ℝ} {a : ℝ}
    (hg : Tendsto (fun p : ℕ × Flat d => g p.1 p.2) (windowFilter d R) (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v ∈ frBall d R, |g n v - a| ≤ ε := by
  have ht := hg.eventually (Metric.ball_mem_nhds a hε)
  apply (eventually_prod_principal_iff (p := fun p => |g p.1 p.2 - a| ≤ ε)).mp
  exact ht.mono fun p h => by rw [Real.dist_eq] at h; exact h.le

lemma rho_range (s : ℝ) (hs : s < (d:ℝ)) (h : ℝ) (v : Flat d) :
    frRho s h v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg (zero_le_one.trans (bias_one_le h v)) _,
   Real.rpow_le_one_of_one_le_of_nonpos (bias_one_le h v)
     (by linarith [show 0 ≤ (d:ℝ) by positivity])⟩

lemma rho_at {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (s R : ℝ) (w : Flat d) :
    Tendsto (fun p : ℕ × Flat d => frRho s (h p.1) (p.2-w)) (windowFilter d R) (𝓝 1) := by
  have hsmall : Tendsto (fun p : ℕ × Flat d => |h p.1|) (windowFilter d R) (𝓝 0) := by
    have ht : Tendsto Prod.fst (windowFilter d R) atTop := tendsto_fst
    simpa [Function.comp_def] using hh.abs.comp ht
  have hsq : Tendsto (fun p : ℕ × Flat d => h p.1 ^ 2 * ‖p.2-w‖ ^ 2)
      (windowFilter d R) (𝓝 0) := by
    have ht := (hsmall.pow 2).mul_const ((R+‖w‖)^2)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ht (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [window_norm d R] with p hp
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) _) (sq_nonneg _)
  have hb : Tendsto (fun p : ℕ × Flat d => bias (h p.1) (p.2-w))
      (windowFilter d R) (𝓝 1) := by
    simpa [bias] using ((hsq.div_const 4).const_add 1).sqrt
  simpa [frRho] using (hb.rpow_const (p := s-2*(d:ℝ)) (Or.inl one_ne_zero))

lemma smooth_density {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hsd : s < (d:ℝ)) {J : Flat d → ℝ} (hj : Integrable J)
    (hm : (∫ z, J z) = 1) (R : ℝ) :
    Tendsto (fun p : ℕ × Flat d => frConv J (frRho s (h p.1)) p.2)
      (windowFilter d R) (𝓝 1) := by
  let H := fun (p : ℕ × Flat d) (w : Flat d) => J w * frRho s (h p.1) (p.2-w)
  have hm' (p : ℕ × Flat d) : frConv J (frRho s (h p.1)) p.2 = ∫ w, H p w := by
    rw [← integral_sub_left_eq_self (H p) volume p.2]
    simp only [H, sub_sub_cancel, frConv]
  simp_rw [hm']
  rw [← hm]
  refine tendsto_integral_filter_of_dominated_convergence (F := H) (f := J)
    (fun w => ‖J w‖) ?_ ?_ hj.norm ?_
  · apply Eventually.of_forall
    intro p
    refine hj.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
    unfold frRho bias
    fun_prop
  · apply Eventually.of_forall
    intro p
    refine ae_of_all _ fun w => ?_
    have hb := rho_range s hsd (h p.1) (p.2-w)
    unfold H
    rw [norm_mul, Real.norm_eq_abs (frRho _ _ _), abs_of_nonneg hb.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hb.2
  · refine ae_of_all _ fun w => ?_
    simpa only [H, mul_one] using (rho_at hh s R w).const_mul (J w)

lemma weight_move (hsd : s < (d:ℝ)) (hR : 1 ≤ R) {v : Flat d} (hv : ‖v‖ ≤ R)
    (w : Flat d) : frWeight s (v-w) ≤
      (1+R)^(2*(d:ℝ)-s) * frWeight s w := by
  have ha : 0 ≤ 2*(d:ℝ)-s := by linarith [show 0 ≤ (d:ℝ) by positivity]
  have hn : 0 < 1+R := by linarith
  have htri : 1 + ‖w‖ ≤ (1+R) * (1 + ‖v-w‖) := by
    have ht := norm_sub_le v (v-w)
    rw [sub_sub_cancel] at ht
    nlinarith [norm_nonneg (v-w)]
  unfold frWeight
  rw [show -2*(d:ℝ)+s = -(2*(d:ℝ)-s) by ring,
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  have hpow := Real.rpow_le_rpow (by positivity) htri ha
  rw [Real.mul_rpow hn.le (by positivity)] at hpow
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact hpow.trans_eq (mul_comm _ _)

lemma convolution_stability {K F f : Flat d → ℝ} {v : Flat d} {A : ℝ}
    (hA : 0 < A) (hsd : s < (d:ℝ)) (hR : 1 ≤ R) (hv : ‖v‖ ≤ R)
    (hk : ∀ z, |K z| ≤ A*frWeight s z)
    (hF : Integrable fun z => K (v-z) * F z)
    (hf : Integrable fun z => K (v-z) * f z)
    (he : Integrable fun z => frWeight s z * |F z - f z|) :
    |frConv K F v - frConv K f v| ≤
      (A*(1+R)^(2*(d:ℝ)-s)) * ∫ z, frWeight s z * |F z - f z| := by
  unfold frConv
  rw [← integral_sub hF hf, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (he.const_mul _)
  refine ae_of_all _ fun z => ?_
  have h := (hk (v-z)).trans (mul_le_mul_of_nonneg_left (weight_move hsd hR hv z) hA.le)
  simp only [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg (F z - f z))).trans_eq (by ring)

end CompactConvolution

end PotentialRange
end

noncomputable section
open MeasureTheory Filter Topology
namespace PotentialRange
open CompactConvolution

private theorem int_clipped {d : ℕ} {s l u M : ℝ} {P : Scene d s l u}
    {K : Flat d → ℝ} (hM : 0 < M) (hK : Integrable K) (v : Flat d) :
    Integrable fun z => K (v-z) * P.clip M z := by
  have hi := hK.comp_sub_left v
  have hm : Measurable (P.clip M) :=
    measurable_const.max (measurable_const.min P.measurableW)
  refine (hi.norm.mul_const M).mono'
    (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  refine ae_of_all _ fun z => ?_
  have h0 : 0 ≤ P.clip M z := le_max_left _ _
  have hb : P.clip M z ≤ M := max_le hM.le (min_le_left _ _)
  rw [norm_mul, Real.norm_eq_abs (P.clip M z), abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem compact_steps {d : ℕ} {s : ℝ} (_hd : 2 ≤ d) (_hs : -2 < s)
    (hsd : s < (d:ℝ)) (χ : Window d) (decay : Decay s χ)
    (response : Response s χ) : CompactSteps s χ := by
  obtain ⟨c,b,hc,hb,hr⟩ := response
  refine ⟨c,b,hc,hb,?_⟩
  intro l u P M hM hcr hhi hi ht
  suffices h : FrApprox P χ c b M from ⟨h,fr_balanced hsd hM decay h⟩
  obtain ⟨T,hT⟩ := hhi
  let K := b*(|T|+1)
  have hK : 0 < K := by unfold K; positivity
  intro j R hR ε hε
  obtain ⟨A,hA,hpoint⟩ := decay.boundA j
  have hhalf : 0 < ε/2 := half_pos hε
  have hsmooth := smooth_density hcr.1 hsd (decay.intJ j) (decay.massJ j) R
  have h₁ := window_limit (g := fun n => frConv (χ.J j) (frRho s (P n).h))
    hsmooth (div_pos hhalf hK)
  have hcore := ht.const_mul (A*(1+R)^(2*(d:ℝ)-s))
  rw [mul_zero] at hcore
  filter_upwards [hi,hT,h₁,hcore.eventually (gt_mem_nhds hhalf)] with n hne hn hn₁ hn₂
  intro v hv
  have hvR : ‖v‖ ≤ R := by
    simpa only [frBall, Metric.mem_closedBall, dist_zero_right] using hv
  have hbnd : |b*(P n).lam| ≤ K := by
    rw [abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left
      (hn.trans (le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one))) hb.le
  have hs : |b*(P n).lam*(frConv (χ.J j) (frRho s (P n).h) v - 1)| ≤ ε/2 := by
    rw [abs_mul]
    have hh := (le_div_iff₀ hK).mp (hn₁ v hv)
    rw [mul_comm] at hh
    exact (mul_le_mul_of_nonneg_right hbnd (abs_nonneg _)).trans hh
  obtain ⟨hF,hid⟩ := (P n).field_response decay hr j v
  have hdiff := (convolution_stability hA hsd hR hvR hpoint hF
    (int_clipped (P := P n) hM (decay.intA j) v) hne).trans hn₂.le
  rw [hid] at hdiff
  rw [abs_le] at hdiff hs ⊢
  constructor <;> linarith only [hdiff.1, hdiff.2, hs.1, hs.2]

end PotentialRange
end
