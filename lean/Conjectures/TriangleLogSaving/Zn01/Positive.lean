import Conjectures.TriangleLogSaving.Zn01.Defs

open MeasureTheory Filter ZE QuartZ Finset
open scoped Real
namespace LogGrid

private theorem chord {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    x * Real.sin y ≤ y * Real.sin x := by
  rcases (hx.trans hxy).eq_or_lt with h|h
  · have : x = 0 := by linarith
    simp [← h, this]
  have hh := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, Real.pi_pos.le⟩
    ⟨h.le, hy⟩ (sub_nonneg.2 ((div_le_one h).2 hxy)) (div_nonneg hx h.le)
    (sub_add_cancel 1 (x / y))
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ h.ne'] at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ h, mul_comm (Real.sin x)] at hh
  exact hh

private theorem sec {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) (ha : 0 ≤ a) (ha' : a ≤ π) :
    (x-a)*a*Real.sin x ≤ (Real.cos a - Real.cos x)*x := by
  have hs := Real.sin_nonneg_of_mem_Icc (show x ∈ Set.Icc 0 π from ⟨hx,hx'⟩)
  rcases lt_trichotomy x a with h|rfl|h
  · obtain ⟨t, ⟨ht, ht'⟩, he⟩ := exists_hasDerivAt_eq_slope Real.cos
      (fun t => -Real.sin t) h Real.continuous_cos.continuousOn
      (fun t _ => Real.hasDerivAt_cos t)
    rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
    have H := (chord hx ht.le (ht'.le.trans ha')).trans (mul_le_mul_of_nonneg_right ht'.le hs)
    linarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h.le)]
  · simp
  · obtain ⟨t, ⟨ht, ht'⟩, he⟩ := exists_hasDerivAt_eq_slope Real.cos
      (fun t => -Real.sin t) h Real.continuous_cos.continuousOn
      (fun t _ => Real.hasDerivAt_cos t)
    rw [← neg_sub (Real.cos x), ← (eq_div_iff (sub_pos.mpr h).ne').mp he]
    have H := (mul_le_mul_of_nonneg_right ht.le hs).trans (chord (ha.trans ht.le) ht'.le hx')
    linarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h.le)]

private theorem halfComp {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    y^2 * (1-A x) * A y ≤ x^2 * (1-A y) * A x := by
  have hy0 := hx.trans hxy
  have cx := Real.cos_nonneg_of_mem_Icc (show x/2 ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith, by linarith⟩)
  have cy := Real.cos_nonneg_of_mem_Icc (show y/2 ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith, by linarith⟩)
  have sx := Real.sin_nonneg_of_mem_Icc (show x/2 ∈ Set.Icc 0 π from
    ⟨by linarith, by linarith⟩)
  have sy := Real.sin_nonneg_of_mem_Icc (show y/2 ∈ Set.Icc 0 π from
    ⟨by linarith, by linarith⟩)
  have ht := chord (x := y/2-x/2) (y := y/2) (by linarith) (by linarith) (by linarith)
  rw [Real.sin_sub] at ht
  have hh : y * Real.sin (x/2) * Real.cos (y/2) ≤ x * Real.sin (y/2) * Real.cos (x/2) := by
    linarith only [ht, mul_le_mul_of_nonneg_left (Real.cos_le_one (x/2))
      (mul_nonneg (sub_nonneg.mpr hxy) sy)]
  have hs (z : ℝ) : A z = Real.cos (z/2)^2 := by
    unfold A
    have he := Real.cos_two_mul (z/2)
    rw [show 2 * (z / 2) = z by ring] at he
    linarith only [he]
  have ht' (z : ℝ) : 1 - A z = Real.sin (z/2)^2 := by
    rw [hs]
    linarith [Real.sin_sq_add_cos_sq (z/2)]
  rw [ht', ht', hs, hs]
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hh 2

private theorem quadHalf {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π/2) :
    y * (π-y) ≤ π * Real.sin y := by
  have h : y * π ≤ 6 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_le_mul_of_nonneg_right hy' Real.pi_pos.le]
  linarith only [mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hy) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h (sq_nonneg y)]

private theorem quad {y : ℝ} (hy : 0 ≤ y) : y * (π-y) ≤ π * Real.sin y := by
  rcases le_total y (π/2) with h|h
  · exact quadHalf hy h
  rcases le_total y π with h'|h'
  · have ht := quadHalf (sub_nonneg.mpr h') (by linarith)
    rw [Real.sin_pi_sub] at ht
    linarith only [ht]
  · have ht := Real.sin_le (sub_nonneg.mpr h')
    have he := Real.sin_add_pi (y-π)
    rw [sub_add_cancel] at he
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le, sq_nonneg (y-π)]

private theorem core {x a l : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π)
    (ha : 0 < a) (ha' : a < π) (hl : 0 < l) (he : a*l = π) :
    0 ≤ (Real.cos a - Real.cos x) * x^2 * l + a^2 * Real.sin x * Real.sin (l*x) := by
  have hq := quad (mul_nonneg hl.le hx)
  rw [← he] at hq
  have hs := Real.sin_nonneg_of_mem_Icc (show x ∈ Set.Icc 0 π from ⟨hx,hx'⟩)
  apply nonneg_of_mul_nonneg_right _ hl
  linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg ha.le hs),
    mul_le_mul_of_nonneg_right (sec hx hx' ha.le ha'.le) (show 0 ≤ x*l^2 by positivity)]

private theorem weigh {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π)
    (ha : 0 ≤ a) (ha' : a ≤ π) :
    (Real.cos a - Real.cos x) * (x^2 * (1-A a) * A x) ≤
    (Real.cos a - Real.cos x) * (a^2 * (1-A x) * A a) := by
  rcases le_total x a with h|h
  · exact mul_le_mul_of_nonpos_left (halfComp hx h ha')
      (sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hx ha' h))
  · exact mul_le_mul_of_nonneg_left (halfComp ha h hx')
      (sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi ha hx' h))

private theorem onInterval (L : ℕ) (hL : 100 ≤ L) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π) :
    0 ≤ U L x * (1-(A x)^2) + 2*A x*V L x*Real.sin (L*x) := by
  have hl : 100 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl' : 0 < (L:ℝ) := by linarith
  have ha : 0 < angle L := div_pos Real.pi_pos hl'
  have he : angle L * L = π := div_mul_cancel₀ _ hl'.ne'
  have ha' : angle L < π := by nlinarith
  have hb : 0 < A (angle L) := by
    have hc := Real.cos_pos_of_mem_Ioo (show angle L / 2 ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith, by linarith⟩)
    have hh := Real.cos_two_mul (angle L/2)
    rw [show 2 * (angle L / 2) = angle L by ring] at hh
    unfold A
    nlinarith
  have hx0 : 0 ≤ A x := by unfold A; linarith [Real.neg_one_le_cos x]
  have hb' : 0 ≤ 1 - A (angle L) := by unfold A; linarith [Real.cos_le_one (angle L)]
  have h : 0 ≤ U L x * (1-A x) * (A (angle L)*L) +
      A x * (1-A (angle L)) * Real.sin x * Real.sin (L*x) := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos ha)
    unfold U
    linarith only [mul_nonneg (core hx hx' ha ha' hl' he) (mul_nonneg hb' hx0),
      mul_le_mul_of_nonneg_right (weigh hx hx' ha.le ha'.le) hl'.le]
  unfold V gain
  convert mul_nonneg (show 0 ≤ 1 + A x by positivity)
    (div_nonneg h (mul_nonneg hb.le hl'.le)) using 1
  field_simp
  ring

theorem positive (L : ℕ) (hL : 100 ≤ L) (x : ℝ) :
    0 ≤ U L x * (1-(A x)^2) + 2*A x*V L x*Real.sin (L*x) := by
  obtain ⟨n, ⟨hl,hr⟩, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos x (-π)
  rw [zsmul_eq_mul] at hl hr
  let y := x - (n:ℝ)*(2*π)
  have hy : y ≤ π := by dsimp [y]; linarith
  have h0 : -π ≤ y := hl
  have hm : Real.sin (L*y) = Real.sin (L*x) := by
    have he : (L:ℝ)*y = L*x - ((L*n:ℤ):ℝ)*(2*π) := by
      dsimp [y]
      push_cast
      ring
    rw [he, Real.sin_sub_int_mul_two_pi]
  have hc : Real.cos y = Real.cos x := Real.cos_sub_int_mul_two_pi x n
  have hs : Real.sin y = Real.sin x := Real.sin_sub_int_mul_two_pi x n
  rcases le_total 0 y with h|h
  · have ht := onInterval L hL y h hy
    unfold U V A at ht ⊢
    rwa [hc,hs,hm] at ht
  · have ht := onInterval L hL (-y) (by linarith) (by linarith)
    unfold U V A at ht ⊢
    rw [Real.cos_neg, Real.sin_neg, mul_neg (L:ℝ) y, Real.sin_neg, hc, hs, hm] at ht
    linarith only [ht]

end LogGrid
