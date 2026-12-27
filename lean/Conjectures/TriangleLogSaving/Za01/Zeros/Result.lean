import Conjectures.TriangleLogSaving.Za01.Zeros.Division

open Filter
open scoped Topology ENat

namespace ZetaWindow

theorem xi_diff : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1).div_const 2

theorem xi_zero : xi 0 ≠ 0 := by
  norm_num [xi]

theorem xi_sym (s : ℂ) : xi (1 - s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]
  ring

private noncomputable def xiFactor (s : ℂ) : ℂ :=
  s * (s - 1) * Complex.Gammaℝ s / 2

private theorem xiFactor_ne {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xiFactor s ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos hs)
    (sub_ne_zero.mpr hs1)) (Complex.Gammaℝ_ne_zero_of_re_pos hs)) two_ne_zero

private theorem xi_factorization {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = riemannZeta s * xiFactor s := by
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hsub := sub_ne_zero.mpr hs1.symm
  rw [xi, xiFactor, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  field_simp
  ring

theorem xi_ne {s : ℂ} (h : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]
    norm_num [xi]
  have hs : 0 < s.re := zero_lt_one.trans_le h
  rw [xi_factorization hs hs1]
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re h) (xiFactor_ne hs hs1)

private theorem zero_of_xi_eq_zero {s : ℂ} (hs : xi s = 0) : zero s := by
  have hleft : 0 < s.re := by
    by_contra! h
    have hr : 1 ≤ (1 - s).re := by simpa using h
    exact xi_ne hr ((xi_sym s).trans hs)
  have hright : s.re < 1 := lt_of_not_ge fun h ↦ xi_ne h hs
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re hright.ne
  rw [xi_factorization hleft hs1] at hs
  exact ⟨hleft, hright, (mul_eq_zero.mp hs).resolve_right (xiFactor_ne hleft hs1)⟩

private theorem xi_order_finite (s : ℂ) : analyticOrderAt xi s ≠ ⊤ := by
  intro htop
  have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s xi_diff.analyticAt).mp htop
  exact xi_zero (congrFun he 0)

/- The archimedean factor is an analytic unit throughout the open strip.
Finiteness for zeta follows from finiteness for xi, including at multiple zeros. -/
private theorem xi_order_at_zero {s : ℂ} (hs : zero s) :
    0 < analyticOrderNatAt riemannZeta s ∧
      (analyticOrderNatAt riemannZeta s : ℕ∞) = analyticOrderAt xi s := by
  obtain ⟨hl, hr, hz⟩ := hs
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re hr.ne
  have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hG : AnalyticAt ℂ Complex.Gammaℝ s := by
    simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv.analyticAt s).fun_inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hl))
  have hu : AnalyticAt ℂ xiFactor s := by
    unfold xiFactor
    fun_prop
  have he : xi =ᶠ[𝓝 s] riemannZeta * xiFactor := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hl),
      eventually_ne_nhds hs1] with z h0 h1
    exact xi_factorization h0 h1
  have ho : analyticOrderAt xi s = analyticOrderAt riemannZeta s := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hu,
      hu.analyticOrderAt_eq_zero.mpr (xiFactor_ne hl hs1), add_zero]
  have hfin : analyticOrderAt riemannZeta s ≠ ⊤ := ho ▸ xi_order_finite s
  refine ⟨Nat.pos_of_ne_zero ?_, (Nat.cast_analyticOrderNatAt hfin).trans ho.symm⟩
  intro hn
  apply ha.analyticOrderAt_ne_zero.mpr hz
  rw [← Nat.cast_analyticOrderNatAt hfin, hn, Nat.cast_zero]

theorem vanish_iff {f : ℝ → ℝ} (hd : Differentiable ℂ (trans f))
    (hj : ∀ s j, iteratedDeriv j (trans f) s = J f s j) :
    vanish f ↔ ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ s, trans f s = Q s * xi s := by
  rw [entire_quotient_iff_order hd xi_diff xi_order_finite]
  constructor
  · intro hv s
    by_cases h : xi s = 0
    · have hs := zero_of_xi_eq_zero h
      rw [← (xi_order_at_zero hs).2,
        natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hd.analyticAt s)]
      intro j hjlt
      rw [hj, (hv s hs).2 j hjlt]
    · rw [(xi_diff.analyticAt s).analyticOrderAt_eq_zero.mpr h]
      exact bot_le
  · intro h s hs
    obtain ⟨hpos, ho⟩ := xi_order_at_zero hs
    have hle := h s
    rw [← ho, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hd.analyticAt s)] at hle
    refine ⟨hpos, fun j hjlt ↦ ?_⟩
    rw [← hj, hle j hjlt]

end ZetaWindow
