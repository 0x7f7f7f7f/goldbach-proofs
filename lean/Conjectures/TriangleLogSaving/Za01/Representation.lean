import Conjectures.TriangleLogSaving.Za01.Basis.Result
import Conjectures.TriangleLogSaving.Za01.Comparison.Result
import Conjectures.TriangleLogSaving.Za01.Division.Result
import Conjectures.TriangleLogSaving.Za01.Polynomial.Result
import Conjectures.TriangleLogSaving.Za01.Sector.Result

/- The centered quotient is an even real polynomial of the required degree. -/
noncomputable section
open Filter Topology
namespace ZetaWindow

private theorem quotient_sym {Q : ℂ → ℂ} {f : ℝ → ℝ}
    (hs : sym f) (hd : Differentiable ℂ Q) (hq : ∀ s, trans f s = Q s * xi s) :
    ∀ s, Q (1-s) = Q s := by
  have hd' : Differentiable ℂ (fun s => Q (1-s)) := hd.comp
    (differentiable_const _ |>.sub differentiable_id)
  have h : (fun s => Q (1-s)) = Q := by
    apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd').eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd) (z₀ := (2 : ℂ))
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hsr
    apply mul_right_cancel₀ (xi_ne hsr.le)
    simpa only [hq, xi_sym] using trans_sym hs s
  exact fun s => congrFun h s

private theorem quotient_real {Q : ℂ → ℂ} {f : ℝ → ℝ}
    (hq : ∀ s, trans f s = Q s * xi s) (x : ℝ) (hx : 1 ≤ x) :
    star (Q (1/2 + x)) = Q (1/2 + x) := by
  set s := (1/2:ℂ) + x
  have hs : 1 ≤ s.re := by
    norm_num [s]
    linarith
  have hr (g : ℝ → ℝ) : star (trans g s) = trans g s := by
    rw [← trans_conj]
    simp [s]
  have hxi : star (xi s) = xi s := by rw [← phi_transform, hr]
  apply mul_right_cancel₀ (xi_ne hs)
  have h := hr f
  rwa [hq, star_mul, hxi, mul_comm (xi s)] at h

theorem quotient_expansion {m : ℕ} {f : ℝ → ℝ} {Q : ℂ → ℂ}
    (hc : Continuous f) (hs : sym f) (hb : env m f)
    (hd : Differentiable ℂ Q) (hq : ∀ s, trans f s = Q s * xi s) :
    ∃ c : Fin (m+1) → ℝ, ∀ s : ℂ, Q s = ∑ i, (c i : ℂ) * (s-1/2)^(2*i.val) := by
  have hxi : growth xi := by
    rw [← phi_transform]
    exact trans_growth phi_cont phi_env
  have hQ := growth_quotient (trans_diff hc hb) xi_diff hd hq xi_zero (trans_growth hc hb) hxi
  have hsym := quotient_sym hs hd hq
  have hnear := quotient_bound phi_sym phi_lower phi_cont phi_env phi_transform hc hb hq
  have hpoly := Sector.polynomial_bound hd hsym hQ hnear
  let P (z : ℂ) := Q (1/2+z)
  have hp : Differentiable ℂ P := hd.comp (differentiable_const _ |>.add differentiable_id)
  have he : ∀ z, P (-z) = P z := by
    intro z
    unfold P
    rw [show (1/2:ℂ) + -z = 1-(1/2+z) by ring, hsym]
  obtain ⟨c, h⟩ := even_expansion (m := m) hp he (quotient_real hq) hpoly
  refine ⟨c, fun s => ?_⟩
  simpa only [P, add_sub_cancel] using h (s-1/2)

theorem span_of_vanish {m : ℕ} {f : ℝ → ℝ}
    (hc : Continuous f) (hs : sym f) (hv : vanish f) (hb : env m f) :
    ∃ c : Fin (m+1) → ℝ, ∀ x, f x = ∑ i, c i * basis m i x := by
  obtain ⟨Q, hd, hq⟩ := (vanish_iff (trans_diff hc hb) (trans_deriv hc hb)).mp hv
  obtain ⟨c, h⟩ := quotient_expansion hc hs hb hd hq
  obtain ⟨hc', _, hb', ht⟩ := synthesis_data c
  have hfg : trans f = trans (synthesis c) := by
    funext s
    rw [hq, h, ht]
  exact ⟨c, fun x => congrFun (trans_injective hc hc' hb hb' hfg) x⟩

theorem vanish_of_span {m : ℕ} {f : ℝ → ℝ}
    (c : Fin (m+1) → ℝ) (h : ∀ x, f x = ∑ i, c i * basis m i x) :
    Continuous f ∧ sym f ∧ vanish f ∧ env m f := by
  have hf : f = synthesis c := funext h
  rw [hf]
  obtain ⟨hc, hs, hb, ht⟩ := synthesis_data c
  refine ⟨hc, hs, (vanish_iff (trans_diff hc hb) (trans_deriv hc hb)).mpr ?_, hb⟩
  exact ⟨fun s => ∑ i, (c i : ℂ) * (s-1/2)^(2*i.val), by fun_prop, ht⟩

theorem independent (m : ℕ) : LinearIndependent ℝ (basis m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : synthesis c = 0 := by
    funext x
    simpa only [synthesis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun hc x
  apply even_independent
  intro x hx
  let s : ℂ := 1/2 + x
  have hs : 1 ≤ s.re := by
    norm_num [s]
    linarith
  have ht := (synthesis_transform c s).symm
  rw [h0, show trans 0 s = 0 by simp [trans]] at ht
  have h := (mul_eq_zero.mp ht).resolve_right (xi_ne hs)
  simpa only [s, add_sub_cancel_left] using h

end ZetaWindow
