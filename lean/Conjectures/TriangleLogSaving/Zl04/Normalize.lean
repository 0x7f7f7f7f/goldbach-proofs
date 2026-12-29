import Conjectures.TriangleLogSaving.Zl04.Defs

/- Uses xiao-qiu-qiu's verified Za01 basis, symmetry and vanishing results
   together with the uniform derivative bound. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone

private lemma basis_iter {m : ℕ} (i : Fin (m+1)) (j : ℕ) :
    iteratedDeriv j (basis m i) = iteratedDeriv (j + 2*i.val) phi := by
  simp only [basis, iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private lemma basis_smooth_all {m : ℕ} (i : Fin (m+1)) (j : ℕ) :
    ContDiff ℝ j (basis m i) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro k _
    rw [basis_iter]
    exact ContDiff.continuous_iteratedDeriv' _ (phi_smooth _)
  · intro k _
    rw [basis_iter]
    exact ContDiff.differentiable_iteratedDeriv' _ (phi_smooth _)

private lemma synthesis_reg {m : ℕ} (c : Fin (m+1) → ℝ) : reg (synthesis c) := by
  let g (i : Fin (m+1)) (x : ℝ) := c i * basis m i x
  have hs (i : Fin (m+1)) (j : ℕ) : ContDiff ℝ j (g i) :=
    contDiff_const.mul (basis_smooth_all i j)
  constructor
  · intro j
    exact ContDiff.sum (f := g) (s := Finset.univ) (fun i _ => hs i j)
  intro j
  obtain ⟨C, hC, h⟩ := uniform
  let D (i : Fin (m+1)) := |c i| * (C * 24^(j+2*i.val) * (j+2*i.val).factorial)
  have hD : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => by unfold D; positivity
  refine ⟨(∑ i, D i) + 1, by positivity, fun x => ?_⟩
  change |iteratedDeriv j (fun y => ∑ i, g i y) x| ≤ _
  rw [iteratedDeriv_fun_sum (f := g) (fun i _ => (hs i j).contDiffAt)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show g i = fun y => c i * basis m i y from rfl, iteratedDeriv_const_mul_field,
    abs_mul, basis_iter]
  unfold D
  rw [mul_assoc |c i|]
  exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

private lemma synth_integrals {m : ℕ} (c : Fin (m+1) → ℝ) :
    Integrable (synthesis c) ∧ Integrable (fun x => Real.cosh (x/2) * synthesis c x) := by
  obtain ⟨C,hC,h⟩ := (synthesis_reg c).2 0
  rw [iteratedDeriv_zero] at h
  have hi := (weighted hC.le (synthesis_cont c) h 0 0).1
  simp only [w, sub_zero, add_zero] at hi
  refine ⟨hi.abs.mono' (synthesis_cont c).aestronglyMeasurable ?_, hi⟩
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_cosh _)

private lemma scaled_prob {m : ℕ} (c : Fin (m+1) → ℝ) (hp : ∀ x, 0 ≤ synthesis c x)
    (hx : ∃ x, synthesis c x ≠ 0) :
    ∃ d : Fin (m+1) → ℝ, full (synthesis d) ∧
      cost (synthesis d) = (∫ x, synthesis c x)⁻¹ * cost (synthesis c) ∧
      0 < ∫ x, synthesis c x := by
  obtain ⟨x,hx⟩ := hx
  have hm := integral_pos_of_integrable_nonneg_ne_zero (synthesis_cont c)
    (synth_integrals c).1 hp hx
  let a := (∫ x, synthesis c x)⁻¹
  let d := fun i => a * c i
  have ha : 0 < a := inv_pos.mpr hm
  have hd : synthesis d = fun x => a * synthesis c x := by
    funext y
    simp [synthesis, d, Finset.mul_sum, mul_assoc]
  have hv := vanish_of_span (f := synthesis d) d (fun _ => rfl)
  refine ⟨d, ⟨synthesis_reg d, hv.2.1, ?_, hv.2.2.1⟩, ?_, hm⟩
  · refine ⟨fun y => ?_, (synth_integrals d).1, ?_⟩
    · rw [hd]
      exact mul_nonneg ha.le (hp y)
    · rw [hd, integral_const_mul]
      exact inv_mul_cancel₀ hm.ne'
  · unfold cost
    rw [hd]
    simp_rw [mul_left_comm (Real.cosh _ ) a]
    exact integral_const_mul _ _

theorem normalize (m : ℕ) (c : Fin (m+1) → ℝ) (b : ℝ)
    (hp : ∀ x, 0 ≤ synthesis c x) (hn : (∫ x, w b x * synthesis c x) < 0) :
    ∃ d : Fin (m+1) → ℝ, full (synthesis d) ∧ cost (synthesis d) < b := by
  have hx : ∃ x, synthesis c x ≠ 0 := by
    by_contra! h
    simp [h] at hn
  obtain ⟨d, hd, hcost, hm⟩ := scaled_prob c hp hx
  refine ⟨d, hd, ?_⟩
  obtain ⟨hi, hw⟩ := synth_integrals c
  simp only [w, sub_mul] at hn
  rw [integral_sub hw (hi.const_mul b), integral_const_mul] at hn
  rw [hcost, inv_mul_lt_iff₀ hm, mul_comm _ b]
  exact sub_neg.mp hn

theorem exists_full : ∃ f : ℝ → ℝ, full f := by
  let c : Fin (0+1) → ℝ := fun _ => 1
  have he : synthesis c = phi := by
    funext x
    simp [synthesis, c, basis]
  obtain ⟨d, hd, _⟩ := scaled_prob c
    (fun x => by rw [he]; exact (ppos x).le) ⟨0, by rw [he]; exact (ppos 0).ne'⟩
  exact ⟨synthesis d, hd⟩

end PhiCone
