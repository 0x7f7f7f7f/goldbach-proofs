import Conjectures.TriangleLogSaving.Zj01.Base

open MeasureTheory Filter
noncomputable section
namespace ZJ

private theorem strip_int {Z : ℝ → ℂ} (hZ : Measurable Z) (u s : ℝ) :
    IntegrableOn (fun x => if |(Z x).re-u| ≤ s then (1:ℝ) else 0) I₀ := by
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) I₀ := by
    unfold I₀
    exact integrableOn_const measure_Icc_lt_top.ne
  rw [show (fun x => if |(Z x).re-u| ≤ s then (1:ℝ) else 0) =
      {x | |(Z x).re-u| ≤ s}.indicator (fun _ => (1:ℝ)) by
      funext x; simp [Set.indicator]]
  exact h.indicator
    (show MeasurableSet {x | |(Z x).re-u| ≤ s} from
      measurableSet_le ((Complex.measurable_re.comp hZ).sub_const u).abs measurable_const)

theorem avoid {Z : ℝ → ℂ} {M : ℝ} (hZ : Measurable Z) (hM : 0 < M) (hs : small Z M)
    (a : ℂ) : ∀ᵐ x ∂(volume.restrict I₀), (Z x + a).re ≠ 0 := by
  let f := fun x => if |(Z x).re - -a.re| ≤ 0 then (1:ℝ) else 0
  have hf : 0 ≤ f := by
    intro x
    simp [f]
    split <;> norm_num
  have hz : ∫ x in I₀, f x = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add ?_) (integral_nonneg hf)
    intro ε hε
    have he : 0 < ε / M := by positivity
    rw [zero_add]
    apply le_trans _ ((hs (-a.re) _ he).trans (le_of_eq (mul_div_cancel₀ ε hM.ne')))
    apply integral_mono (strip_int hZ (-a.re) 0) (strip_int hZ _ _)
    intro x
    dsimp only
    split_ifs with h h' <;> norm_num
    exact False.elim (h' (h.trans he.le))
  have ha := (integral_eq_zero_iff_of_nonneg hf (strip_int hZ (-a.re) 0)).mp hz
  filter_upwards [ha] with x hx
  intro he
  rw [Complex.add_re] at he
  simp [f,he] at hx

theorem meas {Z : ℝ → ℂ} (hZ : Measurable Z) (a b : ℂ) :
    Measurable (fun x => D a b (Z x)) := by
  unfold D L
  fun_prop

end ZJ
