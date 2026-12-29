import Conjectures.TriangleLogSaving.Zk01.Defs

noncomputable section
open MeasureTheory ZE Filter Topology
open scoped Real
namespace SharpZ

theorem primal : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ 2*b < 1 ∧
    ∀ M H : ℝ, 0 < M → 0 < H → ∀ᶠ T : ℝ in atTop, ∀ m y : ℝ,
    (1 - π^2/(4*(b*T)^2))*(M/(b*T)) ≤ m →
    0 < m ∧ (y*m ≤ π^2/(32*(b*T)^2)*(M/(b*T)) + H/T^4 → T^2*y ≤ π^2/8 + ε) := by
  intro ε hε
  let C := π^2/8 + ε
  have hC : 0 < C := by unfold C; positivity
  have hc : ContinuousAt (fun b : ℝ => π^2/(32*b^2)) (1/2) := by
    fun_prop (disch := norm_num)
  have he : π^2/(32*(1/2:ℝ)^2) < C := by unfold C; linarith
  have hlim : Tendsto (fun b : ℝ => π^2/(32*b^2)) (𝓝[<] (1/2))
      (𝓝 (π^2/(32*(1/2:ℝ)^2))) := hc.continuousWithinAt
  obtain ⟨b, hb, hb', hbC⟩ := ((show ∀ᶠ b : ℝ in 𝓝[<] (1/2), 0 < b from
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num))).and
    ((show ∀ᶠ b : ℝ in 𝓝[<] (1/2), b < 1/2 from self_mem_nhdsWithin).and (hlim.eventually (gt_mem_nhds he)))).exists
  change b < 1/2 at hb'
  change π^2/(32*b^2) < C at hbC
  refine ⟨b, hb, by linarith, ?_⟩
  intro M H hM _hH
  let D := fun T : ℝ => 1 - (π^2/(4*b^2)) * (T⁻¹)^2
  let U := fun T : ℝ => π^2/(32*b^2) + (H*b/M)*T⁻¹
  have hi : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto D atTop (𝓝 1) := by
    simpa [D] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((hi.pow 2).const_mul (π^2/(4*b^2)))
  have hu : Tendsto U atTop (𝓝 (π^2/(32*b^2))) := by
    simpa [U] using (hi.const_mul (H*b/M)).const_add (π^2/(32*b^2))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hd.eventually (lt_mem_nhds zero_lt_one),
    hu.eventually_lt (hd.const_mul C) (by simpa using hbC)]
    with T hT hdT huT
  intro m y hm
  have hd' : D T = 1 - π^2/(4*(b*T)^2) := by
    unfold D
    field_simp
  rw [← hd'] at hm
  have hm' : 0 < m := lt_of_lt_of_le (mul_pos hdT (by positivity)) hm
  refine ⟨hm', fun hy => (mul_le_mul_iff_left₀ hm').mp ?_⟩
  calc
    T^2 * y * m = T^2 * (y*m) := mul_assoc _ _ _
    _ ≤ T^2 * (π^2/(32*(b*T)^2)*(M/(b*T)) + H/T^4) :=
      mul_le_mul_of_nonneg_left hy (sq_nonneg T)
    _ = U T * (M/(b*T)) := by unfold U; field_simp
    _ ≤ C * D T * (M/(b*T)) := mul_le_mul_of_nonneg_right huT.le (by positivity)
    _ = C * (D T * (M/(b*T))) := mul_assoc _ _ _
    _ ≤ C * m := mul_le_mul_of_nonneg_left hm hC.le

end SharpZ
