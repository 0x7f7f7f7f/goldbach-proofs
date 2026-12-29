import Conjectures.TriangleLogSaving.Zk03.Defs

noncomputable section
open MeasureTheory ZE Filter
open scoped Real Topology
namespace QuartZ

theorem dual : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 4 ≤ L ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℝ, 1 - 4*y/((L:ℝ)-1)^2 ≤ Real.cos (π / (L:ℝ)) + δ → π^2/8 - ε ≤ y := by
  intro ε hε
  let g : ℝ → ℝ := fun t => π^2/8 * (1-t)^2 * Real.sinc (π/2*t)^2
  have hg : Continuous g := by
    unfold g
    exact (continuous_const.mul ((continuous_const.sub continuous_id').pow 2)).mul
      ((Real.continuous_sinc.comp (continuous_const.mul continuous_id')).pow 2)
  have ht : Tendsto (fun L : ℕ => g (1 / (L : ℝ))) atTop (𝓝 (π^2/8)) := by
    have hz : g 0 = π^2/8 := by simp [g, Real.sinc_zero]
    rw [← hz]
    exact (hg.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨L, hL, h⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    (ht.eventually (lt_mem_nhds (sub_lt_self _ hε)))).exists
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have hd : 0 < ((L : ℝ)-1)^2 := sq_pos_of_pos (by linarith)
  have he : g (1 / (L : ℝ)) = (1 - Real.cos (π / L)) * ((L : ℝ)-1)^2 / 4 := by
    unfold g
    rw [Real.sinc_of_ne_zero (by positivity),
      show π / (L : ℝ) = 2 * (π/2 * (1/L)) by ring, Real.cos_two_mul_eq_one_sub]
    field_simp
    ring
  change π^2/8 - ε < g (1 / (L : ℝ)) at h
  rw [he] at h
  refine ⟨L, hL, 1 - Real.cos (π / L) - 4*(π^2/8 - ε)/((L : ℝ)-1)^2, ?_, ?_⟩
  · apply sub_pos.mpr
    rw [div_lt_iff₀ hd]
    linarith
  · intro y hy
    have hdiv : 4*(π^2/8 - ε)/((L : ℝ)-1)^2 ≤ 4*y/((L : ℝ)-1)^2 := by linarith
    linarith [(div_le_div_iff_of_pos_right hd).mp hdiv]


end QuartZ
