import Conjectures.TriangleLogSaving.Zn01.Grid

/- The cosine transform and moment conventions are from ZK03 by allezgavin. -/
noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real Topology
namespace LogGrid
private lemma cos_budgetU (n : ℝ) (hn : 0 < n) :
    π^2/(2*n^2) - 12/n^4 ≤ 1-Real.cos (π/n) := by
  let u := π / (2*n)
  have hu : 0 ≤ u := by unfold u; positivity
  have hsin : u^2-u^4/3 ≤ Real.sin u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (Real.sin_ge_sub_cube hu) hu,
      sq_nonneg (Real.sin u - u)]
  have hp : π^4 ≤ 256 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 4
    norm_num at h
    exact h
  rw [show π/n = 2*u by unfold u; ring, Real.cos_two_mul_eq_one_sub]
  refine le_trans (b := 2*(u^2-u^4/3)) ?_ (by linarith)
  unfold u
  field_simp
  linarith

private theorem squeeze (n y : ℝ) (hn : 100 ≤ n)
    (h : 1-4*y/(n-4)^2 ≤ Real.cos (π/n) + 1/n^3) :
    π^2/8 - 40/n ≤ y := by
  have hp : 0 < n := by linarith
  have hc : 12/n^4 + 1/n^3 ≤ 2/n^3 := by field_simp; linarith
  have h₁ : π^2/(2*n^2)-2/n^3 ≤ 4*y/(n-4)^2 := by
    linarith only [h, hc, cos_budgetU n hp]
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < n-4))] at h₁
  have hπ : π^2 ≤ 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
  have hh : 4 * (π^2 / 8 - 40 / n) ≤ (π^2/(2*n^2)-2/n^3)*(n-4)^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hπ (sq_nonneg n),sq_nonneg n,
      mul_nonneg (sq_nonneg π) hp.le,hn]
  linarith only [h₁,hh]

theorem lower (T : ℝ) (hT : 100 ≤ T) (hl : 10^52 ≤ Real.log T)
    (h : 200000 * Real.log T ≤ T) :
    ∀ y ∈ levels T, π^2/8-100000*Real.log T/T ≤ y := by
  let L := ⌊T/Real.log T⌋₊
  have hp : 0 < T := by linarith
  have ht : 0 < Real.log T := by linarith
  have hr : T < ((L:ℝ)+1)*Real.log T := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hb : (L:ℝ)*Real.log T ≤ T := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hlen : 100 ≤ (L:ℝ) := by nlinarith only [hr,h,ht]
  have hL : 100 ≤ L := by exact_mod_cast hlen
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.exp_le_exp,Real.exp_log (by linarith : 0 < (L:ℝ))]
    linarith [Real.exp_one_lt_d9]
  have he : 40/(L:ℝ) ≤ 100000*Real.log T/T := by
    rw [div_le_div_iff₀ (by linarith) hp]
    linarith [mul_le_mul_of_nonneg_right hlen ht.le]
  rintro y ⟨f,hf,rfl⟩
  exact (sub_le_sub_left he (π^2/8)).trans (squeeze _ _ hlen (close hL hlog hT hl hb hf))
end LogGrid
