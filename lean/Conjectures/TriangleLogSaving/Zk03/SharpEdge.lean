import Conjectures.TriangleLogSaving.Zk03.ToEdge

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace QuartZ

private lemma cos_budget (n : ℝ) (hn : 0 < n) :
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

private lemma budget (n y : ℝ) (hn : 100 ≤ n) (hy : y ≤ π^2/8+1/(4*n)) :
    4*y/(n+1)^2 + 2/n^3 ≤ π^2/(2*n^2) := by
  have hnp : 0 < n := by linarith
  have hp : 9 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  refine le_trans (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 4))
      (sq_nonneg (n+1))) (2/n^3)) ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg n),
    mul_le_mul_of_nonneg_right hp hnp.le]

private theorem forced (n y m : ℝ) (hn : 100 ≤ n)
    (hy : y ≤ π^2/8+1/(4*n))
    (h : 1-4*y/(n+1)^2 ≤ Real.cos (π/n) + 1/(2*n^3) + 256*m/n^4) :
    n ≤ 256*m := by
  have hnp : 0 < n := by linarith
  have hh : 1/n^3 ≤ 256*m/n^4 := by
    have he : 12/n^4 + 1/(2*n^3) ≤ 1/n^3 := by field_simp; linarith
    linarith [cos_budget n hnp, budget n y hn hy, show 2/n^3 = 2*(1/n^3) by ring]
  field_simp at hh
  exact hh

theorem sharp_edge (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/1000) :
    ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → ℝ, Tail T f → Y T f ≤ π^2/8+2*ε →
      1/4096 ≤ ε * (T^4 * m4 f) := by
  let L := ⌊1/(8*ε)⌋₊
  have he : 0 < 8*ε := by positivity
  have hn : (L:ℝ) ≤ 1/(8*ε) := Nat.floor_le (by positivity)
  have hh : 1/(8*ε) < (L:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ he] at hn
  rw [div_lt_iff₀ he] at hh
  have hl : 100 ≤ (L:ℝ) := by nlinarith
  have hl' : 6 ≤ L := by exact_mod_cast (show (6:ℝ) ≤ L by linarith)
  have hp : 0 < (L:ℝ) := by linarith
  have hu : 2*ε ≤ 1/(4*L) := by rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨η,hη,h⟩ := toedge L hl'
  filter_upwards [eventually_gt_atTop (0:ℝ), high η hη] with T hT ht
  intro f hf hy
  have hsmall : Y T f ≤ π^2 := by nlinarith [Real.pi_gt_three]
  have hk := forced L (Y T f) (T^4*m4 f) hl (by linarith)
    (h T hT f hf (ht f hf hsmall))
  nlinarith [mul_le_mul_of_nonneg_left hk hε.le]

end QuartZ
