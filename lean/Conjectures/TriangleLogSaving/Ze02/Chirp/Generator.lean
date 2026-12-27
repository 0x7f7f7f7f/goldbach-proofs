import Conjectures.TriangleLogSaving.Ze02.Chirp.Majorant

/- The generator of dilation preserves the same bound for each allowed step. -/
noncomputable section
namespace GridStability.Chirp

def gen (W : ℝ → ℝ) (r : ℝ) : ℝ := -(W r / 4 + deriv W r / 2)

structure Step (W : ℝ → ℝ) (C : ℝ) : Prop where
  base : Control W C
  diff : Differentiable ℝ W
  next : Control (gen W) C

private lemma gen_control {W : ℝ → ℝ} {C : ℝ}
    (hw : Control W C) (hd : Control (deriv W) C) : Control (gen W) C := by
  constructor
  · exact ((hw.cont.div_const 4).add (hd.cont.div_const 2)).neg
  · intro r
    rw [gen, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hw.bound r, hd.bound r, abs_nonneg (W r)]

private lemma gen_deriv {W : ℝ → ℝ} (hw : Differentiable ℝ W)
    (hd : Differentiable ℝ (deriv W)) (r : ℝ) :
    HasDerivAt (gen W) (gen (deriv W) r) r :=
  (((hw r).hasDerivAt.div_const 4).add ((hd r).hasDerivAt.div_const 2)).neg

lemma step_data {W : ℝ → ℝ} {C : ℝ} (hw : envelope W C) : Step W C ∧ Step (gen W) C := by
  have hd := hw.1.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv W) := by
    simpa only [iteratedDeriv_one] using hw.1.differentiable_iteratedDeriv 1 (by norm_num)
  have hc (j : ℕ) (hj : j ≤ 2) : Control (iteratedDeriv j W) C :=
    ⟨hw.1.continuous_iteratedDeriv j (by exact_mod_cast hj), hw.2 j hj⟩
  have h1 : Control (deriv W) C := by
    simpa only [iteratedDeriv_one] using hc 1 (by norm_num)
  have h2 : Control (deriv (deriv W)) C := by
    simpa only [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using hc 2 le_rfl
  have hg := gen_control (control hw) h1
  have hgd := gen_deriv hd hd'
  refine ⟨⟨control hw, hd, hg⟩, hg, fun r => (hgd r).differentiableAt, gen_control hg ?_⟩
  rw [show deriv (gen W) = gen (deriv W) from funext fun r => (hgd r).deriv]
  exact gen_control h1 h2

end GridStability.Chirp
