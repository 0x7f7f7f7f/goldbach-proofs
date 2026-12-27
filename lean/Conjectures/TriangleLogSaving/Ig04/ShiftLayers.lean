import Conjectures.TriangleLogSaving.Ig04.ShiftInverse
import Conjectures.TriangleLogSaving.Ig04.Bridge

noncomputable section
namespace Ig04Core.Mell
open MeasureTheory Complex Set Filter GoldbachR581 Shape Weave Quarter
open scoped Topology

variable {K j N : ℕ}

lemma layer_compact (hK : Strong K) (hj : 1 ≤ j) :
    HasCompactSupport (density (layer K j)) := by
  have h := hK.layer_smooth hj
  exact HasCompactSupport.of_support_subset_isCompact (K := Icc (ledge K j) (ceilL K j))
    isCompact_Icc fun _ ha => Classical.byContradiction fun hx =>
      ha (h.supp.density_out h.int hx)

lemma seed_axis (hS : sizeW K = scaled (blockL K)) (t : ℝ) :
    seedM (blockL K) (-(t * I)) = seed K t := by
  rw [seed, Pi.mul_apply, hS, pulse_eq, seedM, neg_neg]
  unfold val atom osc
  rw [mul_assoc, ofReal_mul, mul_right_comm (t : ℂ) I]

lemma layer_axis (hK : Strong K) (hS : sizeW K = scaled (blockL K))
    (hj : 1 ≤ j) (t : ℝ) :
    laplaceTransform (density (layer K j)) (-(-(t * I))) =
      (1 / (j : ℂ)) * seedM (blockL K) (-(t * I)) ^ j := by
  rw [seed_axis hS, neg_neg]
  trans layer K j t
  · refine Eq.trans ?_ (congrFun (hK.layer_smooth hj).inverse t)
    unfold laplaceTransform Shape.average
    congr 1
    ext y : 1
    dsimp only [atom, osc, id_eq]
    rw [ofReal_mul, mul_right_comm (t : ℂ) I]
  · simp only [layer, Pi.mul_apply, Pi.pow_apply, val, ofReal_div, ofReal_one, ofReal_natCast]

/-- The entire transforms agree on the imaginary axis by ordinary Fourier
inversion of a layer. -/
lemma layer_identity (hK : Strong K) (hS : sizeW K = scaled (blockL K))
    (hj : 1 ≤ j) :
    (fun s : ℂ => laplaceTransform (density (layer K j)) (-s)) =
      (fun s : ℂ => (1 / (j : ℂ)) * seedM (blockL K) s ^ j) := by
  have hh := density_cont (hK.layer_smooth hj).int
  have hc := layer_compact hK hj
  have hf : AnalyticOnNhd ℂ (fun s : ℂ => laplaceTransform (density (layer K j)) (-s)) univ :=
    fun s _ => (analyticAt_laplaceTransform hh hc (-s)).comp analyticAt_id.neg
  have hg : AnalyticOnNhd ℂ (fun s : ℂ => (1 / (j : ℂ)) * seedM (blockL K) s ^ j) univ :=
    fun s _ => analyticAt_const.mul ((seed_an (blockL K) s).pow j)
  have ht : Tendsto (fun t : ℝ => -(t * I)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun t : ℝ => -(t * I)) := by fun_prop
      simpa using (h.continuousAt (x := 0)).continuousWithinAt (s := {(0:ℝ)}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h : t ≠ 0 := ht
      simp [h]
  exact hf.eq_of_frequently_eq hg
    (ht.frequently (Eventually.of_forall (layer_axis hK hS hj)).frequently)

def moment (K j : ℕ) (y : ℝ) : ℝ := y * density (layer K j) y

lemma moment_transform (hK : Strong K) (hS : sizeW K = scaled (blockL K))
    (j : ℕ) (s : ℂ) :
    laplaceTransform (moment K (j+1)) (-s) =
      -deriv (seedM (blockL K)) s * seedM (blockL K) s ^ j := by
  have hj : 1 ≤ j+1 := by omega
  have hc := layer_compact hK hj
  have hh := density_cont (hK.layer_smooth hj).int
  have hd : HasDerivAt (fun w : ℂ => laplaceTransform (density (layer K (j+1))) (-w))
      (-laplaceTransform (moment K (j+1)) (-s)) s := by
    refine ((hasDerivAt_laplaceTransform hh hc (-s)).comp s
      (hasDerivAt_id s).neg).congr_deriv ?_
    rw [mul_neg_one]
    congr 2
    ext y : 1
    simp only [moment, ofReal_mul]
    ring
  rw [layer_identity hK hS hj] at hd
  have hpos : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hd' := ((seed_diff (blockL K) s).hasDerivAt.pow (j+1)).const_mul
    (1 / ((j + 1 : ℕ) : ℂ))
  have h := hd.unique hd'
  rw [Nat.add_sub_cancel] at h
  rw [← neg_inj, h]
  field_simp

lemma row_zero (hK : Strong K) (hN : 1 ≤ N) (hj : N < j) :
    rowTerm K j N = 0 := by
  have hs := hK.layer_smooth (hN.trans hj.le)
  have hll : Real.log (N : ℝ) < ledge K j := by
    have he := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) by exact_mod_cast hN)
    have hn : (N : ℝ) < j := by exact_mod_cast hj
    linarith [hK.ledge_ge j]
  unfold rowTerm
  exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
    rw [hs.supp.density_out hs.int (fun h => (hll.not_ge (h.1.trans hy))), mul_zero]

end Ig04Core.Mell
