import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.BoostTilt

/-!
Propagation of strict subeigenvector inequalities. For the last step see
also ACG.Perron, Goldbach Proofs by @blhqqqqq, Apache-2.0, commit
30cb9dbf11cc8538702d3a4ceb47b34fe27e4885.
-/
noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG.Boost

variable (δ : Direction)

theorem tilted_support (s : ℝ) (n : ℕ) (i j : Node)
    (h : 0 < (graph ^ n) i j) : 0 < (tilted δ s ^ n) i j := by
  induction n generalizing i j with
  | zero => simpa only [pow_zero] using h
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at h ⊢
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ (graph ^ n) i k * graph k j := fun k _ =>
      mul_nonneg (Matrix.pow_apply_nonneg (mat_nonneg Std core) n i k) (mat_nonneg Std core k j)
    obtain ⟨k, hk, hpos⟩ := (Finset.sum_pos_iff_of_nonneg hnn).mp h
    have hp : 0 < (graph ^ n) i k := pos_of_mul_pos_left hpos (mat_nonneg Std core _ _)
    have hp' : 0 < graph k j := pos_of_mul_pos_right hpos hp.le
    refine Finset.sum_pos' (fun l _ => ?_) ⟨k, hk, mul_pos (ih i k hp) ?_⟩
    · exact mul_nonneg (Matrix.pow_apply_nonneg (tilted_nn δ s) n i l) (tilted_nn δ _ _ _)
    · exact mul_pos hp' (Real.exp_pos _)

theorem strict_all (t : ℝ) (ht : 0 < t) :
    ∃ (s : ℝ) (w : Node → ℝ), |s| = t ∧ (∀ i, 0 < w i) ∧
      ∀ i, R * w i < (tilted δ s).mulVec w i := by
  obtain ⟨s,v,hs,hv,hle,j,hj⟩ := improve_one δ t ht
  obtain ⟨d, _, hd⟩ := mat_primitive growth_data
  have hpos (i k : Node) := tilted_support δ s d i k (hd i k)
  let w := (tilted δ s ^ d).mulVec v
  refine ⟨s, w, hs, fun i => ?_, fun i => ?_⟩
  · exact Finset.sum_pos' (fun k _ => (mul_pos (hpos i k) (hv k)).le)
      ⟨j, Finset.mem_univ _, mul_pos (hpos i j) (hv j)⟩
  have he : (tilted δ s).mulVec w = (tilted δ s ^ d).mulVec ((tilted δ s).mulVec v) := by
    rw [show w = _ from rfl, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ]
  rw [he]
  change R * (∑ k, (tilted δ s ^ d) i k * v k) <
    ∑ k, (tilted δ s ^ d) i k * (tilted δ s).mulVec v k
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle k) (hpos i k).le
  · rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hj (hpos i j)

theorem subeigen (t : ℝ) (ht : 0 < t) :
    ∃ (s r : ℝ) (w : Node → ℝ), |s| = t ∧ R < r ∧ (∀ i, 0 < w i) ∧
      ∀ i, r * w i ≤ (tilted δ s).mulVec w i := by
  obtain ⟨s,w,hs,hw,h⟩ := strict_all δ t ht
  let _ : Nonempty Node := ⟨toral 1⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => (tilted δ s).mulVec w i / w i) Finset.univ_nonempty
  exact ⟨s, (tilted δ s).mulVec w j / w j, w, hs, (lt_div_iff₀ (hw j)).mpr (h j), hw,
    fun i => (le_div_iff₀ (hw i)).mp (hj i (Finset.mem_univ i))⟩

end ABEG.Boost
