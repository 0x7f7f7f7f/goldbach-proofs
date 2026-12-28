import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace OpCell

private theorem diagonal_bound {F E : Type} [NontriviallyNormedField F]
    [NormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E]
    {k : ℕ} (p : E [×(k+2)]→L[F] E) {R : ℝ} (hR : 0 < R) (hr : R < 1)
    {z w : E} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖p (fun _ => z) - p (fun _ => w)‖ ≤ ‖p‖ * R * ‖z-w‖ := by
  let m : Finset (Fin (k+2)) → Fin (k+2) → E := fun s => s.piecewise (fun _ => w) (fun _ => z)
  have aux (s : Finset (Fin (k+2))) :
      dist (p (fun _ => z)) (p (m s)) ≤ ‖p‖ * R * ‖z-w‖ := by
    induction s using Finset.induction with
    | empty =>
      simp [m]
      positivity
    | insert i s hi ih =>
      refine (IsUltrametricDist.dist_triangle_max _ (p (m s)) _).trans (max_le ih ?_)
      have hstep : m (insert i s) = Function.update (m s) i w := s.piecewise_insert _ _ _
      have hsame : m s = Function.update (m s) i z := by simp [m, hi]
      rw [dist_eq_norm, hstep]
      conv_lhs => arg 1; lhs; rw [hsame]
      rw [← p.map_update_sub]
      refine (p.le_opNorm _).trans ?_
      rw [← Finset.mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_assoc,
        mul_comm R ‖z-w‖]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ∏ _j ∈ univ.erase i, R := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro j hj
          rw [Function.update_of_ne (mem_erase.mp hj).1]
          by_cases h : j ∈ s
          · simpa [m,h] using hw
          · simpa [m,h] using hz
        _ = R^(k+1) := by simp [card_erase_of_mem]
        _ ≤ R := pow_le_of_le_one hR.le hr.le (by omega)
  simpa [dist_eq_norm, m] using aux univ

theorem series (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (a : ℕ) [CompleteSpace F] (D : ℝ) (hD : 1 ≤ D)
    (f : (Fin a → F) → (Fin a → F)) (s : FormalMultilinearSeries F (Fin a → F) (Fin a → F))
    (B : (Fin a → F) ≃L[F] (Fin a → F))
    (hf : HasFPowerSeriesOnBall f s 0 1) (hs : ∀ k, ‖s k‖ ≤ D)
    (he : fderiv F f 0 = B.toContinuousLinearMap)
    (R : ℝ) (hR : 0 < R) (hr : R < 1) :
    ‖B.toContinuousLinearMap‖ ≤ D ∧
    (∀ z, ‖z‖ ≤ R → DifferentiableAt F f z ∧
      ‖fderiv F f z - B.toContinuousLinearMap‖ ≤ 8 * D * R) ∧
    ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖f z - f w - B (z-w)‖ ≤ 8 * D * R * ‖z-w‖ := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hB := he.symm.trans hf.hasFPowerSeriesAt.fderiv_eq
  have hlin (z : Fin a → F) : B z = s 1 (fun _ => z) := by
    change B.toContinuousLinearMap z = _
    rw [hB, continuousMultilinearCurryFin1_apply]
    congr 1
  have mem (z : Fin a → F) (hz : ‖z‖ ≤ R) : z ∈ Metric.eball 0 1 := by
    rw [Metric.mem_eball, edist_nndist, nndist_zero_right, ENNReal.coe_lt_one_iff]
    exact_mod_cast (hz.trans_lt hr)
  have lip (z : Fin a → F) (hz : ‖z‖ ≤ R) (w : Fin a → F) (hw : ‖w‖ ≤ R) :
      ‖f z - f w - B (z-w)‖ ≤ 8 * D * R * ‖z-w‖ := by
    have hsum := (hf.hasSum (mem z hz)).sub (hf.hasSum (mem w hw))
    rw [zero_add, zero_add] at hsum
    have htail := (hasSum_nat_add_iff' 2).mpr hsum
    have hzero : s 0 (fun _ => z) = s 0 (fun _ => w) := by
      congr 1
      funext i
      exact Fin.elim0 i
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hzero,
      sub_self, ← hlin, ← map_sub] at htail
    rw [← htail.tsum_eq]
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro k
    refine (diagonal_bound (s (k+2)) hR hr hz hw).trans ?_
    have h8 : ‖s (k+2)‖ ≤ 8 * D := (hs _).trans (by linarith)
    gcongr
  refine ⟨?_, ?_, lip⟩
  · rw [hB, LinearIsometryEquiv.norm_map]
    exact hs 1
  intro z hz
  have hd := (hf.analyticAt_of_mem (mem z hz)).differentiableAt
  refine ⟨hd, (hd.hasFDerivAt.sub B.hasFDerivAt).le_of_lip' (by positivity) ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hR] with w hw
  have hw' : ‖w‖ ≤ R := by
    rw [← dist_zero_right]
    exact (IsUltrametricDist.dist_triangle_max w z 0).trans
      (max_le (Metric.mem_ball.mp hw).le (by simpa using hz))
  change ‖f w - B w - (f z - B z)‖ ≤ _
  rw [sub_sub_sub_comm, ← map_sub]
  exact lip w hw' z hz

end OpCell
