import Mathlib

open Filter
open scoped Matrix.Norms.Operator

namespace EP

private theorem vec {m : ℕ} {G : ℂ → Matrix (Fin m) (Fin m) ℂ} {t : ℂ}
    (h : AnalyticAt ℂ G t) (v : Fin m → ℂ) :
    AnalyticAt ℂ (fun z => (G z).mulVec v) t := by
  let L : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun B => B.mulVec v
      map_add' := fun B D => Matrix.add_mulVec B D v
      map_smul' := fun c B => Matrix.smul_mulVec c B v }
  exact (L.toContinuousLinearMap.analyticAt (G t)).comp h

theorem analytic (m d : ℕ) (A P : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ)
    (t : ℝ) (ht : 0 < t) :
    let D := fun z : ℂ => (1 - z⁻¹ * (t : ℂ)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℂ) - C * C.conjTranspose
    let M := fun z : ℂ => (A + (z-(t:ℂ)) • D z) * (1-P) + D z * P
    let F := fun z : ℂ => (z⁻¹-z) • ((M z)⁻¹ * C)
    (M t).det ≠ 0 → ∀ a : Fin d → ℂ, ∃ f : ℂ → Fin m → ℂ, AnalyticAt ℂ f (t : ℂ) ∧
        ∀ᶠ z in nhdsWithin (t : ℂ) {(t : ℂ)}ᶜ, (M z).det ≠ 0 ∧ z ≠ 0 ∧
          ((1 - P) + (z - (t : ℂ))⁻¹ • P).mulVec ((F z).mulVec a) =
            (z - (t : ℂ))⁻¹ • (P * F t).mulVec a + f z
    := by
  intro D M F hd a
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz : AnalyticAt ℂ (fun z : ℂ => z) (t : ℂ) := analyticAt_id
  have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (t : ℂ) := hz.inv ht0
  have hD : AnalyticAt ℂ D (t : ℂ) :=
    ((analyticAt_const.sub (hi.mul analyticAt_const)).smul analyticAt_const).sub analyticAt_const
  have hM : AnalyticAt ℂ M (t : ℂ) :=
    ((analyticAt_const.add ((hz.sub analyticAt_const).smul hD)).mul analyticAt_const).add
      (hD.mul analyticAt_const)
  have hu := (Matrix.isUnit_iff_isUnit_det (M t)).mpr (isUnit_iff_ne_zero.mpr hd)
  have hI : AnalyticAt ℂ (fun z => (M z)⁻¹) (t : ℂ) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    have h : AnalyticAt ℂ Ring.inverse (M t) := analyticAt_inverse hu.unit
    exact h.comp hM
  have hf : AnalyticAt ℂ (fun z => (F z).mulVec a) (t : ℂ) := by
    simp only [F, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    exact (hi.sub hz).smul (vec hI (C.mulVec a))
  have hleft (B : Matrix (Fin m) (Fin m) ℂ) :
      AnalyticAt ℂ (fun z => B.mulVec ((F z).mulVec a)) (t : ℂ) :=
    (B.mulVecLin.toContinuousLinearMap.analyticAt _).comp hf
  let g := fun z => P.mulVec ((F z).mulVec a)
  refine ⟨fun z => (1-P).mulVec ((F z).mulVec a) + dslope g (t : ℂ) z,
    (hleft (1-P)).add ((hleft P).dslope _), ?_⟩
  have hc : Continuous (fun B : Matrix (Fin m) (Fin m) ℂ => B.det) :=
    continuous_id.matrix_det
  have hdet : ContinuousAt (fun z => (M z).det) (t : ℂ) :=
    hc.continuousAt.comp hM.continuousAt
  filter_upwards [nhdsWithin_le_nhds (hdet.eventually_ne hd),
    nhdsWithin_le_nhds (hz.continuousAt.eventually_ne ht0), self_mem_nhdsWithin]
    with z h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  have hzt : z ≠ (t : ℂ) := h3
  rw [Matrix.add_mulVec, Matrix.smul_mulVec _ P, dslope_of_ne _ hzt, slope_def_module,
    smul_sub, ← Matrix.mulVec_mulVec a P (F t)]
  unfold g
  rw [add_left_comm, add_sub_cancel]

end EP
