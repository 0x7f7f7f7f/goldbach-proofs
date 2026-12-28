import Conjectures.TriangleLogSaving.Zh08.Defs
import Conjectures.TriangleLogSaving.Zh02

-- Uses zhengzangw's ZH02 torus lifting, translation and Parseval lemmas.
open MeasureTheory UnitAddTorus Finset
noncomputable section
namespace MoveEight

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

private lemma cube_int {g : UnitAddTorus (Fin d) → ℂ} (hg : MemLp g 2) :
    IntegrableOn (fun x : Fin d → ℝ => ‖g (fun i => x i)‖ ^ 2) (B d) := by
  have hs : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0+1)} =ᵐ[volume] B d := by
    have h := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := (0 : Fin d → ℝ)) (g := 1)
    simpa only [B, Set.pi, Set.mem_univ, forall_const, Pi.zero_apply, Pi.one_apply, zero_add] using! h
  rw [← integrableOn_congr_set_ae hs,
    integrableOn_iff_comap_subtypeVal (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))]
  exact (hg.comp_measurePreserving
    (measurePreserving_equivPiIoc (0 : Fin d → ℝ)).symm).norm.integrable_sq

private lemma sub_coeff {g : UnitAddTorus (Fin d) → ℂ} (hg : MemLp g 2)
    (a : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    mFourierCoeff (fun x => g (x + a) - g x) k =
      (mFourier (-k) (-a) - 1) * mFourierCoeff g k := by
  rw [sub_mul, one_mul, ← ZH02.shift]
  unfold mFourierCoeff
  simp only [smul_sub]
  exact integral_sub (ZH02.mul_int
    (hg.comp_measurePreserving (measurePreserving_add_right volume a)) k)
    (ZH02.mul_int hg k)

private def trans (p : Fin d) (u : ℝ) : UnitAddTorus (Fin d) :=
  fun i => ↑(if i = p then u else 0 : ℝ)

private lemma trans_eq (x : Fin d → ℝ) (p : Fin d) (u : ℝ) :
    (fun i => (x i : UnitAddCircle)) + trans p u =
      fun i => (Function.update x p (x p + u) i : UnitAddCircle) := by
  funext i
  simp only [Pi.add_apply, trans, ← QuotientAddGroup.mk_add]
  by_cases hi : i = p <;> simp [hi]

private lemma trans_phase (k : Fin d → ℤ) (p : Fin d) (u : ℝ) :
    mFourier (-k) (-(trans p u)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k p:ℝ)*u : ℝ) : ℂ)) := by
  have ht : -(trans p u) = fun i => (↑(if i = p then -u else 0 : ℝ) : UnitAddCircle) := by
    funext i
    simp only [trans, Pi.neg_apply, ← QuotientAddGroup.mk_neg]
    split <;> simp
  rw [ht, ZH02.phase k (fun i => if i = p then -u else 0)]
  congr 3
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

theorem bessel {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : good f) (p : Fin d) (u : ℝ)
    (E : Finset (Fin d → ℤ)) :
    IntegrableOn (diff f p u) (B d) ∧
    ∑ k ∈ E, osc (k p) u * ‖four f k‖^2 ≤ cost f p u := by
  let F := fun x => (f x : ℂ)
  have hm : MemLp F 2 (volume.restrict (B d)) := by
    apply hf.1.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by simp
  have hl := ZH02.lift_mem hm
  have eq (x : Fin d → ℝ) : ZH02.lift F (fun i => x i) = (f x : ℂ) :=
    ZH02.lift_eq (f := F) (fun y n => by simp [F, hf.2]) x
  let g := fun x => ZH02.lift F (x + trans p u) - ZH02.lift F x
  have hg : MemLp g 2 :=
    (hl.comp_measurePreserving (measurePreserving_add_right volume (trans p u))).sub hl
  have hdiff (x : Fin d → ℝ) : ‖g (fun i => x i)‖^2 = diff f p u x := by
    simp only [g, trans_eq, eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, diff]
  have hcoeff (k : Fin d → ℤ) :
      ‖mFourierCoeff g k‖^2 = osc (k p) u * ‖four f k‖^2 := by
    have hbase : mFourierCoeff (ZH02.lift F) k = four f k := by
      rw [ZH02.coeff_cube]
      simp only [eq, four, B, phase]
    unfold g
    rw [sub_coeff hl, hbase, trans_phase, norm_mul, mul_pow]
    rfl
  refine ⟨?_, ?_⟩
  · simpa only [hdiff] using cube_int hg
  · have hs := ZH02.parseval hg
    have h := hs.summable.sum_le_tsum E (fun k _ => sq_nonneg _)
    rw [hs.tsum_eq, ZH02.cube] at h
    simpa only [hcoeff, hdiff, cost, B] using h

end MoveEight
