import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Evaluate
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Fibre

noncomputable section
open scoped Classical
namespace MCV

private def substLeft (U : Mat ℚ) : P →ₐ[ℚ] P :=
  MvPolynomial.aeval fun i => (U.map (algebraMap ℚ P) * gen) i.1 i.2

private theorem substLeft_gen (U : Mat ℚ) :
    gen.map (substLeft U) = U.map (algebraMap ℚ P) * gen := by
  apply Matrix.ext
  intro i j
  exact MvPolynomial.aeval_X (R := ℚ)
    (fun s : I × I => (U.map (algebraMap ℚ P) * gen) s.1 s.2) (i,j)

private theorem substLeft_ev (U A : Mat ℚ) (p : P) :
    ev A (substLeft U p) = ev (U * A) p := by
  have hu : (U.map (algebraMap ℚ P)).map (ev A) = U := by
    ext i j
    exact (ev A).commutes (U i j)
  have he : (ev A).comp (substLeft U) = ev (U * A) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    change ((gen.map (substLeft U)).map (ev A)) i j = (gen.map (ev (U * A))) i j
    rw [substLeft_gen, Matrix.map_mul, ev_gen, ev_gen, hu]
  exact DFunLike.congr_fun he p

private theorem substLeft_mem {c : Cub ℚ} (U : Mat ℚ) {p : P} (hp : p ∈ R c) :
    substLeft U p ∈ R c := by
  have h : R c ≤ (R c).comap (substLeft U) := by
    apply Algebra.adjoin_le
    rintro _ ⟨z, rfl⟩
    change substLeft U (push gen (qCub P c) z) ∈ R c
    rw [map_push_gen, substLeft_gen, push_mul, push]
    refine (R c).sum_mem fun x _ => (R c).mul_mem ?_ ?_
    · exact Algebra.subset_adjoin ⟨x, rfl⟩
    · rw [← liftMat_map]
      exact (R c).algebraMap_mem _
  exact h hp

private theorem substLeft_descends {c : Cub ℚ} {U : Mat ℚ} (hu : U.det ≠ 0)
    {p : P} (hp : Descends (R c) p) : Descends (R c) (substLeft U p) := by
  intro K _ _ _ f g hf hg hfg
  have h (F : P →ₐ[ℚ] K) (hF : F gen.det ≠ 0) :
      F (substLeft U gen.det) ≠ 0 := by
    have hd : (U.map (algebraMap ℚ P)).det = algebraMap ℚ P U.det :=
      ((algebraMap ℚ P).map_det U).symm
    rw [map_gen_det (substLeft U), substLeft_gen, Matrix.det_mul, hd, map_mul, F.commutes]
    exact mul_ne_zero ((map_ne_zero _).mpr hu) hF
  exact hp K (f.comp (substLeft U)) (g.comp (substLeft U)) (h f hf) (h g hg)
    fun _ hx => hfg _ (substLeft_mem U hx)

private theorem substLeft_degree (U : Mat ℚ) {n : ℕ} {p : P} (hp : p.totalDegree ≤ n) :
    (substLeft U p).totalDegree ≤ n := by
  have hu (i : I × I) : (substLeft U (MvPolynomial.X i)).totalDegree ≤ 1 := by
    change ((gen.map (substLeft U)) i.1 i.2).totalDegree ≤ 1
    rw [substLeft_gen, Matrix.mul_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ =>
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [Matrix.map_apply, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C,
      gen, Matrix.of_apply, MvPolynomial.totalDegree_X, zero_add, le_refl]
  rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun e he => ?_
  have hd : (∑ i ∈ e.support, e i) ≤ n := (MvPolynomial.le_totalDegree he).trans hp
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, MvPolynomial.algebraMap_eq,
    MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans hd)
  intro i _
  rw [map_pow]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa only [mul_one] using Nat.mul_le_mul_left (e i) (hu i)

theorem translate_den (c : Cub ℚ) :
    ∃ q ∈ cubicAlg c, (∃ A : Mat ℚ, A.det ≠ 0 ∧ q A ≠ 0) ∧
      ∀ U : Mat ℚ, U.det ≠ 0 →
        (fun A => q (U * A)) ∈ cubicAlg c ∧ Denom c (fun A => q (U * A)) := by
  obtain ⟨q, hq, hne, hden⟩ := linear_den (R c)
  refine ⟨fun A => ev A q, eval_mem hq, eval_ne_zero hne, ?_⟩
  intro U hu
  constructor
  · simpa only [substLeft_ev] using eval_mem (substLeft_mem U hq)
  · intro n p hd hp
    have hi := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hu)
    have hdet : U⁻¹.det ≠ 0 := by
      have h := congrArg Matrix.det hi
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact left_ne_zero_of_mul_eq_one h
    have hm := hden n (substLeft U⁻¹ p) (substLeft_degree U⁻¹ hd)
      (substLeft_descends hdet hp)
    simpa only [substLeft_ev, map_mul, map_pow, ← Matrix.mul_assoc, hi, Matrix.one_mul]
      using eval_mem (substLeft_mem U hm)

end MCV
