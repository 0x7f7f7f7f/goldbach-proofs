import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Assembly
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Evaluate

noncomputable section
open scoped Classical
namespace MCV

variable {K : Type} [Field K] {a b : ℕ}

private theorem adj_inv_eq (A : Mat K) (ha : A.det ≠ 0) :
    A.adjugate = A.det • A⁻¹ := by
  calc
    A.adjugate = A.adjugate * (A * A⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), mul_one]
    _ = A.det • A⁻¹ := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]

private theorem act_scale_right (A B : Mat K) (d : K) (T : Ten K a b)
    (x : Word a) (y : Word b) :
    act A (d • B) T x y = d ^ b * act A B T x y := by
  simp only [act, liftMat, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

/-- Each of the b adjugate factors contributes one determinant. -/
theorem map_cov [Algebra ℚ K] (F : Ten ℚ a b) (x : Word a) (y : Word b)
    (r : ℕ) (f : P →ₐ[ℚ] K) (ha : (gen.map f).det ≠ 0) :
    f (gen.det ^ r * cov F x y) = (gen.map f).det ^ (r+b) *
      act (gen.map f) ((gen.map f)⁻¹).transpose (qTen K F) x y := by
  have ht : (fun i j => f.toRingHom (qTen P F i j)) = qTen K F :=
    funext fun i => funext fun j => f.commutes (F i j)
  have hj : gen.adjugate.map f = (gen.map f).adjugate := f.map_adjugate gen
  have he : f (cov F x y) =
      act (gen.map f) (gen.map f).adjugate.transpose (qTen K F) x y := by
    refine (act_map f.toRingHom gen gen.adjugate.transpose (qTen P F) x y).trans ?_
    rw [ht, Matrix.transpose_map]
    change act (gen.map f) (gen.adjugate.map f).transpose (qTen K F) x y = _
    rw [hj]
  rw [map_mul, map_pow, map_gen_det, he, adj_inv_eq _ ha, Matrix.transpose_smul,
    act_scale_right, pow_add, mul_assoc]

theorem eval_cov (F : Ten ℚ a b) (x : Word a) (y : Word b) (r : ℕ) (A : Mat ℚ)
    (ha : A.det ≠ 0) :
    ev A (gen.det ^ r * cov F x y) = A.det ^ (r+b) * act A (A⁻¹).transpose F x y := by
  rw [map_cov F x y r (ev A) (by rwa [ev_gen]), ev_gen]
  rfl

end MCV
