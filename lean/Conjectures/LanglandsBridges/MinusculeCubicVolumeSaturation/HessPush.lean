import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Coordinate
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Form
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Tensor

noncomputable section
open scoped Classical
namespace MCV

theorem hess_push (A : Mat ℚ) (c : Cub ℚ) (x : V ℚ) :
    hess (push A c) x = A * hess c (A.transpose.mulVec x) * A.transpose := by
  have h (i : I) : A.transpose.mulVec (e ℚ i) = A i := by
    rw [Matrix.mulVec_transpose]
    simp [e]
    rfl
  ext i j
  change (∑ k, push A c ![i,j,k] * x k) = _
  rw [← form_two, form_push, h i, h j, Matrix.mul_assoc]
  simp only [form, hess, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  ac_rfl

end MCV
