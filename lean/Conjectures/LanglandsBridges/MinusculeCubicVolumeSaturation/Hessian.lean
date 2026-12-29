import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Assembly
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.HessPush
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.HessReduce
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.HessSlice
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Available
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Cubic
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.GeometricGroup

noncomputable section
open scoped Classical
namespace MCV

theorem hessian {c : Cub ℚ} (hc : Canon c) : detHess c := by
  obtain ⟨α, hn, hα⟩ := hess_slice hc.1 (cub_support hc.2.1 hc.2.2)
  refine ⟨α, hn, fun x => ?_⟩
  obtain ⟨g, hg, hx⟩ :=
    hess_reduce (geoGroup ℚ) (available_of_simple (geoGroup_simple ℚ)) x
  have hp := geoGroup_push hc.2.1 hg
  have hf := form_push (geoMat g) c x x x
  rw [hp, geoMat_apply] at hf
  have hd := congrArg Matrix.det (hess_push (geoMat g) c x)
  rw [hp, geoMat_apply, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose (geoMat g),
    geoMat_det g hg, one_mul, mul_one] at hd
  rw [hd, hα _ hx, ← hf]

end MCV
