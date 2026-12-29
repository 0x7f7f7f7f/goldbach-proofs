import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.GeometricGroup
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Stabilizer
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Available
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Torus

noncomputable section
open scoped Classical Matrix
namespace MCV

theorem geoGroup_of_push {K : Type} [Field K] [CharZero K] {c : Cub ℚ} (hc : Canon c)
    {g : Mat K} (hg : g.det ≠ 0) (hp : push g (qCub K c) = qCub K c) :
    ∃ u ∈ geoGroup K, geoMat u = g := by
  have hu : IsUnit gᵀ.det := by rwa [Matrix.det_transpose, isUnit_iff_ne_zero]
  let u := Matrix.toLinearEquiv' gᵀ (Matrix.invertibleOfIsUnitDet gᵀ hu)
  have he : geoMat u = g := by
    rw [geoMat, show u.toLinearMap = Matrix.toLin' gᵀ from Matrix.toLinearEquiv'_apply _ _,
      LinearMap.toMatrix'_toLin', Matrix.transpose_transpose]
  have hs : Stab (qCub K c) u := by
    intro x y z
    rw [← geoMat_apply, ← geoMat_apply u y, ← geoMat_apply u z, he]
    exact (push_iff g _ _).mp hp x y z
  exact ⟨u, stabilizer (cubic_qCub K hc) (geoGroup_stab hc)
    (available_of_simple (geoGroup_simple K)) (geoGroup_simple K).torus hs, he⟩

theorem testing {c : Cub ℚ} (hc : Canon c) : Testing c := by
  intro K _ _ _ g hg hp
  obtain ⟨u, hu, rfl⟩ := geoGroup_of_push hc hg hp
  exact ⟨geoMat_det u hu, fun _ _ _ hF => geoGroup_act hu (inv_qTen K hF)⟩

end MCV
