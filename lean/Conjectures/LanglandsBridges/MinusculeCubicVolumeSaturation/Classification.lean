import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Standard
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Testing
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Hessian
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.DetPower
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.DualPower
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Saturation
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Translate
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Large
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.PlaceBoth

noncomputable section
open scoped Classical
namespace MCV

theorem rational_case : RationalCase := by
  intro c hc
  have hd := det_power hc (hessian hc)
  have dual := dual_power c hc.2.1 (fun _ hi => cub_unique hc.2.1 hc.2.2 hi) hd
  obtain ⟨q, hq, hne, ht⟩ := translate_den c
  have sat := saturates_of_den dual q hq hne ht
  obtain ⟨A, hA, hl⟩ := all_large (testing hc) sat
  exact ⟨A, hA, rat_goal hA (left_place hA hl)⟩

end MCV
