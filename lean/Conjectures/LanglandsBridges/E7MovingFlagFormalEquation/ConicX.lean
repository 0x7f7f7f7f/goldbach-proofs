import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicDefs
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicQ

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

set_option maxHeartbeats 2000000 in
theorem g_zero (d : T → A) : (∑ i, G (X d) (U d) i * R d i) = 0 := by
  simp [T, Fin.sum_univ_succ, G, X, U, R]
  ring

set_option maxHeartbeats 10000000 in
theorem dx_zero (d : T → A) (m : L → A) (h : Fits d m) (a : T → A) :
    dxH d m a = -(F d * d 0 * a 16) := by
  rw [dxH, pair_lb d m h, qpol_X d a, h.1]
  simp [T, J, Fin.sum_univ_succ, G, F, X, R, LT, pair, qpol]
  ring

end Conic
end EMF
