import Conjectures.Goldbach.RoughShiftUniformCost.Part006
import Conjectures.Goldbach.GrhProgressionError
import Main

/-! 研究台的等差数列误差，接由工程指定的狄利克雷零点定理。 -/

namespace UniformCostResearch.RoughShift

theorem progression_input : ∃ c : ℝ, 0 < c ∧ ProgressionInput c :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

end UniformCostResearch.RoughShift
