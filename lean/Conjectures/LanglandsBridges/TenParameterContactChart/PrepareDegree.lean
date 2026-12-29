import Conjectures.LanglandsBridges.TenParameterContactChart.Basic

namespace TC.Prepare

theorem degree_inj : ∀ i j, 6*a i + 10*b i = 6*a j + 10*b j → i = j := by
  decide +kernel

theorem degree_ne : ∀ i, 6*a i + 10*b i ≠ 24 := by
  decide +kernel

end TC.Prepare
