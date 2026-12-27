import Conjectures.GaussianBeal.QuarticEleven.XHeight
import Conjectures.GaussianBeal.QuarticEleven.Area
import Conjectures.GaussianBeal.QuarticEleven.DEnd

-- The gain at odd places and the parity-dependent losses at two give the height cap.
namespace GQ11

theorem cap {a b c : GaussianInt}
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (ub : b.norm.natAbs ^ 4 < 2 ^ 202) (uc : c.norm.natAbs ^ 11 < 2 ^ 194)
    (h : a^3 + b^4 = c^11) : c.norm.natAbs ≤ 1024 := by
  by_contra! hl
  have hno := Q11H.area ha hb hc ab ac bc ub uc hl h
  have hg := G347D.strong_gap ha hb hc ab ac bc hl h hno
  exact G3411X.cap ha hb hc ab ac bc (G347D.log_large hl) h hg

end GQ11
