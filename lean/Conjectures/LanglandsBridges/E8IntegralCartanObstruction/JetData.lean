import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common

noncomputable section
open scoped Classical
namespace EIC

def xiCoeff (b : L) (i : I) : ℤ :=
  if Rt (b + e i) then if D (b + e i) (-e i) % 2 = 0 then 1 else -1 else 0

end EIC
