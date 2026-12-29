import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Ad

noncomputable section
open scoped Classical
namespace ERL

def expAct {K : Type} [Field K] (n v : Space K) : Space K :=
  v + ad n v + (2 : K)⁻¹ • ad n (ad n v)

end ERL
